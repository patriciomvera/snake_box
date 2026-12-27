import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s26141 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3441023) (lf 155655) (lf 155655)) (node (lf 1400875) (lf 9298023796645367906344) (lf 1400875) (lf 1400875)) (node (lf 62128917192783) (lf 747685508469276684) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856946225) (lf 129753378816036) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10403029131) (lf 16912449571) (lf 10403029131) (lf 10403029131)) (node (lf 64324987412517) (lf 139651802185806) (lf 64324987412517) (lf 64324987412517)) (node (lf 5973385289) (lf 1071960074803331084) (lf 5973385289) (lf 5973385289)) (node (lf 9298276040563618382004) (lf 8707908134668730171440) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 12147925139) (lf 1144001175226662940) (lf 12147925139) (lf 12147925139)) (node (lf 16980091061) (lf 1135030259721961548) (lf 16980091061) (lf 16980091061)) (node (lf 1013431976714764448) (lf 9002803822876323872788) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 14093884494345342271550)) (node (node (lf 1351843) (lf 92369580261406) (lf 1351843) (lf 1351843)) (node (lf 8486430125394151096454) (lf 8707493781512778776584) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835915977) (lf 936849888300892216) (lf 136904835915977) (lf 136904835915977)) (lf 3162439))) (node (node (node (lf 7158066364012550996100) (lf 123158389325852) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351139265060569100) (lf 139650057355316) (lf 1351139265060569100) (lf 1351139265060569100)) (node (lf 132506252353737) (lf 6789140486433576091660) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057856689) (lf 1044938478783889446) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 9463480452) (lf 1080969474624847936) (lf 9463480452) (lf 9463480452)) (node (lf 103916265447573) (lf 900825483691229248) (lf 103916265447573) (lf 103916265447573)) (node (lf 1007709) (lf 738678309348737038) (lf 1007709) (lf 1007709)) (node (lf 13872496543863466033208) (lf 8781713126461723738162) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10805764233) (lf 1116991671687872540) (lf 10805764233) (lf 10805764233)) (node (lf 1581121) (lf 950340894631034892) (lf 1581121) (lf 1581121)) (node (lf 1925283) (lf 8707908119275567382548) (lf 1925283) (lf 1925283)) (lf 3293449)) (node (node (lf 10847144904496058220550) (lf 123155906297886) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 128107668971721) (lf 1098966279136378888) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449960491) (lf 15839002732) (lf 7449960491) (lf 7449960491)) (lf 3424599))) (node (node (node (lf 10000375941) (lf 1080971123556745246) (lf 10000375941) (lf 10000375941)) (node (lf 855780697633505422) (lf 9298167918430513791028) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 102762974726248130400632852) (lf 6789167508031340363788) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727329415221) (lf 8560118005998136262698) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 927828394254614662) (lf 1135017070347386952) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 66524816023605) (lf 8855365002464456196160) (lf 66524816023605) (lf 66524816023605)) (node (lf 6510321749) (lf 8707800029585975410702) (lf 6510321749) (lf 6510321749)) (node (lf 8523833451) (lf 8781695115361749106744) (lf 8523833451) (lf 8523833451))) (node (node (lf 10671579275) (lf 1008911876090232860) (lf 10671579275) (lf 10671579275)) (node (lf 869299194305118384) (lf 14161313828) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15638241477) (lf 1098968479770247204) (lf 15638241477) (lf 15638241477)) (lf 3408159)) (node (node (lf 31339370061861) (lf 1116979577060163614) (lf 31339370061861) (lf 31339370061861)) (node (lf 44535388872717) (lf 8707655911099364409352) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389501005) (lf 8560054952304818077732) (lf 8389501005) (lf 8389501005)) (lf 3342697))) (node (node (node (lf 7305658333200028598407) (lf 13087801408) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16174686377) (lf 123158724870216) (lf 16174686377) (lf 16174686377)) (node (lf 103367511432038938879508502) (lf 6789203536828359393292) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 136905641320629) (lf 9002812845468741419056) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 3422724115) (lf 1144037463741677664) (lf 3422724115) (lf 3422724115)) (node (lf 12819341483) (lf 1008916274136842312) (lf 12819341483) (lf 12819341483)) (node (lf 1040479) (lf 6789140490831622602772) (lf 1040479) (lf 1040479)) (node (lf 1711436585663037532) (lf 15973449838) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 105014166282395) (lf 138546787221532) (lf 105014166282395) (lf 105014166282395)) (node (lf 117111478853765) (lf 950373883738456132) (lf 117111478853765) (lf 117111478853765)) (node (lf 15503777959) (lf 1098971778305130538) (lf 15503777959) (lf 15503777959)) (lf 3309875)) (node (node (lf 128104447402121) (lf 8855247895680004816936) (lf 128104447402121) (lf 128104447402121)) (node (lf 131405666967695) (lf 134149546344456) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203907735787) (lf 846777896021721124) (lf 140203907735787) (lf 140203907735787)) (lf 3424633)))) (node (node (node (node (lf 1204357) (lf 107212987154460) (lf 1204357) (lf 1204357)) (node (lf 3288686629) (lf 1116985074618302504) (lf 3288686629) (lf 3288686629)) (node (lf 62127843418185) (lf 828750301762093068) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129722695761) (lf 8707628905994274553894) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11476787339) (lf 17046986878) (lf 11476787339) (lf 11476787339)) (node (lf 64325255864341) (lf 138552693194836) (lf 64325255864341) (lf 64325255864341)) (node (lf 8120901705) (lf 8707745985290935238668) (lf 8120901705) (lf 8120901705)) (node (lf 2023543) (lf 9003074054247129382960) (lf 2023543) (lf 2023543))) (node (node (lf 14295670933) (lf 92364077334556) (lf 14295670933) (lf 14295670933)) (node (lf 69823350956063) (lf 8855446074954330406990) (lf 69823350956063) (lf 69823350956063)) (node (lf 942181) (lf 8707664924895688933396) (lf 942181) (lf 942181)) (lf 1148555359906676926)) (node (node (lf 1351717) (lf 7084360459103108497438) (lf 1351717) (lf 1351717)) (node (lf 44535120437257) (lf 6272559592575707807752) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835899593) (lf 107764757299268) (lf 136904835899593) (lf 136904835899593)) (lf 3457357))) (node (node (node (lf 2483101701) (lf 136352529055772) (lf 2483101701) (lf 2483101701)) (node (lf 16040468651) (lf 7822284277342989189172) (lf 16040468651) (lf 16040468651)) (node (lf 131956429430990) (lf 8560027917512914272268) (lf 131956429430990) (lf 131956429430990)) (node (lf 1085498367919587504) (lf 6567833617236861780010) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1155204) (lf 1135012670153392192) (lf 1155204) (lf 1155204)) (node (lf 103915996881045) (lf 8855337980866691924032) (lf 103915996881045) (lf 103915996881045)) (node (lf 1007643) (lf 828750301896310798) (lf 1007643) (lf 1007643)) (node (lf 136905775456441) (lf 882808893406216248) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14563844233) (lf 622620) (lf 14563844233) (lf 14563844233)) (node (lf 175926223028272) (lf 950373879980359692) (lf 175926223028272) (lf 175926223028272)) (node (lf 8929278100447367282850) (lf 129752305074196) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3457297)) (node (node (lf 1035920284480454790) (lf 139648580960286) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8560226109437932765320) (lf 6493992579054663139336) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726059) (lf 6494001601647080685604) (lf 15906726059) (lf 15906726059)) (lf 3440993))) (node (node (node (lf 13221666949) (lf 11275624488) (lf 13221666949) (lf 13221666949)) (node (lf 1071961176328683662) (lf 9372080995515052818484) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 9003002018649834406084) (lf 8560054939110678544396) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 66528306045013) (lf 12617859114) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 3288457225) (lf 136352529055820) (lf 3288457225) (lf 3288457225)) (node (lf 106115288703145) (lf 8855392024062220468288) (lf 106115288703145) (lf 106115288703145)) (node (lf 6241820749) (lf 747685509006147604) (lf 6241820749) (lf 6241820749)) (node (lf 2072827) (lf 134152767569976) (lf 2072827) (lf 2072827))) (node (node (lf 1279038238836817932) (lf 1144019866924613660) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 869298094524989600) (lf 116011094655026) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 15906676901) (lf 801732003874881574) (lf 15906676901) (lf 15906676901)) (lf 3178789)) (node (node (lf 57728185999397) (lf 9371873817837565493278) (lf 57728185999397) (lf 57728185999397)) (node (lf 100344237589254090412032012) (lf 846777894142672904) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1135039063399416036) (lf 6567833613938326896676) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3285391))) (node (node (node (lf 9740205152082650513412) (lf 1597516) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1466419) (lf 13825065036) (lf 1466419) (lf 1466419)) (node (lf 2023641) (lf 97865930522636) (lf 2023641) (lf 2023641)) (node (lf 139104933028069) (lf 8781478938181588418608) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 7748434236364146507923) (lf 756691601501437980) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12684976283) (lf 8855365006862502707272) (lf 12684976283) (lf 12684976283)) (node (lf 2089183) (lf 9002749779680795328532) (lf 2089183) (lf 2089183)) (node (lf 139104664395965) (lf 8707908152260916215888) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 8191210140627843104910) (lf 1135020364117164060) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1026930679425286276) (lf 1062965524495695952) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66528037642341) (lf 103365905481776) (lf 66528037642341) (lf 66528037642341)) (lf 3375425)) (node (node (lf 101716168319113) (lf 123156577386536) (lf 101716168319113) (lf 101716168319113)) (node (lf 8191291231262545068174) (lf 78074720927756) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203907735759) (lf 9002839860469435924516) (lf 140203907735759) (lf 140203907735759)) (lf 3187075)))) (node (node (node (node (lf 1204359) (lf 105564055535644) (lf 1204359) (lf 1204359)) (node (lf 7315218469) (lf 105565196386356) (lf 7315218469) (lf 7315218469)) (node (lf 7583965261) (lf 1044923083876270092) (lf 7583965261) (lf 7583965261)) (node (lf 13577312605488510795824) (lf 8707655927592038826022) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5167489035) (lf 105558217064483) (lf 5167489035) (lf 5167489035)) (node (lf 134702591025331) (lf 138553498501216) (lf 134702591025331) (lf 134702591025331)) (node (lf 1777877) (lf 114358605185036) (lf 1777877) (lf 1777877)) (node (lf 16712130791) (lf 7674674294856513683506) (lf 16712130791) (lf 16712130791))) (node (node (lf 2080563207) (lf 1134999473395925020) (lf 2080563207) (lf 2080563207)) (node (lf 17114341567) (lf 9150666041026793046100) (lf 17114341567) (lf 17114341567)) (node (lf 1925349) (lf 8707691946493453205524) (lf 1925349) (lf 1925349)) (lf 3187075)) (node (node (lf 125906229469349) (lf 9150395795362336374814) (lf 125906229469349) (lf 125906229469349)) (node (lf 99135754527527676485877768) (lf 738678308946083848) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136905372803241) (lf 134153036365940) (lf 136905372803241) (lf 136905372803241)) (lf 3457359))) (node (node (node (lf 4630618117) (lf 10940039198) (lf 4630618117) (lf 4630618117)) (node (lf 12819243151) (lf 9371810779537410097204) (lf 12819243151) (lf 12819243151)) (node (lf 1745107) (lf 6272640659568023879692) (lf 1745107) (lf 1745107)) (node (lf 16577896691) (lf 8560081977201117233194) (lf 16577896691) (lf 16577896691))) (node (node (lf 5301854223) (lf 1144019869408149568) (lf 5301854223) (lf 5301854223)) (node (lf 6936804533563976614036) (lf 927847081589702720) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1810587) (lf 1098966279539032078) (lf 1810587) (lf 1810587)) (node (lf 1121531563521802424) (lf 1071960077756121144) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 972865490509791368) (lf 16107044892) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 106115691421873) (lf 116011094409236) (lf 106115691421873) (lf 106115691421873)) (node (lf 7047258181) (lf 792723705108496420) (lf 7047258181) (lf 7047258181)) (lf 3293461)) (node (node (lf 22542605918217) (lf 7822284265248361283614) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663051) (lf 6494001586253917896712) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234301610) (lf 8560036937906308562980) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3539297))) (node (node (node (lf 2617319431) (lf 864790095440904244) (lf 2617319431) (lf 2617319431)) (node (lf 7583703081) (lf 116561118134336) (lf 7583703081) (lf 7583703081)) (node (lf 9003002017000365523092) (lf 6567833600744187363340) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727329169461) (lf 8707908131370195288106) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5435924489) (lf 1008922871206674467) (lf 5435924489) (lf 5435924489)) (node (lf 136901614280873) (lf 9150593972437638709312) (lf 136901614280873) (lf 136901614280873)) (node (lf 6241755165) (lf 828750302298963988) (lf 6241755165) (lf 6241755165)) (node (lf 2056435) (lf 13154877508) (lf 2056435) (lf 2056435))) (node (node (lf 10478164980977407000588) (lf 1117002666804314140) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1630403) (lf 116011094704184) (lf 1630403) (lf 1630403)) (node (lf 9003074085041038983332) (lf 1098969579281874982) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3162407)) (node (node (lf 57727649128457) (lf 9298239963929923944478) (lf 57727649128457) (lf 57727649128457)) (node (lf 100344827939109294114897932) (lf 1044938476770623496) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 138554371817700) (lf 8707655926492527198244) (lf 138554371817700) (lf 138554371817700)) (lf 3482023))) (node (node (node (lf 11342520453) (lf 15033720928) (lf 11342520453) (lf 11342520453)) (node (lf 12148170899) (lf 16643981388) (lf 12148170899) (lf 12148170899)) (node (lf 1728663) (lf 8707691942095406694412) (lf 1728663) (lf 1728663)) (node (lf 136905641205941) (lf 1062952877964492848) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 29139004465157) (lf 900806791724777500) (lf 29139004465157) (lf 29139004465157)) (node (lf 855787295240175770) (lf 9371954905720602493000) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 12986944728738600517712) (lf 8707628896098669903892) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1139548161054572732) (lf 129756331606096) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 15100813471) (lf 1135023662652096540) (lf 15100813471) (lf 15100813471)) (node (lf 5302198343) (lf 5460866824533992112136) (lf 5302198343) (lf 5302198343)) (node (lf 108807751488355205487820872) (lf 11812470832) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3506497)) (node (node (lf 128105521225897) (lf 139649252048936) (lf 128105521225897) (lf 128105521225897)) (node (lf 1712209) (lf 6493920523659648335884) (lf 1712209) (lf 1712209)) (node (lf 17114718443) (lf 1062952877159186468) (lf 17114718443) (lf 17114718443)) (lf 3416479)))) (node (node (node (node (lf 1335435) (lf 5100560412) (lf 1335435) (lf 1335435)) (node (lf 7315267597) (lf 123157382692916) (lf 7315267597) (lf 7315267597)) (node (lf 7584096337) (lf 6125057699778824273932) (lf 7584096337) (lf 7584096337)) (node (lf 132507192107217) (lf 8707691956389057855526) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 5167620109) (lf 927847087293972544) (lf 5167620109) (lf 5167620109)) (node (lf 99517816152213) (lf 139654083887216) (lf 99517816152213) (lf 99517816152213)) (node (lf 16711885001) (lf 129751768203276) (lf 16711885001) (lf 16711885001)) (node (lf 2039929) (lf 1098981675117740082) (lf 2039929) (lf 2039929))) (node (node (lf 10671546515) (lf 900818886352863260) (lf 10671546515) (lf 10671546515)) (node (lf 1564831) (lf 1004384089891045384) (lf 1564831) (lf 1564831)) (node (lf 1925351) (lf 1044938477575929876) (lf 1925351) (lf 1925351)) (lf 3318163)) (node (node (lf 1026913085091496068) (lf 109961766567966) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 128107132035269) (lf 828750301493657608) (lf 128107132035269) (lf 128107132035269)) (node (lf 9150666052579048063144) (lf 13959954512) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3424597))) (node (node (node (lf 9463472261) (lf 900827138461597726) (lf 9463472261) (lf 9463472261)) (node (lf 16040419495) (lf 1135006070465986612) (lf 16040419495) (lf 16040419495)) (node (lf 1744981) (lf 8707610877302113878028) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 846774597889441834) (lf 2007157) (lf 2007157))) (node (node (lf 10671480967) (lf 109964249628744) (lf 10671480967) (lf 10671480967)) (node (lf 9002857884217955877012) (lf 1135012667535753280) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1663131) (lf 936852086116188174) (lf 1663131) (lf 1663131)) (node (lf 8523849851) (lf 107764488110136) (lf 8523849851) (lf 8523849851))) (node (node (lf 972878685320413320) (lf 900825483422728220) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 106115557171377) (lf 14161182740) (lf 106115557171377) (lf 106115557171377)) (node (lf 7852564549) (lf 882795697656070180) (lf 7852564549) (lf 7852564549)) (lf 3473693)) (node (node (lf 57727649128487) (lf 9298023791147809767454) (lf 57727649128487) (lf 57727649128487)) (node (lf 13893197963) (lf 6567806576947399835656) (lf 13893197963) (lf 13893197963)) (node (lf 68727060930661) (lf 6567806592340562624548) (lf 68727060930661) (lf 68727060930661)) (lf 3309923))) (node (node (node (lf 13355786375) (lf 1008905279020490804) (lf 13355786375) (lf 13355786375)) (node (lf 4362477609) (lf 138551351017536) (lf 4362477609) (lf 4362477609)) (node (lf 778263) (lf 8560081960708442816524) (lf 778263) (lf 778263)) (node (lf 112434676543674628493180980) (lf 6789203556619568693296) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1225023080049508360) (lf 1080987068958376032) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 16711688377) (lf 9298276011418640646208) (lf 16711688377) (lf 16711688377)) (node (lf 16980353237) (lf 10738630676) (lf 16980353237) (lf 16980353237)) (node (lf 1711436586065756268) (lf 13960183888) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10551960965571011592206) (lf 116553870311452) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 97926681079912863791333380) (lf 129756533588076) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040927463) (lf 103365502828586) (lf 16040927463) (lf 16040927463)) (lf 3195179)) (node (node (lf 92919941079177) (lf 98967321215016) (lf 92919941079177) (lf 92919941079177)) (node (lf 100948774286038799349235726) (lf 107761266884616) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 69826438324303) (lf 846774597486788644) (lf 69826438324303) (lf 69826438324303)) (lf 3309941))) (node (node (node (lf 1006739467) (lf 16107044931) (lf 1006739467) (lf 1006739467)) (node (lf 31339638579237) (lf 123159127523406) (lf 31339638579237) (lf 31339638579237)) (node (lf 1630359) (lf 882808890453426188) (lf 1630359) (lf 1630359)) (node (lf 139104664330421) (lf 8560226095687728234544) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10182836931262867980292) (lf 1008893184392282140) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1126003272882405530) (lf 1117005965339246668) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 123709890896033) (lf 6789194534027151147028) (lf 123709890896033) (lf 123709890896033)) (lf 2089087)) (node (node (lf 303139) (lf 1144046255204073500) (lf 303139) (lf 303139)) (node (lf 98531217785703672605851654) (lf 6493884492663606050824) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807751488355205487591464) (lf 1062947379332612146) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3195205)) (node (node (lf 8560118009301034123428) (lf 7822284270745919422504) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5436465229) (lf 8707529812508821061644) (lf 5436465229) (lf 5436465229)) (node (lf 9372026984762366017742) (lf 8707800041680603316260) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3539325))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3473791) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1342130965958639626) (lf 9371810772940340330536) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 6510223439) (lf 765699906978791436) (lf 6510223439) (lf 6510223439)) (node (lf 62129856913489) (lf 134151425392676) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 11476770955) (lf 16912769148) (lf 11476770955) (lf 11476770955)) (node (lf 64324987412501) (lf 123159530176596) (lf 64324987412501) (lf 64324987412501)) (node (lf 8120901717) (lf 12617613324) (lf 8120901717) (lf 8120901717)) (node (lf 9150688575524852891828) (lf 8781695110963702595632) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 14295408787) (lf 11274616860) (lf 14295408787) (lf 14295408787)) (node (lf 139101174472885) (lf 1117024657037197388) (lf 139101174472885) (lf 139101174472885)) (node (lf 1013431976714698912) (lf 96766955749396) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 115457101795695841518534718)) (node (node (lf 1368227) (lf 7084306415907579953182) (lf 1368227) (lf 1368227)) (node (lf 1646665) (lf 76974940848136) (lf 1646665) (lf 1646665)) (node (lf 136904835915945) (lf 1062950677867495480) (lf 136904835915945) (lf 136904835915945)) (lf 3408201))) (node (node (node (lf 1089541) (lf 131948911812636) (lf 1089541) (lf 1089541)) (node (lf 11879669927) (lf 7379562419573154644020) (lf 11879669927) (lf 11879669927)) (node (lf 1080987069898670280) (lf 846766899294666764) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507057660081) (lf 1098981674312433702) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 9463480452) (lf 1080971125838446656) (lf 9463480452) (lf 9463480452)) (node (lf 134702859493557) (lf 7600959383852160712768) (lf 134702859493557) (lf 134702859493557)) (node (lf 761883) (lf 747685508603494414) (lf 761883) (lf 761883)) (node (lf 13872496543862660726840) (lf 9003074055346641010738) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 12416458903) (lf 1135006070465789980) (lf 12416458903) (lf 12416458903)) (node (lf 35738356228145) (lf 950357387305697292) (lf 35738356228145) (lf 35738356228145)) (node (lf 1990851) (lf 8781695095570539806740) (lf 1990851) (lf 1990851)) (lf 3326217)) (node (node (lf 1324114368157466630) (lf 131951999451166) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 128107132035209) (lf 10738532360) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040960235) (lf 1099009161700474990) (lf 16040960235) (lf 16040960235)) (lf 3318163))) (node (node (node (lf 11074117765) (lf 1134996726899245086) (lf 11074117765) (lf 11074117765)) (node (lf 1071961176731369638) (lf 9371954894725486215220) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 102762974726246480931749908) (lf 846770197829599244) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 64329148440629) (lf 8707691958588081111082) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 1006739465) (lf 116561319460940) (lf 1006739465) (lf 1006739465)) (node (lf 66524279119913) (lf 9150512907644345892928) (lf 66524279119913) (lf 66524279119913)) (node (lf 6510321741) (lf 114358739402766) (lf 6510321741) (lf 6510321741)) (node (lf 17114833147) (lf 8781713129760258621496) (lf 17114833147) (lf 17114833147))) (node (node (lf 1302683) (lf 1080969471201902620) (lf 1302683) (lf 1302683)) (node (lf 869299194305118368) (lf 14966620196) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15638241445) (lf 11007164452) (lf 15638241445) (lf 15638241445)) (lf 3473695)) (node (node (lf 26940786647049) (lf 1134993975838081054) (lf 26940786647049) (lf 26940786647049)) (node (lf 59928820162573) (lf 96766150443016) (lf 59928820162573) (lf 59928820162573)) (node (lf 110016824881924623630630988) (lf 8707628904894762926116) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3309933))) (node (node (node (lf 1122313) (lf 13423108168) (lf 1122313) (lf 1122313)) (node (lf 16174817457) (lf 131954818023496) (lf 16174817457) (lf 16174817457)) (node (lf 1777875) (lf 846774595876175884) (lf 1777875) (lf 1777875)) (node (lf 139104664576213) (lf 97868346441776) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10134659219) (lf 1135039060579942512) (lf 10134659219) (lf 10134659219)) (node (lf 12819341467) (lf 1080973869248512072) (lf 12819341467) (lf 12819341467)) (node (lf 778271) (lf 846766899831537684) (lf 778271) (lf 778271)) (node (lf 139105067245757) (lf 16376103028) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 88521357582479) (lf 139646433067036) (lf 88521357582479) (lf 88521357582479)) (node (lf 125908377182341) (lf 1062965523690389572) (lf 125908377182341) (lf 125908377182341)) (node (lf 9076870068535266164902) (lf 11409817642) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3178809)) (node (node (lf 101716705222821) (lf 105564391079976) (lf 101716705222821) (lf 101716705222821)) (node (lf 131405532717199) (lf 720654015100207116) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194347) (lf 7674674287159932289060) (lf 16175194347) (lf 16175194347)) (lf 3449251)))) (node (node (node (node (lf 1335429) (lf 286748) (lf 1335429) (lf 1335429)) (node (lf 3288686605) (lf 8265096200508301541416) (lf 3288686605) (lf 3288686605)) (node (lf 5436448841) (lf 103364831576076) (lf 5436448841) (lf 5436448841)) (node (lf 62129722695729) (lf 6789194543922755797030) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 13624270987) (lf 17046683715) (lf 13624270987) (lf 13624270987)) (node (lf 64324987297813) (lf 139652204838996) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101272277) (lf 107761535320076) (lf 15101272277) (lf 15101272277)) (node (lf 8523817079) (lf 129754184122416) (lf 8523817079) (lf 8523817079))) (node (node (lf 954862087049461892) (lf 954855485616750620) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 174830805049374) (lf 9371954909019137376334) (lf 174830805049374) (lf 174830805049374)) (node (lf 942183) (lf 9002812830075578630164) (lf 942183) (lf 942183)) (lf 1148553160883421374)) (node (node (lf 3557105701) (lf 7379508364282998194206) (lf 3557105701) (lf 3557105701)) (node (lf 57729259970569) (lf 846758102933078024) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835899561) (lf 114361827065936) (lf 136904835899561) (lf 136904835899561)) (lf 3490125))) (node (node (node (lf 4630585349) (lf 138551552344092) (lf 4630585349) (lf 4630585349)) (node (lf 12819243175) (lf 8855301945472603127860) (lf 12819243175) (lf 12819243175)) (node (lf 1080987069898670280) (lf 8707601870102859120652) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 8892402629997261095088) (lf 6789194546121779052586) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1171471) (lf 1135012667535679552) (lf 1171471) (lf 1171471)) (node (lf 134702859460773) (lf 9150485886046581620800) (lf 134702859460773) (lf 134702859460773)) (node (lf 1810643) (lf 103364831592462) (lf 1810643) (lf 1810643)) (node (lf 136905641238713) (lf 936852088934760504) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12416458889) (lf 13825064988) (lf 12416458889) (lf 12416458889)) (node (lf 1441187619047669808) (lf 1062965519932293132) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1876069) (lf 134150351650836) (lf 1876069) (lf 1876069)) (lf 3522833)) (node (node (lf 1384489) (lf 7379562407478526738462) (lf 1384489) (lf 1384489)) (node (lf 8560262138234951729288) (lf 846766899026231304) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846282987) (lf 6789149506826970382372) (lf 16846282987) (lf 16846282987)) (lf 3473761))) (node (node (node (lf 13221798021) (lf 12080930868) (lf 13221798021) (lf 13221798021)) (node (lf 1450033) (lf 109964048269376) (lf 1450033) (lf 1450033)) (node (lf 8117540287063797563540) (lf 8707628891700623392780) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 66528306044981) (lf 8707746001783609655338) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 5435940873) (lf 138551552344140) (lf 5435940873) (lf 5435940873)) (node (lf 12953526453) (lf 9150539929242110165056) (lf 12953526453) (lf 12953526453)) (node (lf 8389369941) (lf 765699907515662356) (lf 8389369941) (lf 8389369941)) (node (lf 17114816755) (lf 882809993186279486) (lf 17114816755) (lf 17114816755))) (node (node (lf 10478164980977407000588) (lf 109956263641116) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 565315) (lf 950367285460631602) (lf 565315) (lf 565315)) (node (lf 16443547845) (lf 828753601639153702) (lf 16443547845) (lf 16443547845)) (lf 3195173)) (node (node (lf 57727112224777) (lf 9150539910550412492830) (lf 57727112224777) (lf 57727112224777)) (node (lf 100344827885064449117683724) (lf 8707691939896383438856) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1135039063399416036) (lf 6789194542823244169252) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3342703))) (node (node (node (lf 11342520455) (lf 13826023502) (lf 11342520455) (lf 11342520455)) (node (lf 1378130076700524562) (lf 14227767372) (lf 1378130076700524562) (lf 1378130076700524562)) (node (lf 1777815) (lf 846777894411108364) (lf 1777815) (lf 1777815)) (node (lf 139104933028053) (lf 9002839867066505691184) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1220629) (lf 810734797835190300) (lf 1220629) (lf 1220629)) (node (lf 16845873323) (lf 9371873840927309676616) (lf 16845873323) (lf 16845873323)) (node (lf 1826975) (lf 90169885884436) (lf 1826975) (lf 1826975)) (node (lf 139104127525053) (lf 8781695128555888640080) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 8191210140627843072142) (lf 1144027563506122780) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8412670170696942895236) (lf 1099008065611399276) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66528037642313) (lf 882802294725836848) (lf 66528037642313) (lf 66528037642313)) (lf 3408193)) (node (node (lf 128105521160357) (lf 131952670539816) (lf 128105521160357) (lf 128105521160357)) (node (lf 8781650092566125297806) (lf 720657313635139596) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17114734831) (lf 101166076067876) (lf 17114734831) (lf 17114734831)) (lf 3219847)))) (node (node (node (node (lf 1335431) (lf 107215269134364) (lf 1335431) (lf 1335431)) (node (lf 7315218445) (lf 12080218164) (lf 7315218445) (lf 7315218445)) (node (lf 62128917192777) (lf 1062937482385784844) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577312605488242360368) (lf 96768163708966) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 42333143932939) (lf 105564055633984) (lf 42333143932939) (lf 42333143932939)) (node (lf 103915996995749) (lf 139653010145376) (lf 103915996995749) (lf 103915996995749)) (node (lf 15101272265) (lf 8707908114877520871436) (lf 15101272265) (lf 15101272265)) (node (lf 17114783987) (lf 8707691962986127622194) (lf 17114783987) (lf 17114783987))) (node (node (lf 1237139) (lf 1144006672784883740) (lf 1237139) (lf 1237139)) (node (lf 12953575583) (lf 9298239993616737894484) (lf 12953575583) (lf 12953575583)) (node (lf 1990885) (lf 9002839851673342902292) (lf 1990885) (lf 1990885)) (lf 3195139)) (node (node (lf 125906229436549) (lf 9297969747952281223198) (lf 125906229436549) (lf 125906229436549)) (node (lf 99135754527527676485861384) (lf 747685508200841224) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 132506789159081) (lf 1540256) (lf 132506789159081) (lf 132506789159081)) (lf 3539279))) (node (node (node (lf 2483200005) (lf 13087522846) (lf 2483200005) (lf 2483200005)) (node (lf 16040583345) (lf 900818886621462580) (lf 16040583345) (lf 16040583345)) (node (lf 1728707) (lf 6494001588452941152268) (lf 1728707) (lf 1728707)) (node (lf 16846332147) (lf 8707655929791062081578) (lf 16846332147) (lf 16846332147))) (node (node (lf 10671480971) (lf 1144019866924638272) (lf 10671480971) (lf 10671480971)) (node (lf 9002857885867424759972) (lf 1008911876090331200) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2056403) (lf 846766899428884494) (lf 2056403) (lf 2056403)) (node (lf 9187586568371679461560) (lf 1098981675520393272) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 972878685320429716) (lf 16643981340) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 106115691421857) (lf 950367283447365652) (lf 106115691421857) (lf 106115691421857)) (node (lf 7047258149) (lf 801730904363253796) (lf 7047258149) (lf 7047258149)) (lf 3375389)) (node (node (lf 57727112241189) (lf 8265006123018195828766) (lf 57727112241189) (lf 57727112241189)) (node (lf 5302231115) (lf 846767998537875464) (lf 5302231115) (lf 5302231115)) (node (lf 1941613) (lf 8707610890496253411364) (lf 1941613) (lf 1941613)) (lf 3162467))) (node (node (node (lf 2617368583) (lf 864790088998453300) (lf 2617368583) (lf 2617368583)) (node (lf 532529) (lf 123158187999296) (lf 532529) (lf 532529)) (node (lf 729159) (lf 6789194529629104635916) (lf 729159) (lf 729159)) (node (lf 64328208916533) (lf 9003074050948594499626) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 5436219405) (lf 1008922871206674499) (lf 5436219405) (lf 5436219405)) (node (lf 16711622837) (lf 9150666030031676768320) (lf 16711622837) (lf 16711622837)) (node (lf 8389369885) (lf 103364831641620) (lf 8389369885) (lf 8389369885)) (node (lf 2056427) (lf 1062963873886077008) (lf 2056427) (lf 2056427))) (node (node (lf 1279072873654419468) (lf 1135017065582231580) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1663171) (lf 1062965522885083192) (lf 1663171) (lf 1663171)) (node (lf 7449944167) (lf 792727003643379754) (lf 7449944167) (lf 7449944167)) (lf 3211559)) (node (node (lf 57728185999369) (lf 9298275992726942973982) (lf 57728185999369) (lf 57728185999369)) (node (lf 1695823) (lf 1098981672299167752) (lf 1695823) (lf 1695823)) (node (lf 138554573168868) (lf 9002803831672416895012) (lf 138554573168868) (lf 138554573168868)) (lf 3506545))) (node (node (node (lf 13490004101) (lf 15033983072) (lf 13490004101) (lf 13490004101)) (node (lf 16308936883) (lf 16912449612) (lf 16308936883) (lf 16308936883)) (node (lf 2023647) (lf 8781478918390379118604) (lf 2023647) (lf 2023647)) (node (lf 136905641074869) (lf 12617908272) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 46731190509573) (lf 86866519113756) (lf 46731190509573) (lf 46731190509573)) (node (lf 1126004373065187498) (lf 9372081006510169096264) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1585320401457348696) (lf 9002776801278559600660) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1139548160517701820) (lf 130855843250256) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 123708011454623) (lf 1144030862041055260) (lf 123708011454623) (lf 123708011454623)) (node (lf 6912811079) (lf 720652915320127496) (lf 6912811079) (lf 6912811079)) (node (lf 108807751488355205487820840) (lf 828760198708920370) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3522881)) (node (node (lf 128104984289417) (lf 7379562412976084877352) (lf 128104984289417) (lf 128104984289417)) (node (lf 44535523156041) (lf 6567707499954620760076) (lf 44535523156041) (lf 44535523156041)) (node (lf 140203773452495) (lf 1098981674178215972) (lf 140203773452495) (lf 140203773452495)) (lf 3441021)))) (node (node (node (node (lf 1597579) (lf 13086851100) (lf 1597579) (lf 1597579)) (node (lf 7315169293) (lf 131953475846196) (lf 7315169293) (lf 7315169293)) (node (lf 123709085573321) (lf 6272631652368769122316) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192107185) (lf 101166210285606) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 630797) (lf 954868685058244672) (lf 630797) (lf 630797)) (node (lf 134702322573477) (lf 138555109113976) (lf 134702322573477) (lf 134702322573477)) (node (lf 1777865) (lf 130851279847436) (lf 1777865) (lf 1777865)) (node (lf 66528306077753) (lf 12617924658) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10805764245) (lf 98961147199516) (lf 10805764245) (lf 10805764245)) (node (lf 2089151) (lf 1004400582565707784) (lf 2089151) (lf 2089151)) (node (lf 1892547) (lf 1098981673104474132) (lf 1892547) (lf 1892547)) (lf 3326211)) (node (node (lf 8412526037914533249156) (lf 10603823134) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 114912455598217) (lf 103364831543304) (lf 114912455598217) (lf 114912455598217)) (node (lf 8855486620552901755048) (lf 1062977066146562152) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3473749))) (node (node (node (lf 10000343173) (lf 107212987531294) (lf 10000343173) (lf 10000343173)) (node (lf 12819193999) (lf 8265069185507607035956) (lf 12819193999) (lf 12819193999)) (node (lf 64327135043605) (lf 91268860657676) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727597867123) (lf 8707664936990316838954) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 113810124955783) (lf 954873085252239432) (lf 113810124955783) (lf 113810124955783)) (node (lf 9002857885867424645268) (lf 1144019866924712000) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2056347) (lf 1062952875682791438) (lf 2056347) (lf 2056347)) (node (lf 8389615731) (lf 9002947957855609290808) (lf 8389615731) (lf 8389615731))) (node (node (lf 1269787) (lf 105558217064476) (lf 1269787) (lf 1269787)) (node (lf 106115557171361) (lf 14161510560) (lf 106115557171361) (lf 106115557171361)) (node (lf 6778560549) (lf 936838893184614436) (lf 6778560549) (lf 6778560549)) (lf 3490077)) (node (node (lf 31338833174537) (lf 9371810767442782191646) (lf 31338833174537) (lf 31338833174537)) (node (lf 1053955576127045770) (lf 6789167505832317108232) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 68727060930637) (lf 6789167521225479897124) (lf 68727060930637) (lf 68727060930637)) (lf 3178857))) (node (node (node (lf 11208351879) (lf 1116999922052169780) (lf 11208351879) (lf 11208351879)) (node (lf 62126769446953) (lf 139650862661696) (lf 62126769446953) (lf 62126769446953)) (node (lf 974919) (lf 8707655913298387664908) (lf 974919) (lf 974919)) (node (lf 112434676557187076642734132) (lf 8560090987698906873904) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1225023082331226124) (lf 1135030259721961507) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 16711622825) (lf 9372062987713613070400) (lf 16711622825) (lf 16711622825)) (node (lf 138553499295956) (lf 6272631656766815633428) (lf 138553499295956) (lf 138553499295956)) (node (lf 1711436586065756252) (lf 1099005865044639848) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 10551960982613777399830) (lf 123151745384476) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 97926681115941660810297348) (lf 134154580099188) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577798375) (lf 882798996190953514) (lf 16577798375) (lf 16577798375)) (lf 3391789)) (node (node (lf 128104447402149) (lf 7084360464600666636328) (lf 128104447402149) (lf 128104447402149)) (node (lf 100949364644900102929465358) (lf 8560226073697495678984) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69826438291535) (lf 8707664933691781955620) (lf 69826438291535) (lf 69826438291535)) (lf 3252619))) (node (node (node (lf 2885787659) (lf 16107724912) (lf 2885787659) (lf 2885787659)) (node (lf 31339638579221) (lf 131955220676686) (lf 31339638579221) (lf 31339638579221)) (node (lf 2023575) (lf 936852085981970444) (lf 2023575) (lf 2023575)) (node (lf 134705544077493) (lf 8707800048277673082928) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10182981046450943836164) (lf 1080950779503951900) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1126004372394033306) (lf 1144027563506122828) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 123709622460577) (lf 8560081965106489327636) (lf 123709622460577) (lf 123709622460577)) (lf 14093884496544902529118)) (node (node (lf 319523) (lf 1135043453861691420) (lf 319523) (lf 319523)) (node (lf 13893181639) (lf 6567671468958578475016) (lf 13893181639) (lf 13893181639)) (node (lf 108807751488355205353373736) (lf 1098976176351641650) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3260741)) (node (node (lf 8560081976655523119240) (lf 8265006128515753967656) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 53331750412361) (lf 9002677717688710758412) (lf 53331750412361) (lf 53331750412361)) (node (lf 1974385) (lf 114360215797796) (lf 1974385) (lf 1974385)) (lf 3359103))))) (node (node (node (node (node (lf 1106053) (lf 3506559) (lf 1106053) (lf 1106053)) (node (lf 1400971) (lf 7822320299542938452008) (lf 1400971) (lf 1400971)) (node (lf 7583965263) (lf 792721504743063564) (lf 7583965263) (lf 7583965263)) (node (lf 62129856913457) (lf 6494019617145101828134) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 13624254603) (lf 16913031292) (lf 13624254603) (lf 13624254603)) (node (lf 31339638464533) (lf 131955623329876) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510288969) (lf 104463000387596) (lf 6510288969) (lf 6510288969)) (node (lf 9298262528114529304756) (lf 127555160834096) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 12147925125) (lf 864783491727163420) (lf 12147925125) (lf 12147925125)) (node (lf 138551351550132) (lf 1144046255204073548) (lf 138551351550132) (lf 138551351550132)) (node (lf 1013431976446263456) (lf 6789203541226405904404) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 1148555360443678942)) (node (node (lf 1400995) (lf 9371702681051725103134) (lf 1400995) (lf 1400995)) (node (lf 57729259987013) (lf 720654014831771656) (lf 57729259987013) (lf 57729259987013)) (node (lf 136905372803301) (lf 1098979474886524984) (lf 136905372803301) (lf 136905372803301)) (lf 3424585))) (node (node (node (lf 872488965) (lf 131948912074780) (lf 872488965) (lf 872488965)) (node (lf 12819243179) (lf 864790089602433076) (lf 12819243179) (lf 12819243179)) (node (lf 123159329751240) (lf 7231862344203410636812) (lf 123159329751240) (lf 123159329751240)) (node (lf 132506789224625) (lf 12617826342) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1155210) (lf 1116999922857476160) (lf 1155210) (lf 1155210)) (node (lf 101716973625493) (lf 7822320312737077985344) (lf 101716973625493) (lf 101716973625493)) (node (lf 1007691) (lf 765699907113009166) (lf 1007691) (lf 1007691)) (node (lf 13872496542763149099064) (lf 129754318340146) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10805747849) (lf 12885426204) (lf 10805747849) (lf 10805747849)) (node (lf 1441187619047669808) (lf 116011094343692) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1990819) (lf 8781713109969049321492) (lf 1990819) (lf 1990819)) (lf 3375377)) (node (node (lf 11342766215) (lf 136350046027806) (lf 11342766215) (lf 11342766215)) (node (lf 8560262142083443769540) (lf 6125057697579801018376) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16846266603) (lf 16375873652) (lf 16846266603) (lf 16846266603)) (lf 3375457))) (node (node (node (lf 13221601413) (lf 1135014319085289502) (lf 13221601413) (lf 13221601413)) (node (lf 1071961176731369614) (lf 9150666023434607001652) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 134704738771141) (lf 7231889365801174908940) (lf 134704738771141) (lf 134704738771141)) (node (lf 68727597867093) (lf 936852087995236394) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3288457229) (lf 123158389325900) (lf 3288457229) (lf 3288457229)) (node (lf 66524816023593) (lf 9298086860234290741312) (lf 66524816023593) (lf 66524816023593)) (node (lf 8389402717) (lf 130851414065166) (lf 8389402717) (lf 8389402717)) (node (lf 16980599027) (lf 9003074058645175894072) (lf 16980599027) (lf 16980599027))) (node (node (lf 1269907) (lf 1116998268757737500) (lf 1269907) (lf 1269907)) (node (lf 869299194305052832) (lf 116011094556710) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 16443613413) (lf 765703206855852070) (lf 16443613413) (lf 16443613413)) (lf 3490079)) (node (node (lf 57727649128485) (lf 1144001175227039774) (lf 57727649128485) (lf 57727649128485)) (node (lf 59928551661581) (lf 846774595607740424) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091627) (lf 9002776810074652622884) (lf 139104396091627) (lf 139104396091627)) (lf 3162479))) (node (node (node (lf 40134925950983) (lf 13423370312) (lf 40134925950983) (lf 40134925950983)) (node (lf 132504104607913) (lf 138551887888456) (lf 132504104607913) (lf 132504104607913)) (node (lf 1827033) (lf 8707664920497642422284) (lf 1827033) (lf 1827033)) (node (lf 139104664576181) (lf 8560118009296671146032) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10403094675) (lf 1135043458626453624) (lf 10403094675) (lf 10403094675)) (node (lf 12685041835) (lf 1144024264971223112) (lf 12685041835) (lf 12685041835)) (node (lf 1843423) (lf 7231862348601457147924) (lf 1843423) (lf 1843423)) (node (lf 139105067180221) (lf 114362363281476) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 8191075032088930599054) (lf 954876376337989660) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1026937276696404162) (lf 1098994320709419076) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1908841) (lf 801737501433020464) (lf 1908841) (lf 1908841)) (lf 3244351)) (node (node (lf 97318121808009) (lf 11274911784) (lf 97318121808009) (lf 97318121808009)) (node (lf 131405532684431) (lf 6789041407241773760524) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203907735783) (lf 8560118002699601379364) (lf 140203907735783) (lf 140203907735783)) (lf 3506553)))) (node (node (node (node (lf 1597573) (lf 1335324) (lf 1597573) (lf 1597573)) (node (lf 7315267627) (lf 8855392010868080934952) (lf 7315267627) (lf 7315267627)) (node (lf 62128917192781) (lf 882793497290637324) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129722499121) (lf 846773498109362214) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 13624500363) (lf 17047249022) (lf 13624500363) (lf 13624500363)) (node (lf 103916265447603) (lf 131956428636256) (lf 103916265447603) (lf 103916265447603)) (node (lf 14564368585) (lf 8707800028486463782924) (lf 14564368585) (lf 14564368585)) (node (lf 16712130803) (lf 134152230699056) (lf 16712130803) (lf 16712130803))) (node (node (lf 1237015) (lf 1008898681950502940) (lf 1237015) (lf 1237015)) (node (lf 1581247) (lf 9298276019115222040654) (lf 1581247) (lf 1581247)) (node (lf 106994141370981130044981282) (lf 97866467393556) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 9408965512754617893054)) (node (node (lf 88255274414891845003001860) (lf 7822230222052832739358) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 99135754527527676485877828) (lf 8707529810309797806088) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 128108474212521) (lf 127555966599272) (lf 128108474212521) (lf 128108474212521)) (lf 3359055))) (node (node (node (lf 1409392645) (lf 878294296917508126) (lf 1409392645) (lf 1409392645)) (node (lf 11879637135) (lf 9150449850652492824628) (lf 11879637135) (lf 11879637135)) (node (lf 131956429430984) (lf 9002749775282748817420) (lf 131956429430984) (lf 131956429430984)) (node (lf 1085498367650955440) (lf 846773498377797674) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 2080497675) (lf 1135014321366990912) (lf 2080497675) (lf 2080497675)) (node (lf 134702859460757) (lf 9298059838636526469184) (lf 134702859460757) (lf 134702859460757)) (node (lf 1810635) (lf 936836692953399310) (lf 1810635) (lf 1810635)) (node (lf 1121531563521933528) (lf 1044938479991849016) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 14564139169) (lf 14227767324) (lf 14564139169) (lf 14564139169)) (node (lf 175926222979120) (lf 1098994316951322636) (lf 175926222979120) (lf 175926222979120)) (node (lf 7315726437) (lf 747687708834709540) (lf 7315726437) (lf 7315726437)) (lf 3178773)) (node (node (lf 26940786663461) (lf 864777994974527518) (lf 26940786663461) (lf 26940786663461)) (node (lf 8560262142083443769480) (lf 8707601867903835865096) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040943819) (lf 846768000416923684) (lf 16040943819) (lf 16040943819)) (lf 3490145))) (node (node (node (lf 7231862348606289805445) (lf 13087703092) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 4362477609) (lf 12885524544) (lf 4362477609) (lf 4362477609)) (node (lf 9003002018649834406036) (lf 9002776796880513089548) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 66528305913909) (lf 107763548586026) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 5436219407) (lf 139648916504652) (lf 5436219407) (lf 5436219407)) (node (lf 136902151184565) (lf 9298113881832055013440) (lf 136902151184565) (lf 136902151184565)) (node (lf 6241820701) (lf 792721505279934484) (lf 6241820701) (lf 6241820701)) (node (lf 17114816747) (lf 1044939579771912254) (lf 17114816747) (lf 17114816747))) (node (node (lf 1279072873654468628) (lf 927851479636181020) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 581699) (lf 1062965522482430002) (lf 581699) (lf 581699)) (node (lf 16443547813) (lf 103365234393126) (lf 16443547813) (lf 16443547813)) (lf 3227941)) (node (node (lf 31339370061833) (lf 9298113863140357341214) (lf 31339370061833) (lf 31339370061833)) (node (lf 100344827939109294114947084) (lf 101164197019656) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 131957302051044) (lf 846773497975144484) (lf 131957302051044) (lf 131957302051044)) (lf 3375473))) (node (node (node (lf 13490004103) (lf 14228414548) (lf 13490004103) (lf 13490004103)) (node (lf 11289920812058490978322) (lf 15033172044) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1728711) (lf 7231952416195958210572) (lf 1728711) (lf 1728711)) (node (lf 139104933028021) (lf 101166881374256) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 46731190509587) (lf 10603446300) (lf 46731190509587) (lf 46731190509587)) (node (lf 12013887643) (lf 8265096218100487585864) (lf 12013887643) (lf 12013887643)) (node (lf 1843297) (lf 6494019607249497178132) (lf 1843297) (lf 1843297)) (node (lf 1139548161054703836) (lf 127557308317776) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 8191210140077751713934) (lf 1080980466318344220) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1026937276495052932) (lf 15839420524) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66528037642281) (lf 1062946279820984368) (lf 66528037642281) (lf 66528037642281)) (lf 3440961)) (node (node (lf 128104447385737) (lf 136350717116456) (lf 128104447385737) (lf 128104447385737)) (node (lf 8781650092566125265038) (lf 6051198665889813790732) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175194319) (lf 936852087592583204) (lf 16175194319) (lf 16175194319)) (lf 3375485)))) (node (node (node (node (lf 1597575) (lf 109962102112284) (lf 1597575) (lf 1597575)) (node (lf 3288637453) (lf 113261777895476) (lf 3288637453) (lf 3288637453)) (node (lf 6510223433) (lf 1098966279404814348) (lf 6510223433) (lf 6510223433)) (node (lf 13577312604388730732592) (lf 846777896155938854) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1946263557) (lf 105558217089088) (lf 1946263557) (lf 1946263557)) (node (lf 103915996995733) (lf 136355548954736) (lf 103915996995733) (lf 103915996995733)) (node (lf 16711950553) (lf 127552744914956) (lf 16711950553) (lf 16711950553)) (node (lf 17114783975) (lf 9002839868166017318962) (lf 17114783975) (lf 17114783975))) (node (node (lf 1302679) (lf 12080021532) (lf 1302679) (lf 1302679)) (node (lf 17114341567) (lf 9298276037806919712880) (lf 17114341567) (lf 17114341567)) (node (lf 1876163) (lf 101165002326036) (lf 1876163) (lf 1876163)) (lf 3252619)) (node (node (lf 810740302977712260) (lf 9371756724247253647390) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 128106595147973) (lf 765699906710355976) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835670185) (lf 1062957274937262148) (lf 136904835670185) (lf 136904835670185)) (lf 3375445))) (node (node (node (lf 4630683653) (lf 864780749256523806) (lf 4630683653) (lf 4630683653)) (node (lf 16040468623) (lf 9371846808334429126708) (lf 16040468623) (lf 16040468623)) (node (lf 1990867) (lf 6789149493632830849036) (lf 1990867) (lf 1990867)) (node (lf 16443662515) (lf 9002803834970951778346) (lf 16443662515) (lf 16443662515))) (node (node (lf 113810124955787) (lf 1144021520621748288) (lf 113810124955787) (lf 113810124955787)) (node (lf 9002857885867424759956) (lf 1080969471202000960) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1728667) (lf 6789167509130851991566) (lf 1728667) (lf 1728667)) (node (lf 1121531562716496056) (lf 12617973816) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 972878684649324680) (lf 16912449564) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 106115691389105) (lf 1062965520469164052) (lf 106115691389105) (lf 106115691389105)) (node (lf 7852630117) (lf 828752502127525924) (lf 7852630117) (lf 7852630117)) (lf 3391773)) (node (node (lf 31339370061863) (lf 8855301933377975222302) (lf 31339370061863) (lf 31339370061863)) (node (lf 5167996939) (lf 91268592222216) (lf 5167996939) (lf 5167996939)) (node (lf 62129722712141) (lf 91270471270436) (lf 62129722712141) (lf 62129722712141)) (lf 3195235))) (node (node (node (lf 9597689991) (lf 954870335466537012) (lf 9597689991) (lf 9597689991)) (node (lf 7583834161) (lf 131954281152576) (lf 7583834161) (lf 7583834161)) (node (lf 974937) (lf 846773496364531724) (lf 974937) (lf 974937)) (node (lf 112434676557187077582389300) (lf 129753781469226) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 5436219401) (lf 1117009268907638868) (lf 5436219401) (lf 5436219401)) (node (lf 12953526441) (lf 9298239982621621616704) (lf 12953526441) (lf 12953526441)) (node (lf 15101305045) (lf 1062937482922655764) (lf 15101305045) (lf 15101305045)) (node (lf 2072701) (lf 1071971073140834384) (lf 2072701) (lf 2072701))) (node (node (lf 1302559) (lf 1144024264971190300) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 116011631607876) (lf 1613893) (lf 1613893)) (node (lf 7047274535) (lf 801734202898137130) (lf 7047274535) (lf 7047274535)) (lf 3326247)) (node (node (lf 97318121824421) (lf 9372062969021915398174) (lf 97318121824421) (lf 97318121824421)) (node (lf 61028331806735) (lf 12617580552) (lf 61028331806735) (lf 61028331806735)) (node (lf 1957999) (lf 96768029491236) (lf 1957999) (lf 1957999)) (lf 3195253))) (node (node (node (lf 13490266249) (lf 16107044899) (lf 13490266249) (lf 13490266249)) (node (lf 1089970077883973778) (lf 17046683724) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1826967) (lf 9002839847275296391180) (lf 1826967) (lf 1826967)) (node (lf 139104664461525) (lf 8707746005082144538672) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 46732801187861) (lf 927828389891653660) (lf 46732801187861) (lf 46732801187861)) (node (lf 1126004373065187482) (lf 1008919572671742028) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 1585320401457348688) (lf 93468420816916) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9335178535360133824700) (lf 8781713156148537688168) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 15101075617) (lf 1117024657037197340) (lf 15101075617) (lf 15101075617)) (node (lf 4899528711) (lf 6051162634893771505672) (lf 4899528711) (lf 4899528711)) (node (lf 108807456308923179341512744) (lf 103366039699506) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3547567)) (node (node (lf 128105521160329) (lf 864783492532666408) (lf 128105521160329) (lf 128105521160329)) (node (lf 53331750412365) (lf 6789068428839538032652) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114718439) (lf 12617809956) (lf 17114718439) (lf 17114718439)) (lf 3473789)))) (node (node (node (node (lf 1335443) (lf 116559171977244) (lf 1335443) (lf 1335443)) (node (lf 11068532859376584917004) (lf 136351522422836) (lf 11068532859376584917004) (lf 11068532859376584917004)) (node (lf 132505178595529) (lf 6493992581253686394892) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507191877809) (lf 855787294433984550) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5167620109) (lf 954870336271843392) (lf 5167620109) (lf 5167620109)) (node (lf 134702322573461) (lf 139654620758136) (lf 134702322573461) (lf 134702322573461)) (node (lf 2040025) (lf 134149814779916) (lf 2040025) (lf 2040025)) (node (lf 13872496543863466164312) (lf 8707908135768241799218) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10134659209) (lf 927840484519739420) (lf 10134659209) (lf 10134659209)) (node (lf 17114325151) (lf 950360685572194312) (lf 17114325151) (lf 17114325151)) (node (lf 1990891) (lf 12617678868) (lf 1990891) (lf 1990891)) (lf 3178761)) (node (node (lf 1026919682161262724) (lf 113260301500446) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 128107668906181) (lf 1044923083607834632) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449976939) (lf 15570567272) (lf 7449976939) (lf 7449976939)) (lf 3490133))) (node (node (node (lf 11074084997) (lf 954870333990141982) (lf 11074084997) (lf 11074084997)) (node (lf 16040419471) (lf 8855392017465150701620) (lf 16040419471) (lf 16040419471)) (node (lf 102762974726248130400632900) (lf 6494019602851450667020) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 66528306159701) (lf 846777896424374314) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 13892706439) (lf 1080973874818842696) (lf 13892706439) (lf 13892706439)) (node (lf 1515577) (lf 7822347334334842257472) (lf 1515577) (lf 1515577)) (node (lf 9224371956932425629850) (lf 12617629710) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8389615723) (lf 114361557975096) (lf 8389615723) (lf 8389615723))) (node (node (lf 2080612379) (lf 927847081589604380) (lf 2080612379) (lf 2080612379)) (node (lf 106115557105825) (lf 1826976) (lf 106115557105825) (lf 106115557105825)) (node (lf 15906709733) (lf 1062939682751217700) (lf 15906709733) (lf 15906709733)) (lf 3522845)) (node (node (lf 57728185999399) (lf 9371846796239801221150) (lf 57728185999399) (lf 57728185999399)) (node (lf 59928551710789) (lf 8707628889501600137224) (lf 59928551710789) (lf 59928551710789)) (node (lf 8389533805) (lf 846770199440212004) (lf 8389533805) (lf 8389533805)) (lf 3211625))) (node (node (node (lf 11208417415) (lf 1135014320561684532) (lf 11208417415) (lf 11208417415)) (node (lf 7583834161) (lf 13422395464) (lf 7583834161) (lf 7583834161)) (node (lf 581655) (lf 9002803818478277361676) (lf 581655) (lf 581655)) (node (lf 139104933028083) (lf 8707664940288851722288) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1225023082331226120) (lf 1135030259721961539) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 1116998273120764072) (lf 9372081002112122585152) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 794719) (lf 6493992585651732906004) (lf 794719) (lf 794719)) (node (lf 1711436586065690716) (lf 15570796648) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 10551960982613777399822) (lf 131948912148508) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 97926681115943859833552900) (lf 1728700) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638257863) (lf 1044928582776586282) (lf 15638257863) (lf 15638257863)) (lf 3457325)) (node (node (lf 101716705222823) (lf 7379508369780556333096) (lf 101716705222823) (lf 101716705222823)) (node (lf 100949364644900102929432590) (lf 114358336749576) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 110621361578709332567834702) (lf 9002812838871671652388) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3375481))) (node (node (node (lf 2885804043) (lf 16644333688) (lf 2885804043) (lf 2885804043)) (node (lf 64325255864371) (lf 136353267253326) (lf 64325255864371) (lf 64325255864371)) (node (lf 9076798002143725928598) (lf 1044938477039058956) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 9298276040563618513108) (lf 8781587024572645507120) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10182981059645083369476) (lf 1116979577059786780) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12953559221) (lf 1117009263874179148) (lf 12953559221) (lf 12953559221)) (node (lf 1013431976714764496) (lf 8707655917696434176020) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 14093884496544902398014)) (node (node (lf 352291) (lf 1144052852273938460) (lf 352291) (lf 352291)) (node (lf 13490512007) (lf 6789032397843495747592) (lf 13490512007) (lf 13490512007)) (node (lf 136905372803303) (lf 11946688562) (lf 136905372803303) (lf 136905372803303)) (lf 3293509)) (node (node (lf 8560118009301034123400) (lf 8855301938875533361192) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 62127843434569) (lf 81373255860236) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856946281) (lf 8707908128071660404772) (lf 62129856946281) (lf 62129856946281)) (lf 3383707))))) (node (node (node (node (node (lf 1138821) (lf 3539327) (lf 1138821) (lf 1138821)) (node (lf 1925291) (lf 9150485872852442087464) (lf 1925291) (lf 1925291)) (node (lf 53331750395977) (lf 801728703997820940) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856716849) (lf 6789167522324991524902) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10403045515) (lf 17046683683) (lf 10403045515) (lf 10403045515)) (node (lf 64325255864357) (lf 136353669906516) (lf 64325255864357) (lf 64325255864357)) (node (lf 8120967257) (lf 7674728317161321299980) (lf 8120967257) (lf 8120967257)) (node (lf 9298276040562678857908) (lf 8781713125362212110384) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 14295408773) (lf 900812289282998300) (lf 14295408773) (lf 14295408773)) (node (lf 1564735) (lf 1144052852273938508) (lf 1564735) (lf 1564735)) (node (lf 843877) (lf 846774596413046804) (lf 843877) (lf 843877)) (lf 1148555360443547838)) (node (node (lf 1466531) (lf 98966650126366) (lf 1466531) (lf 1466531)) (node (lf 57729796874309) (lf 720657313366704136) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789388489) (lf 12349341752) (lf 132506789388489) (lf 132506789388489)) (lf 3391821))) (node (node (node (lf 1409359877) (lf 131954482479132) (lf 1409359877) (lf 1409359877)) (node (lf 11879669903) (lf 7600923348458071916596) (lf 11879669903) (lf 11879669903)) (node (lf 131955422773448) (lf 7674584201973245181964) (lf 131955422773448) (lf 131955422773448)) (node (lf 1085498367919587536) (lf 8560226090190170095654) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 9463480452) (lf 1135012667535654947) (lf 9463480452) (lf 9463480452)) (node (lf 134702591025317) (lf 8265042170506912530496) (lf 134702591025317) (lf 134702591025317)) (node (lf 614427) (lf 792721504877281294) (lf 614427) (lf 614427)) (node (lf 136905775554793) (lf 134152364916786) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12416458901) (lf 13422362652) (lf 12416458901) (lf 12416458901)) (node (lf 175926223028280) (lf 950367282910494732) (lf 175926223028280) (lf 175926223028280)) (node (lf 1597603) (lf 9003074038853966594068) (lf 1597603) (lf 1597603)) (lf 3408145)) (node (node (lf 15503532199) (lf 138549069316126) (lf 15503532199) (lf 15503532199)) (node (lf 7969930299079227113608) (lf 6272631650169745866760) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906726091) (lf 6272640672762163413028) (lf 15906726091) (lf 15906726091)) (lf 3408225))) (node (node (node (lf 11074183301) (lf 1144021518340046878) (lf 11074183301) (lf 11074183301)) (node (lf 1071961176731336846) (lf 9298239976024551850036) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 134704470204565) (lf 7674611223571009454092) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727597867061) (lf 1062952877561839658) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5435940877) (lf 131954482479180) (lf 5435940877) (lf 5435940877)) (node (lf 1405189058262892584) (lf 9371873836529263165504) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 6510321693) (lf 738678309751390228) (lf 6510321693) (lf 6510321693)) (node (lf 16980599019) (lf 129754720993336) (lf 16980599019) (lf 16980599019))) (node (node (lf 1269899) (lf 1135012667535654940) (lf 1269899) (lf 1269899)) (node (lf 869299194036617376) (lf 14161362986) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15906676933) (lf 792724804620124198) (lf 15906676933) (lf 15906676933)) (lf 3522847)) (node (node (lf 31338833158153) (lf 9150512888952648220702) (lf 31338833158153) (lf 31338833158153)) (node (lf 100344827939109294114947140) (lf 8707664918298619166728) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104396091621) (lf 93469494558756) (lf 139104396091621) (lf 139104396091621)) (lf 3244399))) (node (node (node (lf 4899282953) (lf 1335372) (lf 4899282953) (lf 4899282953)) (node (lf 131954281685160) (lf 139651399532616) (lf 131954281685160) (lf 131954281685160)) (node (lf 1777863) (lf 9002812825677532119052) (lf 1777863) (lf 1777863)) (node (lf 134706483601589) (lf 8707691961886615994416) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12013707411) (lf 1144052856904466556) (lf 12013707411) (lf 12013707411)) (node (lf 12685041819) (lf 8265069196502723313736) (lf 12685041819) (lf 12685041819)) (node (lf 1827023) (lf 8707601874500905631764) (lf 1827023) (lf 1827023)) (node (lf 139104664527037) (lf 127556503011396) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8191210140627843104918) (lf 1080977167783411740) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 954873085387358340) (lf 14161576004) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 66528037642343) (lf 828759099197292592) (lf 66528037642343) (lf 66528037642343)) (lf 3350935)) (node (node (lf 128104984289445) (lf 116559507521576) (lf 128104984289445) (lf 128104984289445)) (node (lf 8781650092566125297862) (lf 846754804666581004) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175194343) (lf 8707691955289546227748) (lf 16175194343) (lf 16175194343)) (lf 3539321)))) (node (node (node (node (lf 1138823) (lf 1597468) (lf 1138823) (lf 1138823)) (node (lf 2885984269) (lf 9372080988917983051816) (lf 2885984269) (lf 2885984269)) (node (lf 6510223437) (lf 936836692819181580) (lf 6510223437) (lf 6510223437)) (node (lf 62129454063665) (lf 8560081975002093977638) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1155085) (lf 900827140743299136) (lf 1155085) (lf 1155085)) (node (lf 101716973740197) (lf 136354475212896) (lf 101716973740197) (lf 101716973740197)) (node (lf 16711885013) (lf 8781587004781436207116) (lf 16711885013) (lf 16711885013)) (node (lf 17114800375) (lf 846777896961245234) (lf 17114800375) (lf 17114800375))) (node (node (lf 2080563219) (lf 1116985074618007580) (lf 2080563219) (lf 2080563219)) (node (lf 12953575583) (lf 9372081009808703979598) (lf 12953575583) (lf 12953575583)) (node (lf 1892581) (lf 846777894947979284) (lf 1892581) (lf 1892581)) (lf 3162371)) (node (node (lf 99517145063557) (lf 8855247890182446678046) (lf 99517145063557) (lf 99517145063557)) (node (lf 99135164195684672269221896) (lf 81372987424776) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 136905372803273) (lf 129754989854828) (lf 136905372803273) (lf 136905372803273)) (lf 3408207))) (node (node (node (lf 2483134469) (lf 878300893987373086) (lf 2483134469) (lf 2483134469)) (node (lf 16040468647) (lf 9298023803242437673012) (lf 16040468647) (lf 16040468647)) (node (lf 696403) (lf 90169349013516) (lf 696403) (lf 696403)) (node (lf 7852679219) (lf 7231916403891613597738) (lf 7852679219) (lf 7852679219))) (node (node (lf 2080497671) (lf 1144019866924613667) (lf 2080497671) (lf 2080497671)) (node (lf 134702322458773) (lf 9371846814931498893376) (lf 134702322458773) (lf 134702322458773)) (node (lf 2056413) (lf 1071944681774759950) (lf 2056413) (lf 2056413)) (node (lf 1121531563521933496) (lf 1062952878501363768) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 828750302433935496) (lf 15033171996) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 106115691421881) (lf 14161117196) (lf 106115691421881) (lf 106115691421881)) (node (lf 7852597349) (lf 765702107344224292) (lf 7852597349) (lf 7852597349)) (lf 3277077)) (node (node (lf 31338833174565) (lf 7600923336363444011038) (lf 31338833174565) (lf 31338833174565)) (node (lf 8560262142083443753096) (lf 90169080578056) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15772246187) (lf 7674593222366639472676) (lf 15772246187) (lf 15772246187)) (lf 3514795))) (node (node (node (lf 1006706695) (lf 864790088797028387) (lf 1006706695) (lf 1006706695)) (node (lf 401449) (lf 113262583201856) (lf 401449) (lf 401449)) (node (lf 9002984002601856041108) (lf 93467883945996) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 68727329300533) (lf 8707800044979138199594) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 3288440841) (lf 139651063988300) (lf 3288440841) (lf 3288440841)) (node (lf 12416622761) (lf 9371900858127027437632) (lf 12416622761) (lf 12416622761)) (node (lf 8389369933) (lf 801728704534691860) (lf 8389369933) (lf 8389369933)) (node (lf 2089211) (lf 1062953978281427006) (lf 2089211) (lf 2089211))) (node (node (lf 1279072873654468620) (lf 954873077803057180) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1614019) (lf 1062972119552196658) (lf 1614019) (lf 1614019)) (node (lf 15369543845) (lf 1062940782262845478) (lf 15369543845) (lf 15369543845)) (lf 3260709)) (node (node (lf 57728186064937) (lf 9371900839435329765406) (lf 57728186064937) (lf 57728186064937)) (node (lf 100344827939107644646129676) (lf 855787292420718600) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 138554573168874) (lf 8560081973902582349860) (lf 138554573168874) (lf 138554573168874)) (lf 3457393))) (node (node (node (lf 110512261111943) (lf 14228676692) (lf 110512261111943) (lf 110512261111943)) (node (lf 11289920812058490978322) (lf 16107044940) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 2023635) (lf 8560117989505461846028) (lf 2023635) (lf 2023635)) (node (lf 136905641205973) (lf 1044938479454978096) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 46732801122323) (lf 864777994168942620) (lf 46732801122323) (lf 46732801122323)) (node (lf 16845791403) (lf 8855446071655795523656) (lf 16845791403) (lf 16845791403)) (node (lf 12986944728738600517712) (lf 6789167512429386874900) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1139548161054703804) (lf 8781713142954398154832) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 12953329823) (lf 1117009263874179100) (lf 12953329823) (lf 12953329823)) (node (lf 1630279) (lf 16376291444) (lf 1630279) (lf 1630279)) (node (lf 62129453998121) (lf 1098975076840013872) (lf 62129453998121) (lf 62129453998121)) (lf 3473729)) (node (node (lf 101716705222793) (lf 138549740404776) (lf 101716705222793) (lf 101716705222793)) (node (lf 8781650092016033906830) (lf 6272559594774731063308) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203773485263) (lf 1044938478649671716) (lf 140203773485263) (lf 140203773485263)) (lf 3391869)))) (node (node (node (node (lf 1204363) (lf 109964249595932) (lf 1204363) (lf 1204363)) (node (lf 7315267621) (lf 116560312827956) (lf 7315267621) (lf 7315267621)) (node (lf 7583965257) (lf 10738565132) (lf 7583965257) (lf 7583965257)) (node (lf 132507192107241) (lf 8560118003799113007142) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 237581) (lf 107215269232704) (lf 237581) (lf 237581)) (node (lf 134702859460787) (lf 138554572243056) (lf 134702859460787) (lf 134702859460787)) (node (lf 1843417) (lf 9003074034455920082956) (lf 1843417) (lf 1843417)) (node (lf 1144050661371822310) (lf 101167015591986) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 1237127) (lf 864790088797028380) (lf 1237127) (lf 1237127)) (node (lf 140200686117023) (lf 9372081028500401651824) (lf 140200686117023) (lf 140200686117023)) (node (lf 1876131) (lf 936852086518841364) (lf 1876131) (lf 1876131)) (lf 3293443)) (node (node (lf 1026919682362613922) (lf 105563719991326) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 128107132035271) (lf 792721504474628104) (lf 128107132035271) (lf 128107132035271)) (node (lf 9150666052579048063176) (lf 13154648132) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3391829))) (node (node (node (lf 4630814725) (lf 878307491057238046) (lf 4630814725) (lf 4630814725)) (node (lf 11476983951) (lf 1116991671688069172) (lf 11476983951) (lf 11476983951)) (node (lf 1728659) (lf 846767998806310924) (lf 1728659) (lf 1728659)) (node (lf 9224480056519836713138) (lf 96768432144426) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13892706443) (lf 109956263641123) (lf 13892706443) (lf 13892706443)) (node (lf 9002839869819446395028) (lf 1116998268757835840) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2056395) (lf 846777894545326094) (lf 2056395) (lf 2056395)) (node (lf 1121530463204868280) (lf 8707746009480191049784) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 972878685320429704) (lf 17046683676) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 106115691389089) (lf 1062972117538930708) (lf 106115691389089) (lf 106115691389089)) (node (lf 7315693637) (lf 103365100175396) (lf 7315693637) (lf 7315693637)) (lf 3440925)) (node (node (lf 26940786663433) (lf 9150449838557864919070) (lf 26940786663433) (lf 26940786663433)) (node (lf 15772278987) (lf 6494019600652427411464) (lf 15772278987) (lf 15772278987)) (node (lf 8389501035) (lf 6494019616045590200356) (lf 8389501035) (lf 8389501035)) (lf 3228003))) (node (node (node (lf 11208302727) (lf 1008905279020367907) (lf 11208302727) (lf 11208302727)) (node (lf 925745) (lf 136352327729216) (lf 925745) (lf 925745)) (node (lf 729111) (lf 7231916387398939181068) (lf 729111) (lf 729111)) (node (lf 112434528969722038816768052) (lf 134151828045866) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1225005487863463944) (lf 1135023667417153620) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 136902151184553) (lf 9372026958916594040896) (lf 136902151184553) (lf 136902151184553)) (node (lf 16980386013) (lf 1098966279941685268) (lf 16980386013) (lf 16980386013)) (node (lf 14020088513050675347548) (lf 1098992670905106512) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 34636696838159) (lf 113254932774940) (lf 34636696838159) (lf 34636696838159)) (node (lf 46734412161093) (lf 127557510332520) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449927719) (lf 828755800662409258) (lf 7449927719) (lf 7449927719)) (lf 3162411)) (node (node (lf 101716168335525) (lf 9372080983420424912926) (lf 101716168335525) (lf 101716168335525)) (node (lf 100949364644900102929465414) (lf 7674728314962298044424) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 69826572574799) (lf 6789203550022498926628) (lf 69826572574799) (lf 69826572574799)) (lf 3277173))) (node (node (node (lf 900812293645844612) (lf 16107462768) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1482805) (lf 116562057658446) (lf 1482805) (lf 1482805)) (node (lf 2023623) (lf 101164465455116) (lf 2023623) (lf 2023623)) (node (lf 139104664461493) (lf 107763951239216) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 46732801122309) (lf 954849988058529820) (lf 46732801122309) (lf 46732801122309)) (node (lf 1126004373065121946) (lf 1080977167783411788) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 1585320401457315920) (lf 6567833605142233874452) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 1139544861982818492) (lf 134156257230956) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 123158188531870) (lf 1135039055815114780) (lf 123158188531870) (lf 123158188531870)) (node (lf 6912860231) (lf 6272523563778688778248) (lf 6912860231) (lf 6912860231)) (node (lf 108807751456828358694338600) (lf 936846589766008882) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3178821)) (node (node (lf 6789194545579406164104) (lf 7600923341861002149928) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 62127843434573) (lf 7231790286609372577804) (lf 62127843434573) (lf 62127843434573)) (node (lf 17114718415) (lf 8560226089090658467876) (lf 17114718415) (lf 17114718415)) (lf 3506557)))) (node (node (node (node (lf 1597587) (lf 116561319460892) (lf 1597587) (lf 1597587)) (node (lf 1351139265060618252) (lf 138550545711156) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 132506252353743) (lf 6567779557548658819084) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507057856721) (lf 936852087726800934) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 9463480452) (lf 1008913531800387648) (lf 9463480452) (lf 9463480452)) (node (lf 103916265447589) (lf 139654889193596) (lf 103916265447589) (lf 103916265447589)) (node (lf 761931) (lf 720657313769357326) (lf 761931) (lf 761931)) (node (lf 13872496543863466164280) (lf 8781695112063214223410) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12416376981) (lf 1080962874132037660) (lf 12416376981) (lf 12416376981)) (node (lf 17114325151) (lf 116011094310920) (lf 17114325151) (lf 17114325151)) (node (lf 1925315) (lf 114359142055956) (lf 1925315) (lf 1925315)) (lf 3211529)) (node (node (lf 10847144904496058220550) (lf 116558836432926) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 128106595131529) (lf 1062937482117349384) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315742763) (lf 1099008062188847212) (lf 7315742763) (lf 7315742763)) (lf 3539285))) (node (node (node (lf 13221568645) (lf 1008913529518686238) (lf 13221568645) (lf 13221568645)) (node (lf 16040386703) (lf 8855446060660679245876) (lf 16040386703) (lf 16040386703)) (node (lf 102762089264516544363790356) (lf 6567806579146423091212) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 66528306159669) (lf 7231952432688632627242) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 13892837519) (lf 1117002671837872200) (lf 13892837519) (lf 13892837519)) (node (lf 35737953542185) (lf 8265069192104676802624) (lf 35737953542185) (lf 35737953542185)) (node (lf 1810525) (lf 107761669537806) (lf 1810525) (lf 1810525)) (node (lf 8523833459) (lf 8707908139066776682552) (lf 8523833459) (lf 8523833459))) (node (node (lf 10671579283) (lf 954868679756480540) (lf 10671579283) (lf 10671579283)) (node (lf 106115288670369) (lf 950373881590972452) (lf 106115288670369) (lf 106115288670369)) (node (lf 16443580645) (lf 1071946882005975076) (lf 16443580645) (lf 16443580645)) (lf 3359007)) (node (node (lf 57727112241161) (lf 1008893184392658974) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928820162629) (lf 6567833598545164107784) (lf 59928820162629) (lf 59928820162629)) (node (lf 7584194637) (lf 7674611236765148987428) (lf 7584194637) (lf 7584194637)) (lf 3309929))) (node (node (node (lf 13356032135) (lf 12886237248) (lf 13356032135) (lf 13356032135)) (node (lf 12953460905) (lf 113263120072776) (lf 12953460905) (lf 12953460905)) (node (lf 974871) (lf 96766418878476) (lf 974871) (lf 974871)) (node (lf 136905641320661) (lf 8781451916583824146480) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1225023082331209736) (lf 1144037461594194016) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 12819341491) (lf 927851479636213832) (lf 12819341491) (lf 12819341491)) (node (lf 778319) (lf 6567779561946705330196) (lf 778319) (lf 778319)) (node (lf 14020088513050675347548) (lf 15839232108) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10551960982613777367054) (lf 136347495530524) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 125908377215173) (lf 1827004) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638257831) (lf 1062942981286101034) (lf 15638257831) (lf 15638257831)) (lf 3162419)) (node (node (lf 97318121824393) (lf 810740297004122152) (lf 97318121824393) (lf 97318121824393)) (node (lf 100949364644899552838074382) (lf 129751499767816) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13503521126143666995278) (lf 97867541135396) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 3408249))) (node (node (node (lf 9597722763) (lf 16644595832) (lf 9597722763) (lf 9597722763)) (node (lf 29140480991253) (lf 138552290541646) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510288981) (lf 1062952875548573708) (lf 6510288981) (lf 6510288981)) (node (lf 9298276040563618513076) (lf 114361021104176) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 83418980840616371454885892) (lf 1134993975837704220) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16980123837) (lf 1080987063388209228) (lf 16980123837) (lf 16980123837)) (node (lf 8302034753247350751392) (lf 8781442893991406600212) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 14093884496544365527102)) (node (node (lf 417827) (lf 6641584558137745408030) (lf 417827) (lf 417827)) (node (lf 13893165191) (lf 846753704886501384) (lf 13893165191) (lf 13893165191)) (node (lf 132506789404873) (lf 103366442352696) (lf 132506789404873) (lf 132506789404873)) (lf 3342661)) (node (node (lf 8560118009301034107016) (lf 9150449844055423057960) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 5436465225) (lf 738678309214519308) (lf 5436465225) (lf 5436465225)) (node (lf 62129856946257) (lf 9003074047650059616292) (lf 62129856946257) (lf 62129856946257)) (lf 3408255))))))
set_option maxRecDepth 524288 in
private def p26141 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xeea820c6910afa1ab21c0c47d0d5a163c1c0503f86be112281ec76d065940ee274868f0e0d40e637790390d613ee63358fb89fdf10c426c8feea073171c2e28fde8f5b1eb43d7877106593da62718f68a06f10c47f750359ec61a84814d0290fdd40ce7cd876a8273138409c501da03a1a827d0c4e11f4140c635c8647202d40be04c814aa05b198c2944f6d890e3bf43268f6c9f53137426286b91f5140ae07a84cd0c9a1792814c7f10fbd409e39d87af0fed409632386da827304e40ad4fff89d23ffa811c4af09620bd2810c42f0c8a11027b3c15b1ece0caa7b2cf650651407e075814ca03b15e43ef501b8c9a1a8280cc68b1f1d405e26e8487098a3dea80ac42f06ae10f2809c039014540462f8900ca01f3e9c3ee500d8d261a54294500b8de21bcc2d190098a8a1732226c4910899401e2728421092613f23b9c7750ee5401640187918fa21e42801c0852003129c0a74fff8d861c1a7fec67909b21bc27fdc25d06593fe604c8c169fef02646094ff58c8e1a827f9c31105fe0d127f8c487098e13ca7d4c6fd1f5213ca781c4eb063a3c0a7f7c10908993fb62b586a289df121420984ee9fd716147f485289fb70bfc7ed4fe98b8a1b1c3764f8b8a86065a7aec14d1eba3e2a7f2c4eb1fc93f9e242841509e13f961878f029f731364226473f8ed21dc43fe87af0e7e1eb47dc815a9ea310c47a847478eea1d1a7f1c4bb0de13f862dd8ef69fbf1a4434685289fbb135c7edc6c90de13f663b487710ffa1ebc39f87ad02b6128c2794f699ed2056a7b2cf650ff53f5e27583191e053f562758fd386323d6a7e8c4e9062e059c25d87069f9f1b3436585289f9b10d436586369f9713a4367831d0e193f26218844c9f8f131426e87690f4a1fb419484f50c1a1b727e2c43108913f0e3d787ac9f83168c30b8f569f7f135c3784f798b0a3de27dec73f0ffa1ade3b483288ab3156429e86b69f7717543094fb988ae13ca7dbc65f0cde3ed62f885f50a513ece33086710a513e062f587048bcb10bc7c045e18bc217942944fb1893a04ca7d7c4e11f5d3e2e2708f8a9f5f13cc3d287fd1f171cfc3fd8f8a9f1b134c7c64fa389ca3e8a7d6c7ad0f5e1dc27d5c4990b1e1ad27d4c7a51f4f1ff43fd4fa5840e14a27c6c3091f193e8e24784d50a013e8637e87fb0ffa1da41934f9f8612138c2628f631f1e1fbc22a87f10f4e13ca7c1c4e51f053e761bd83ac9f371fc43f74f998fe61e642204f978f4e3bf21c9c3930f2f1e5c3c1c7f10f053e5636d8f171df93dfe24e82d91efd1e663f187989f2713347c8c42f08fe11042bd8efc9f1f138435c8f630dfa1fbc3f887fe9f1b138435c8f630fde1fc43a087ff1f17056c22f86fc9f130c6c3834f878d9e1a3c7c2c4e906221c1a7c1c4951edd3e0622087990fc61cdc0a64f7f82de04540994f7d8ab21c127bdc6db09e63c5e78b87ee9ef31a3c274857d0a521b342f087049eef12a436d4f758c721b6a7b9c65d0cd214a23a2c7af0e893dc63f887349edf135c2804f6d8d423dae3d687af0fc93da61938f678e7e3d963fe87689ec71ae436d4f61829a3d7e39f8f5d8ffa1cca7adc1151e0513fe27284fe8ac3123c358405f8306158402f4f598a7a16627abc53d0b9902a637385450ba10296052800701513d5623d81349ea7152c33f44fb88ce11a427d4f5189aa11327a7c4990b2a1aca7a6c34b078a0d727a5c187052218d413a477d8f461df23a4c7510e913d26373830483bb07740d44f4786fa00827a2c34b08760d6a77dc1871df53d0e246847c8d6f185c2cd405f80be06a22d6c0490b591abe35784690d6d051e0a3814500413d0618682f08e1f1c3c0014f3f828a0bd2389c71300051f563ea87eb0f793cf61a5853908760d7279dc181008e0aa40ce4f398e5a1d7e3f4875e8def1c643ec46ef8dde12bc37b436d869e0db23ebc77b0e231f243eb426d81c218bc0bf87770e221d7c1364f378302010c0ca47518fd21d4279ac1810096153c0cd4f338b4a169c25e4f31830218d42a6819d001209d23acc7530fd61d62797c0e104d51d8e3af87e90ec51f6e1a7804b0a9e0da23dbc34f0096153c1b5473181fa1c6638c87308eaf1fa43ab43af8b521732000c17f037a0ebc000826c8e9b0604025854f03311c563ed874c8ba71c543db850c89ff135424584fe8b9f173c28885d2833f05f4029819e9e5b1ff439f4f2b8a8e1bb268ccdef05163462794c051075d3c9e34586a31e4b0cac3f087e30ed913ee27284fb0e0a12dc1f34f2389ca125428046d189ce3c321cec083013d0e561ce839508f9050636986d10a51046608c816d028200821d7c55503410ea61d78467075116b61a784470a960db22d5c5ad0b5612f2790c49b02693c7e24d81368af71e9c2bcc7f10f2d141e2bd85070af13c76266843f02963c6e3cc87e30e6d3c6639a8f178fe21e9a78ac3b3079135ae1dc83ee9a7334e40f18d6a9e272ffc0f18c049e2305d4477445988be116437e4f0f89ca106c786c37b07d93c2e1bd84e508360fa2784c6cf0e110bce11e82f682731bf43a287af100904be09c846b025d0bc617984bb05e1046608c813f02d93c1e29f85969e0b0b041934f038286059a780c47708d201d41d54eff859e04d277ec4dd08fe130427940858986103c1e440818102021425e4efb81ce09d277cc0410141) (q (ReplayFast.packedGroup 6 0x44261e691078f121ce2882c5950b160da287fc5bb21fd440e18f91018d9e1c1a87fc099193143f63c88742a0c718e483150fb8d721bea87cc45f0d4143de23b86b4a1eb13447b88787029643ce25383c8a1e3413c326901ca1df129437d50ed89521382875c20505ed1f8624587e0a1d31ae434586faa1cf050c0b647978f2e10f2872c68b09c10f8e2d583e30775438e1ab90d0a1b718e486d50e18d163ea286fc37107b11c6e38d87bca1bb00fc1b350db86aa10f286cc07f014d435e24a8504a1ab125427e50d38bda0faa36bc6b90dad434626086451dfa433e2bd843ca19b131c279813d0f4a3cb40ac50cb8af21e9c27950c9878e1e6e3c4879aa18f10fc2bc90c58f4e13c285bd0b70e19430e34590c18d72138285fc4b907dd42f682986daa17716ec30850b9863e40ea85bc5d507b542d62a583688d0f0dc41ed46818d0e144c34050b386e242c61d983d8a137129c1ec506b89e215ec2204ff1860e05b238bc7170f013f9e2a083689e9b3d3434e4fd98e1e1cb27cac04b0a9e06727c8cf6b09bd3d3622d838c9e5f3cb43d284de9e530ecc1eb4f1d80920da2788c54106c91fc6389871e8fd70dec1d247e9807600fc22547e380b211f23f0c4d509f9112621884488fa3127484d47cb899a41aa3e4c4c51f291f1626e8fd88e7f137439f426d84fa09b208cc4eb02311f062178f1c8f7313047c847b589ba3f9a3d7c4dd1fe11c0e29b8f4c83bb060c0ee417f82fe3cba37ec1bf1e5113de0b88f1082bb138c0ae44df89ba13da137c17f04dd09ae0bf826a834705ec0d1420382fa080a1acc34b06b10d6e1a5835a86bb0d2c1ae43d989be0f62220c42f088110f6217843c888710bc22144f589ba13d2270c4e10df90566271815882bf138c0af46ff89c21bfa37dc4e10df50f7e270870287bb137c1ef43db89be0f721ebc4df07ad063626f83da82f305e40c6473b8f5e1cea38dc7eb0e351c4e3f587128ef31fac3bc474b8fd61d2a3c4c7d10f111d763e8875c8e531f4439444618fc611823d9c7e30fc11e1e3f887868eb71fc43ad47678ece1f2a3d1c7670f811dfe3b3877e8e431e8c390472f8f921cba286c7e90a190de63f483788e1f1fa438747a18fd21f12286c7b30a191e063dc850c8e371ed428644618f4211821bcc78106f1000e38d8002834305ec0d044ef89ba13ba0adc4e302b513c626e84f0a15f04540b3470189c21c0281fc4d9207d3df62748f7c9e1b107478650498d8641227b7c4e91edd3cf601a8f3c9e630a6c7984f0989d23c226b5c4e71ad506760c0819c833706040cd4365869e0d921b5c34f06d518de21a863681d310dc07441978302065a0ccc181033106560c081948353060c0d4450389ca140a280c4e50a0113f627284fc88a310c4228444b8862112a227c431089d0eee1a983ba86cf0d3c1b34369869e0da21f4c4e707d11416272850487d7139c1f543e789ce0f9a1f6c4e707d90fbe27383ee8e1b13a4386470589d21c12384c4e90e1109d60c3827482d713ac0b5416589d605920b3c4eb02cd05a627581688e0f13a4383470b89d21c2a81dc6c320753f363498fcca15b044c0984feb8d621abc820868d1fd505b6275816ca15710342dd8ef0a15312642c786aca01f403c350503f886219d481f4f7d8d2a3df2853c289051637827ccc6511f31429627284990842141284cc6512131428e3fb878b8f5e1e2a7ccc42f09a63e623c1c79d0fed0e3e1b88f15071e1e0c3c350a1827a053284fc68f1f11427635c84d30db53dee26e8f7a9f331b6c07a8f98a1371a3c16986b10d6a19847bc4f8989d21b3c7c4509989a641aa781c1151e0513ce26e84f2a12f05c40994f5b89ca05c47ad50938d161ae426986472125425634586b909a6120c32290938d421f7c3f7c7f10fde1b6a848c7df0d393e2e0c08f8aa11f19b4358508d81d604ca363c6c70d8a14a23c2c7e30f09419683286aea073171c84647758cda40e239ec7750e7942362e285289e1b17b4786508b89ae401a841c6c321051ff615182ad02651fee3fe84e10ff61bf2844c4e51edd420e27485eb21053ebe3618f8189d21a3c7c045e5899a12042f241399f5e115c22a8138a10f19b4842c2d30d5d3fbe2488feea1070c7c384508189d612c418f8166a0ff036c0e680d89e1b13ac05f8f0c887f10bc21f507d89d6135c24b81710a0141ee2078c90889311241af85cca0f3019c06f4f6789c63d9a83bcf710ed541d62d1900c9dcf0d5c773439186e20e42839c78d0e4940be268902e9f73123c7dc5071899a179281cc2d3207141be34786b0a0db0d5c1c6505f81ea053215ac2b320be0ad2835c0f50bc91c5e00187a30e2d419e36490669fdf19e47f7444d88621364226506986120c9a833c31b2091419630b86eea0c710bc0758440a0c31e9c39ac7f10e6a053a82fc047033141761808d92a0b711e409850599ee21c9a81ec7e10fc640f2823c4d1208d1e763d7879c8e571dd439550578e521f443b7832c8f1b1ff43c650558d920c0433686f09fa713940b88fd2a09313a48245053895212840a64fb988623ee2828c403098e13741d9904d0e4a1ca43fe87d10f1a1eac1ec845309e1413e217848301ea19342668440a09b02641fc80daa09713747f88fad1e0941262f587088f9f1f443e750478132054a822c46b08f61ac2821c4bd1fd2) (ReplayFast.packedGroup 6 0x38e41078c62a0230bfc8088549246648be9178df4a3b337b41078c7aa0230bfc36187090de63f6e11491fe9b7b3ffc361901085930b246de8c430422308a6dec2131b790b2663f8df1041e391a134c6c30e1217c47ff900d0d861c2411786c31ffe0bfc34a870906820b5411c81a9000a003c05391d9032a0a9c2a486ee83231b0c17f82690322408c37941918d861c242d182ff1fb609a491f82c9247206442e6523f8d861c242d18fdb04d20bfc7ff8153247e0d04159861b0cee173291fc2cb1fb548f600d800d014d06460c886770565054e2a48153033148ee01e8bf78a92066201bc033006e00bc5fb506b88fe41aa91cc2ff246f099416a8340a46b1cac3d8416782de059a919c6c304521c22918c09901bd3f6e1348fdaa45f320c1078e48a45b05d484451838a9a065a83ad1ad0b3136f610d8dbc9fe70bfc7ff84690d861c2481d91830de63cac83a4fdb85fe3ffc23486c30e1240ec1789023030a460c7ed834f0452112c7f98127068148ae2d1854902a60672914ce631cda09f413d82791d1a340c8ea8dd49e57136433a8f2b1f89418683084f09bff37146ff820d1ba5489e6168dff0432374a912c2811a55488e6ea8c2f04323802910cc17243f36841098d62a43b09e46a151c9a3921a8a74ac1bf1b5137760a7905901b536e60f281949a0b34146dc8e5d0412376a6dcc20d04223722685c0170215341671d8e29042e36e2040c08123f6027a66fcd051a1637741448cde9a170a1c1428d0a9a0b3a54682828b1bad486e90d8c1f0412314290dc20f0416372290ccc3f1c5208546dc52178a92065a90ac0410215054e005800d201905260a484a302a5484e26c85c70cea1bb2908c7090e161a547e740bb898613c205ac0bb016a0082907c0a5182d400e3d387871ee2131c801520d814a320a905c04708a13fb6023804b08953e4624384131f223fb2904c5bd0b7e28e2903c5f71e11481624584d50a01480e2a2867ea403095c6024337a0920cda8ffc4af09620bda8fec1a70ac50ee61dc802089730fb41f58479097205b28fdc041008a112a8fccfcf23ef1c1c808d0110e1147d673f80cf19213e163678f848007000c2ba50c58f0e43120b4c14302d111ae2358479075547ce11e816ca3e319443dc50cb8982432a814c6a120521b8288ac64d222947be39087be87c30f8421451ed876606328f5d001079943c624190f0a22b03d488a502b890640aa8f4c14504e9460e7ff86c30d261bc48c186f2a21f2a6c3288a1c9fa30c341a24317862e1404234846b1fa10c5e25884af062e443c18b870682d70c4c0b5501d8c8a40728f3c7b30d45479604c84d1029d478e24984210a0947862dd86dca03b407421e51df8a3a17323cdc4c906ae1e6a8eecc5d041e38d28edc5c10db947668ec91dd23b638b28eec209042a310a8edc20f18a947666e68dbd0416308a8ebc209042a31328eac04723a715340ce51d180920db22aec4a109e5156e2ae855b08f946b629f91aca39f15240ce51cd86ae10fa3c1c7831ec5403e35c900f09c1472e35091c99ed613c28e3c41f0a0547162498500a387106427a50a1898e42828d3c4c7234e1eba8e0c6770ddd46fe04c8357191515ee2bd904ea37b3dc47cb51bb8c8a1a828dcc4990b1e0e928dbc4cd234e3bf28dac6450db53f6e36182ff062246147ed51b38d3632528d8c043013d02260448020a35f19b435751ad8a7a1bba8d5c0bf07dd46a635c8f988e371c6c2bb51a78f4e3dc485051a5883e17b431651a385fa464a8d0c4ad09f9467e181866d06824676377919b8c421aba8ccc03f06d9465e1a984bc80071e8c00151958bd63c228c9c263061a0d028c8c4c109e1402e31c8fda866f1b0c19b833b20161c22309c5650c25463e23d816c8b0316047b9518d8a92462e021819ca3131a2c3505187834a07da8c2c6f30a8a3ffc83a8708a307151434147818f021df41ac511f8162447c0c651818b2a1ad28bfc20705ed45f605880d8a2f7070c73651799cee10ec68145f38b221aba2f7c5f30bde14a28bbcfc91f8a1bb408391758a8e0da28b9c35701ea1f028b8c5d70d723e9c88d86ff01560c1c0b5516f827a056a8b6c0b121bd1e6e21e879b07a145ae3998f2d0f1a44a68948158a2cb01d42108593092e45941d485ad1f7545a61ab8c8b22cf152c1b251658b2610841d651638906191483851619e3213ca8afcfc309e5457608b8076a2b71cac3fc51598f661a828abc37b07cd445e88b87a6a17b3dc47cd90bca2ab12941e64f4d8f661e147a6515380d6045c899515188d211ec098514f808a0d9a8a6c49d05b6451c8a5c47b026545261b88f28a28f12742c882db0d6945162c882db0d5d432e8658440a28705b48a0c0b30172008289fc69b1b0544f636483010de944ee1c58bdca273069403051378d8644d63478704990f02646434fbb88ce11e409a40c9815603247dd83eea267127416d8134a263153c1b6512f88f604da896c7910f5544ae08a8136a25311741ec512787ea3ca2892c3550755448e2eb912187b6063422e911f894e056288ec37b0851446e7d3878d0d72175c37d845b07b5436e86d8f20a233168c2e65117813243d21c9c35709920e4c21f5115a03a1102889c5ed07cd44463f481fea21f11ec0b350db893211e423d83ab21b61aca886c35501d6112a885c0ab02d9))) (q (q (ReplayFast.packedGroup 6 0x3f9e1cc8fe6a043120c81052b78a22147433f52b581620f62959c5110a3a19f2958c54d247d3b0e7338ebf0c0a3b0a576c48309122bb205dc3f501754abe2a6819aa55b151433e52ab816e0fb405e8020a5530c4478452a7831637d2952c1cf03a6037236bc6450b821b5a951c4ad083935ae2e0809b0799107620e8d6aa54321dc43d8020a23b0eac88e83a8a53f056405583eea3a3151c8e850cf80ae01da203c40706ae433c27843eb87d60fbc1bd842ca53b170436c4a3d8c8a191c51e529b83020ac2224c48d08911bd62d986390de94a663f48130a52f1f3c3b752958926106c7ce4f2786123d9c22b8f26a527094c196529186123da42548fa0a51f1b748aac4a122a93d9e345830906563d9c3b484a90ff54a362dd86d8a5173cb47d3815d09524392944c78b0fa528a694486470c8a28a2944ca2f0c9a2b32943c351086611f2942c5bf0c2142b6248810321593d667ac853d23214a0e0f5839900993ae675c8ec7078a31da074c27101d1452e2318471026137fe6ff914b042e0824729514b9d12084471a4e2f9c5e08641058e4a9c5f39d41098e2e81d3044c074513988d2452a030c11700c10df61be9138a0b7485c0cb854d0dd9406e233905a903f120c80d481d903a207c0104797901e203401046a58f2e0e3234fc69f08aa1a926b5c5ed22ad02de05b8d6aa50320c441980209087210c4228020a4ff01d4167812e82d30c640b4527d8d160c247c7527b8d861c1c8fb84691e5549e63498274a39b175c1fb8610a33f13248e650e3890a438a1c9c48107251f2632887c895d32b7c57443fd88020ff2835c4c120d538361448e0ca1a30b348cf437988fe43421a6c34d06f13e3609e8f8ca4df13a493748d78606235a1b5c54b06d5059e08a8166a363020c8d84db9807a36e2916c49520dd1c0e0188702a18f11fc26090c69f9f04547e744478916111a18bc497245905ce0b98316a3ab0abc8ea527789ae435281fc48d207d3f361398fcca4eb120c84c51b781ea46da09cc6b9061204e21dccfbd02b90dfe1f683eb06fe0ee2939c4ef08261eac3e786149fcb05d49024fcf82de3f922f0c6950d263f3c2f087089e8710c47a143e387f60dc41eb408b897a022c1f150358d1640d2938c2bb056218d433e5099a13212a47cc526f88660d4424e868f08f949b67578c6b078a3aa200cc3150031235e33686ee90bb49ac46585bf11c5215646b88550c8a217246bc64d0c8e235a935c5c10b7a231a934c48b09aa3f12775c3570b823222774c34f0a461454248844b1f8a042433f4d139dd239e43008eea99d3337c689827919d1499e0f28198a3b312ec3794f1f88d63c7a722d1d91c894996270926388be056a930d25f1c86085c715525f84120844733525d8d921bca92dc6c9097949666298c71041a31028dcc34f06a246e215ac1e70569495e0f39240a4ab123c225525385b23ec2928cccf0502331a927c89706ae227285dc41121751fae20e87ea888f1354225436b888e0daa370c25724991b6636c84a10dc149362de86109edf125c7b7524b847207e2924c005001e028a1b6c54706d9179e2f385e30a51491e4ff89f90c8a2802922c29905e91bf60c3818505f105ee0bd86fca4870a3417d4bf780862fda920c543247f010c0cc4ebd8f5a3bf259ecebd167948e62a181ed0abf00f40cc41e183c2157a919c22505f13af61908ebca32314642e6517d8c42099a2afc55f225b015c0d45115807601da3a4c7491fe541262428aa4a02301440d04fff8aa615d27f9c0530aae068203fc07f01813f6e09e84c702953e4635a86b10afa3eca797c47f23213af627284eb02ed3a563d187548a03125c2804e39893a1ad2706c2851be537363ed8369007e07fa6dec39b0fb5347e05884031e5e057263ec37107f60f62631c63504e92ec601c90d895d32ba457183fb15ed2b7e2068ade87fb0fdc1fe8ae095bf10042098ade95d30fd42038ae8974b347c6fd82851d79283624784d90cd63f12505c3f922f91e6e240879a940b14f42a286ac810f0394043802093c3121426f49dd8802175c4ee86fb08aa116c278912d07ad277640188050f223f0c1eb845309e11a0e62a8dcd043639c21cfc58b0d650cde01f8541073e0da2134c5a90a9217320a9c8270ad6205a00ccfff0d2640ec17f82690dde00640a985150d861bcc26c86830e120b2c7ed834084d3412400c815310f600640a9851f0a2a17ec2e641918f9e1eaa00cc18505fe061c0c0819118c6002c00c809e82a71b0c17f8dbd0e1238e41a08fff20761a4c34a8ff305aa404419b826902a6029463e43378a8e152c377426985fe38e41a08345066e135c36187090bee17ac81d8fff0d261a5416a901108ee11a41348429074909a65d886c305fe1c242f58e3906820d1419b84d7097e40ec7ff8ff305aa054c134868905aa0af4165812b174a277450289e1120528165058a051f2228324f0c483222927764f0856b13b92ec636182ff0e1238e41a0903b1ffe3fcc16a815304d227b45d88dd5036638325d8c1c5037236b25d2cbb1038a06e40e88ba497633a540e581b3176141d683a8e729d2b3a545d450759bea08546415011a35a178483a41538d26404437785a302a540462a682a70d0539be00480a098fb37bc63e82151cdd3fce17f86c309b23ff47f94e399b7a02948084c639bb2) (ReplayFast.packedGroup 6 0x156c2cc512f88d244ba875c14721d600827bec56d1ef94c3e2eb893c8bc31b0c90985e0a5ef18e48c452c59f92114424687da8bc3178438343fb87f62b027bec25125793c1e7d092f7064d1f96023810a8fbb3df49628f070dd90dae024836a828b1f740a287e48ecf1d9c3aa5127889642d47e449e186e227843d2878d224d479e8f38326a2bf457c3b851e79ed2479c3b6530d808e0652074c10101d14c2e1848936a60b121c982530985822452983c49b020e0132979d2f30f61407e80f8fc8a60b1da43b881459f4e3f0c0a252ff8d163db297bc76b1ee2414a979c7731ff54b9e1608a18a5c304f47b452d98cf2291a96ac187030a0bc293fc31b1e11490e121824500b7016c0d441598f261d1c0ac51e18baa45228ddd16323ca441c8aa516389a61704846d1e5204e1b7283bc639089d40a62d992590426086471547df890646ea019c0330fbe0c241298a73126a04f42688099203b0ca483b814e8eb31d641014f39818a053a785c97112a60d5c4b041458aba4392074c14501d11f7e0198a9f16261f7a6bac49f029d1f7e49a8097152e29cc2e780a525c105fe2568f0a814f2a44019c033014e4b644028fc325f224bc96c88070ee61ffc7cd8f710d720c2409e84d3029e0ca410c86dc814f00cc0bf8a9302fe00cc97b8f39027a029c075810922c62a0a053cd75006605fc79c813d014e2a0c97386450906134c80e86a120521f7c7b8814f078a29b2053d2f7006605fc79c887310e2124405392f70cf6423212dc25b064d42367c4831b2272403414882a3040e0bc2053cfc909621b3c7c4831b2272029c92191fea04302645364f3982fe00cc49748038f6618e487c417f890e131496587a71ee205fc49b8731827a47ea0bfc803234e03ac6ba84c5100604f424392cb0f4e3dc40a791a701d64bdc3d887730f521ecc196817f1f121a2489c86a1059e191412c89e682ff00b4075848725ee09dc21c817f09223e2434491390d420b3c31c844f0e9a0854699828d1a6d05fe0bf80e10e61200e97b848725961e9c2bc84c5100603ac08490211259200e4018d75857a44e47c44803890e4b2c3d8877325ee0cb47c49139059e09344814801890e4b2c3b0d2fd0f4d1d1628a8020814f11a44398871040a081c806867b089e29b41b18547014e35d227fc7b10ee64a4a271d2d50f4d00ce97b84e3092e00cc34592d90ffe20044028f710af21ecc3a287611e7213fc217848309961914810843d0d3a1a8407582bd058a04cc086846112060e1493f892689ff125c34592d90ffe3dc440287451e7213fc24b868b25b21ffc7b888050e8a3ce4846880312b1423621084970d16135408492b90fd204c4097810d057a4a42401c41f1006259279cc6b90612134c84682bd1f411d860198497240a140425f92ff0ec20af49794761a5b220143a287ff1f363dc435c8309211a25b48f0895889ff13fc496426b899e29aa07cc773065100ce8568033162624da019c761215a191497b85cf04ee24a449885bb1b1e367c1568297055633546bc8d3d006603841358f3901f142b60528097182d35d62e08ff68ec3481449687611aea2c4c5454d758ec204f4535928f15091d8697b8277021213fc26a8497088e3f242a58369025e0a8c8568f4b1aea2e6c669817f01c2009c398c7310ec14c0e1298328a603132c97fc64524f94bf67b891fb812e053a026c3610fd247ec7f6804c9f7b3ef40ad44fb89f617a420f84ad095e0f9c23b8704a51f16ec26980990822053c39c873d0f121fe4947514987e6452297dc75f02fd4be624392caa5ef0c8496bc3051b25423609e815b029a043484652cb898a13ca8e5c487239543e622b90f8a53b0954926425b84b63da28f3c45f23cd3d4e2258f531f9145ae39e87f92539456605883b322d6053a892c36f2249096e3b6845725ad03c612d832c8127134409e82c10d160c248ac92cb1e0a3e8431f864b021e04443b4876b0eda1b047d38f710f661c040a6814f0d46154c07880930e2d4bc6241864d25e1248e491864d1b49442604c910923c94bd61aa83a8a5e71a2c18486b91f414bc609e87caa1630b0450b43f587ea42c2977c35725d93c961848f24a2db0ecc8b652ed89063d9e264843c8fcf1f9c3b983269e4b1a2c7b384571e494bae16289e8a5d3151c1b24325849a0c92973c6891f114566184868b25220c9c22b91590ed94b9626791daa27b18e42d9913ca5c7107c3f0506d881241b2970c5bf18254b7e249841b09f91a7e2b6869e9e4b3c94350480381620ecc18492d9100620143c8874522da11740af52dd8b5e0eea96dc3f91e291fae2b287eaa5b30c2486152d78f6643e28cac5d50e150f3e85183cea2db0fe41ec4f5188160ecc8b64b1386364652523c48b1ea128f65898a3d148d3d1e1a88f46a5ab3e6c36c52d38d920ebc17b52d18e4a0372967c72501b54b3604d8c98a5971a2c94852c98aca018c94a52ab8aca4a521bdc37b2555471e208809b0b7e0f3227dc5e9083e471c27d84fca58f08246fa52c58a7a165a961c309152549c615d854524e1199633b86651f6919d633a8fc8962728f43268b12a50f146c2918697250d4b060f292b0a263012c89852bf808e066a95ec5bf0c294aee02391cea573122c7a890b5088d0da61cd87e906d1477e2df82570136316a1e8c51323bd0f2e1e5849f07a1)) (q (ReplayFast.packedGroup 6 0x272e13c8ea290b7272c42d4afd84520bea4fec187030a0bea1c6c3c70bfa0e324e9c1f3025d273601c81309327094c127825713f926463288afc931b272c4c8485b931a264a42ac85510b5272e4e689d30ca2272a4e6c6470c9a27324c6c64513191f8e08b87e2948b06cc3a44a29842636da472ca2915b22b2c3288a2c90b7235442d865111c928f651e8b15148a1944588481f8d16207a982c309027a1ae47d08f6988be3da2853d30506513ace75a8df5035e3892747cee30d363b72687ceb31a1d3766747827d050e3762747cde105023a3a759d0a71d654dfe0f38f8aa383171c8e0505f899a417a9b4c405269d46060b887d68ec7127416d9180858f0b1c3b19368a6fb009c297838b08760d6c9b8d3130aed4c6e096812308f947ae0f19370a30b134c04c84130fee1cec3c591ea9e531e347d38f2908b61bea277c68b09dd457e1318e72a1db134c98d46dfa1461b7a3bac49d0ee9438624390e0a103457c1944fbf9f7e135c36491849f6305c408a90810a013de67bc86cb226903c615f80f08e7f0b4c7d8455d8ed2157439f8fa708aa43b29bdcedf1bea084472451279ee2479235bc3090dfe1ada77fc47108c63bfa3f4c7e9224d4de626a87e925714dde29e86ae8f030d2c3c0465b8a72196a3ebc4970a09196e21d8f450fae196a9bac43b1e8a1f5c32b4d4184fe0a0c6a053739a86358c1078c16a6e30a7c0cb536f98164db66c7805f8426356202ec05f0352017423e47498e9205e274cc2111ac537ce6b182111a8530966b88c17042a309255fcbeb0cb2301a553caa707fe2afa007c00f000e01da683cd0719c637cc1418dd89a0f3a6468382811a353a66145827f1d314dae01a931e81fb038407e53698c5e09ba9b3c53302f13d1e24d8f47004201b41d352cf81624d3c967536582ea14028aec78d1e5a04f471346f782664574097465981c210ec31780fd0dee196298fc0fd263e0d729b1d363050a09fc74b53639a2a09e468641c38362070c709536199b209fc6be429d853a3bea29fc53f0d4e19fa9afc5d721dd472624391c8a6bb3dc43d384f4a6b7103c04d9235a00a47ce91a80da9eeb3dd45234f6b863a050c8808f0908f647ca3a2c7510ebe4044285826e89df121c2b584ef1ed61a720cdc1810e8a066a9acc03d268f150c0cd52bf886e10c4085529986260d1a0b5c11502de05aa909c491020e4a62816c4d9242640b4376518f855e4afa6f8c53102f60d643bc87528f3f413c07a879f0e7a0522341c6831be1022e045918ea677019c2058bdc85e7050c36782f31f9549161549244a06f124481b404d891a0132998ce991be609e475947fb8d720c2409e8fbd0652117c3fd5295890e137a877c78d1f4e0632839c6910d1a14a47b993309fb312743584de58d0a495433f4ce5854e4aba612cd311fb234f201bc03719ca2fb401a8c2499cb00b40188ce48373372c6f281b91b55338667082831bd11a0e8398683042a31fa839c21b042e31526f8cdf126761a0a7ecc21917fd3efe3618fbe81f73f6407d4df78f1a3cb46fb50058986103c27a47d38f9a1f4c3c68fc309ea137c24f845307ad34ae839904c8e27136436186ec88bb34ac76482851c050f7e21884350d090f762ca8075252906361ed818d08b643ba0acc403269e1e949a3815882bf057c0ae845d08be129c25483dd200a0f7a048c34b0ea61de4389809106b14d5e012852d078a4d561c58358a6a71a3c8a3535188aa3e3a94fc4c709e53fde0528ff688b30c2422c50db821a11e494f41218246048408d90da88b33e9c7968458a69f1e34796912082b313d426f849f02b143f626284f486fb4cbc3d290fc80df01bc1be531d88fe4c72576c48715d9467e240919e870341041c05043a32e410a064c0cb019102062188080a2ef13648bb4139898a04e2914c27724513d362448f4ca2e712048b9438f87e60e3a14dc29b0c6a1a129a6c4c51e2d43de23390f6a6970c6c81d534986122a2a87ec0b108064d0426f84a3093e114c0ae90fd2569056622b8158a68f128c27a4159816205640c653458bee4cfa88fc0b108064d0427a83070f4a1c34796878d0baa447a07cc0f90f6111660ae815f095211629a1c24d057e0cb29a0c40309ea4cbc3d2533f86361c2a3f7c4a90fde1daa99ec5910d691fee3fd87688dff3cb47d386ff0e0212a493147c58a9a1a122aec3090ed21dc43e28fa71f86157422c533b8432308a99cc6910d694cde3d284f4a66b011c0ce5333834e07f2988c5450d09104e35c86dc87f7104c1fd8aa88827104c98853318b0a1aba997c78d1e5a02c484dc15f02ba117484d532d80ea11aa0a2c48702894c561679314a6570b3c03a859308d515fe2c3857e88d7126c23581348aff15fc29451978866465a994c12503f91a7e162869ea64f106426f532588062a8a991cdc71c02084c6175321898a3d8a94dc18725353c5e78b86dca63f1cbc3bd531d898210f298dc5bd0db94c6620c840314f54c5e0d280609feb0b047fa531580ea3c82939c0630269448e0589122876b0ed438b511fa4e6447a989c7790f79447e201911ea24302c489052bd84ae4af2942c257250949ce22e83da8c2b095c30a5129863647da713c3b31bef02c489443fb88260fea5edcbdb1bee06c471351618ad649ca7edc4c722c23f6a988c401154515ee2bd8efc8ab7) (ReplayFast.packedGroup 6 0x355a89fcd9f227e366a6cecda51b3a1a6c6c352db814a482e60b8d710416358a8edc51d0ba1455e21d9117812e256604d8958888b3cec15590a30d0a37942228feca197426c0528d74a1470aac8e9509ba13608641098d52a137357c1058d6c9aeb3014609820d1805201e058813d012e094c06d87250e4e37dc7b88d748233450408c47918212291a3a1c3090dfd06363a388070e861e4405885d7031940be249841b2342455a807c78f0e82426a7c7c04b24153d860bb811521cd36de1848db69ad70ecc6b54f4f9f5a4012787c72b01b5138624186450d16403a22fc13d1f7a0ca422f87690ed63e9c7b8905309c1377626991da9533131c04b8ddc952f13647dc866b141a1bb40249174952b19148654a8da1461b72542d1e509524b9253dc4d720a929be04c915d0e4a282a531c13d23c9286e075814893d71a3c7a749a3a0b20522498c3ff21bd1f1e268809925b51636347910283f7136425e4133926207ec54c902f0b1a2a5c3e38a8d0272268c0998321022a27ac87380bf263210a41828ed893d724c40fd8a99205e163454b87c7151a04e418c89a2827304f409c47c793d62a14902858d152e04cc50d902f03f62a6449881710f8e268a4f5c1fb1532163454b86b9205e24c4269813314363e6432884551f1a3e3c4d183071eb52736813909c8f8f134c184813d0ff64c147c6938d018a0a247b0815c8b1b1f1c4e68a8d0b1a298a4e6c9cd200a29ba4e6c9cd150a24c43e387a70f623dc43b989eb1f7203ac8508a639faa268a4f5d02f0266286c54a82c125251f1e81789310266286c3e38171151a27ac54a82c109fe1eba4f5c7c702e22a344e68a85126228347dc835501d629bc802840f222d27364988133143621e677e80f510ef1e9c7b88875812e05223e3d02f0642268c2c681768d0f125c26b84fd0cd628347dc8107162a3f9c357458da05e07ec54c8309272a125c498813d205e07ec54c83090266286c43c88751e5a1bfc0ad815d0baa115c05580b10d9229ec7878a6f14c6024c04c9173152a2a14335917688573cb48b74133a05e094c09943ed8d72458a099d02f03f62a64498813313460c2409e87fb152e3fbc5378099150a24c4266901c847f025c06d413382663f4c546413383f62a641f683f1205e24c426384f50f4a04cc0558459134613b405f80b9016610ac0fd8a9907da0fc48178931098e13d43d28133015611644d1811501d24a84082823e89771f1c2ef44b9893a0b4c09a41338266268c195c1150632439a099c1fb153240bc49884c707da0fc427a87a51e5a13b41908155061204f40ad8177021a115c195858d01d604cc24d842c865740bc49884c707da0fc427a87b10ee60af416789eb06550fb6817832103f62a64498887710f64e4c54684c70972268c0bb8309027a4d0409c8a7b152e03a47f78a851dfa1e9479684590dfe056c05585d526aa043434383ed06fe303c2338105139912e69c98a8d0d0e40bc9c98a8d1262131c27a87b10ee612e41839302897340bc9c98a8d1262131c27a87b10e5612e4169849d022a21dc43d80e921ce02ac8a08105026a018c03889eb01b912e608a8931205e4e4c54681fb1532131c54a87af0f4a3e9c0a184b909760c1c0b680ab017e4d5498c8ddd84a64e1a25cd393151a40bc54a814301d2045443b887b097229ec98c831902da02ac8a081051bba298c11fd315047e27ae12c89ea9bbb045449884c7205e050c18c816d01561ebc3d2878d18fa129c6ee44b98baa02fc18c84b8a7274e4c53753958ed24c0a9c9c7d702e2268c49881fb153240bc9c8c4d1013204f4184938f84a640729c6c13d0612053c3998f2d1f4e45bc22f90c09c4f0fe4713534f825e44e41d18e388f3717043cd43938d5e3f642b28392a05f463c5468a6f03f62a6452a8317152e1ae481791631261463e52a934f1ee240bc8c75079849e41e29c5c07102694e263399036a69f24c426387a70d0e13d2817c931027a3f3c4d14fbf812e0362343c40f14dd163649884c709e61e9c7b8813d205e29ba0fdcfbf03f63f3c52a41fb9f7e0454498934f151a050c18e910302da3c2434780ab0baa2a543d787a50f1a07ec5318415017e1a1c53d423f9262131c04b938683f724c49a78a8d1f7e440c3478a9504a607ec3d689ea83f73efc8818115063a050c0b68f09047e21dc43d80750d9e44a411a858d03f6153c78047ad8f5e0b143d65387a3e613d29c2c32d01ba0af49395355812e24c29a7cfb11f7f24c44d19355151a125c43b887b0d9e4d3c54b8f8922520c6c3478f2b1f7e2a54542830125e2286a9a7d34f134537764988253012e37728acc13d01320fe48ac534f8d9e4d3c53d831b27054d3e9a783f914dd4d3e49884d30d9e04f418d87090baa4d3c39991faa70717dc384538188fe1f2a8c7d18f12614d569aa8f88a24f449c3d3535593461a3c54a8931027a1ebc3d38f71231f47945374fdd8c724c826d7c5410d5934ae24c83ac8ab7150c2ad4bdb8a9a463a380c53126a915ce0a186cf063a0bda0c4c1891b5e06fc5ed41898312072c5ed41a183423a542b943d9876634ac1ec44bb8d161c0223cc31f017e1c3425b84bb07de11e40b642c784fa0b1a7b2c4cb0c8a40626dbc6b91eca439258ad205024e291a1c9d139225e03ac0318392834b07fc0fe818f034a43aa588c3011fb9)))) (q (q (ReplayFast.packedGroup 6 0xd429b86850cb64dd43be85bd0a161efc2b840278d3614dc01581d3004e0d642e085bf0caa1f5428340278ef61df438887bf0caa16f428340019ab2009c6ab80011ab614dc74c8d2f0b660a7c32b853503d2078c0f58b952136354c6ae87231aea1c845cf45359ac20a7c0ca8f37032e00140048047007a300c28785130a86332c5ca83c51aba33544ef81bf03523512013c0011ab614dc29a83831d3234bc15e87451ab2009c0ca8197007a150c78f47459ab206ac0008d5b0a6e14d41c18e991a5e16cc01387190cae4dfc6dc81d51ac235745ca8d450d361554882857726fa300c390c7bd1996010c5d147198b66432a342c0351e89009e3ec82a9006a332a000c53507063a64697854f00961d340ce81ab04ee1a146ab8027172a48e418181d91aba354c6a2852d0c1615542ba8d590f76428c14987510ebe35846aa862f0001009e3428d571d3234bc02580271ac2428c6ac46859d3234bc025854f033a0a7c6ac40279d3234bc025854f0e9a06ac29a83830b661a146a281d503b6426c6a98d5d1aea182c34d8d590a0e3cec3df8ccb0e42009c38c46859d3234bc025854f033a09dc3a681ab0a6a0e0c02886851996009c034871d0e8a35541498d588e8b03843a246859d3234bc2a786848a6b3a6469785350efd1a1679d8d58858f038416345358a6a3a646978a3303ce35740ea8d450aaa1a1429681e3035616cc6ac8b95071600ac1aa8d570fb2195c6b0812f0d36011c95b857718061ef45d1c77917451f6615482ab199635843ec8f44946714d474c8d2f0b661d346ad8a331aba150c9bf924103324dbc601804705560f146658d610fb23cf2519ce991a5e28cc023819505523562519c685172a3a64697874d1ab60e2c01585b3199632949b78c03078a4d5c66980090fb2460c0cb8d610a2628cc66ac28304ea35523ecc2ab0fb1334e0ca90a30fb31f646b04ca58e9a356c29b8043256206546b08f451ab21f66149829f1aaa09b46ab45358d0a3a6469785b3213635d40218d590a6a0654154829f025d14d674c8d2f0b66426c6ba80431aa635648518d610a6a1a145ca81ab0fb23cec15485430a9e35746ad838b0c162e8c3be87bf173e4c142834ba380560e2c1ad84390216005c77c47d99d3234bc3428b9519961c8c3bfc7db1ab51c8e01381ab1d3234bc2d9909b1aea010c6a98d592146358429a87d90efa1dfc3df8723173e355c13687191aaa0e2c1498d5d0a86462a5cfc1ab03ae07ac6a28d5d0aaa0e2c30585748fb3009c74c8d2f0b66426c6ba80431ab2428c6b085351e8a3cf41c585c11aba150c0ce8277052619646aa46858b66432c74c8d2f007a16cc6dc830303ca15342a78d611ab6003c9b78c0305260aa414f8684801f003c04f471980d2013c86c8ca48caf460c8ea854d23a6462c0d58023009600f438c909b0cae4dfc0ea87d91abe33546ca93191a9e05f403d834b00a201a438e870f01c23cc46bc47d98426356c6ae8d4507164d5c028877f0e4601a238cc1ab1aea304c6068b7326fe075429b8c1118020e2c2aa870380a201a438f87230a3b1de43d183590b7e15d20f8c43b1b2d06863108f5681ff15540d0405f83e2017c96d851d26da195c01e923903ca36e418190a30e9a09dc1548293053e14ac07f82131ac2356c342cccb1aaa355c21d826d0e0503fe6ca8d9f19aa35e46c1913f006203fa32bcb9f04262e5228ec05f25b615241818ba281ff10ec31780e104da195c1ae87d9013a1c6407f4303807a499a02fc05f03e3358c1078d4283bb0ce40f8917c80bf4b6c6bf913100be1a640ee936d1b121524181804723aa06646c881ab03aa079c29c8d4d243e3632181cd7f226207746c4936d00c64b6c66993971eb204ba0eec1dd00be35fc89892db256e366c2a491eb0a3a1abc310937f03ce45f418185ce8a3b152437382ab0ba214743424d9b84261a6489880251b2a455c155937f2306366c98c81ab03aa14c46a7855500a215dc8f78068a2af084c66a91311b2a455c6cf41dd9afe44c496d8d5903ba4ade8ea8f3b055214ac2a4937083bb0774031812e83bb35646bf91311ab6009496d81e323d60a7c0ca850f0a8615240028d5d1abe0e2c1e28df103ba351290fc55507164e6a02fd2db243e15246bf913100c64adc02f8d891e764e527acc2a703c6485a02fd2db243e3d642a48d7f2732011c02f8f3b033236446c681ab03aa14e41c58d4d0aaa4e6e8088e959d2a15da9ccd39719b13d6631081e71eb14e5e2a4806322ae36449cad1eb025d4e4e3a8817aa6e34dfc012804700be06540d581d5220a084c6cd8d952632353c2aa85770f7a1de404d8358a20b357c6ae8d5b1a8a4d5c1c5855526e135fe6bf9105243e4ade2a68d9305563662882c54d25b619cc247866b033a065c0048fed095e12c4882936d04c2173a882c3050662318c17d4d998dce4adc2e84d7fa5b636646bf936d220a4d5604b809b12bd44162479355089e1d34025910503c61aba9aac549008e4aec0cc82a503ce1aba6bfcd7f25b54c666cd838b1b2935fe0688d7f09b24b1479d854f09223f126ccd2db00be4b1426c80d11aff487c2e786231b31017e023805f26324db42a492bb03320a940f38d7f1b1a1a6c6c85319808e3cec15485430a9206540f1913e80bf011c109805f1ac23cec1548543032a35740f193058d36) (q (ReplayFast.packedGroup 6 0x59a652c00d003e006c00a9280994704549374c9f884246e2629c34f001a007c00d8015103a28344154c11801a007c00d80150f2d301e3648c06981b19cc3a24c0789d6050c8cb4a95890e2a52602c4d51dd11d1624887449807337c674827b04fe37a2600c1ed26b12fae7b88a6297c73084620821118e12e8e8f984f0974312c48ec4b9f829e036409d910a973b13647e24b9985fe173a5cbc4d709f92e5602382a903291a16297838b0d092e4e24a86ac8537153414d423b84760d025c8cce50d592e1e6298c21041231025c2d2cb08aa43025b9c1c11c252afe2eb8f2894df02fc2134611a52e1842519c31b24f527b624b90888fbb1b0c3ee4735818a1cd24efc1af1cc91f6634582c11e0d1f561aa87c68eff449c802477b8132401478c81488e8b04242274723892a4cf20afc40502bd0fde1fc8a6e82bf0c240af418d87ee16ec35c84130bae3ca43f6415f8bae0634058815e8e4316ec20891848e3745c43f64719814a30322a5c495200e10842c78fab09aa1abc23b854a8e230b1c86e812e8e1f02645f147039fda474a380c183030207e22a5c3a51a56152c8cc46a589020d5c1f983710d491a463f08a4724d201247f3415b827a42847af815a8cf3451c2c8826120e617142f186288cb30c341a346578fc601da14ec6350539195625785b08afb1a442be86b48c5f0aac8c1459f88f63c0403a85ad1e4114761319298848b3e9412242b5856a0aca285c66d2339141e0158700871f19e438941c59c2e071470543678d1e3de471c435d86ae0e3a163c04906cd09b617f826c85271244275811502d6484c943914084db098c7e841a3a42e460c377402789a24562007c53d0c2e172a001c531070e180c1ac93130ae1000674c8d430006365c013800f000208346b8804b0a9e0674149874d0356428c79d821303ce02946048c11182a2fac603869b058d009e2d980a526dd003e00180010426083474c800f1a6e36246b481e30e99003e6a1800f181a3c4c3a6400f853e462c79b854f1a71000e74c8d43000600041098027001d013e21d85370345009e013802b1b2614dc0008213041a16cc2a18f3b04da35d45f5937f04ee0aac1498c15180e10ec55f80e1009d09b62a18f3b005614dc02192412316428c0f38277052633346b78d650876068e0708659009f170498f402780060004109820d1be6009c5cb8b7324ae2e72013d239001f029460840039b260004109820d1d32000c1c1838b009e009c007829f03463cdc0ca803d16e5068e0f181e9172d003e6988bff172207bc01c800e809f1dfc02780a51809013e154804e804f000c1c583830002084c1068e99004e331c5c38cd117d633340f2803d258201dc37b8cd700ae127434d8cc9037a27b2013ce99004e350a0cfd1391c71009e001838b0002084c2d980272196013e6dc80a516e5009e001838b0706364c0008213041a0aac0138d6f1742013c60a402780060e2c1c18001042608340138b991ace3024027c1e5007a003a013c43b1b260a4c13b80350a6e000410980a5180e09b41ae85c1157d000e6c980010426083474c819f000634c460280431e6e428c13b82a9053e35bc666850b1acd000e0cf8d930002167c0be8df30cae010c79b92b1033209dc1548293053e143c0018bb10caa01f489687030aaa014c0138cd71b0a00d40de851d0345009e29b834b004e00d434285070eee1a6c38780e11ae5009e6678cd10c5e1a6c2aa81bd0e35000e6f98d93033e195c79b829f05260aa413b92b100062e640138ba0800737cc6c9819f0cae3cdc14f82a904ee4ac400181d90e05000e0cf8df30cae4ac46c98f3704ee0aa4149829f0006335c0138cd08007067c6f986572562364c79b827705520a7c1168655009e000403e822f00560a4c29b834b02fa1c446bd8d851b4603840e985fd0aa6000a388cdf31b26067c32b8f37053e0a4c15482770a6e009c3428d7325f61dda32bc0011b26067c6f98537042616cc3888657032a36e40cb8c15000a011c5b9850f17d61a143bb875102f606a4600471184ee0aa4155829f17d630542858c08804f1a6c2838b87199e18bc01347039a9633242858d508cab32c464f8ca90a171a6c28341d9837e14d20cfcd930002084c74c850b004600ac3bf81d90e4615540d585370426078c0f290a317321c0c5d0819f0d363a520ecc1ab0a6e084c1068d31172e428c0ec871103d235bc6a38d670d36155474a819e8a17364c0008213041a3a6432a850b0aaa1c646988c051a8e010c0eb81d92146359c5cb8d6f004e09dc144827d231633343908d648e3319542aa850b1b2600041098e990e461c640f181d51a96300402190a31aa2009c13b828904fa462c6648d490e43144c77d47199d3219542aa85530e8919560d58d930a6e0004109820d1d321c6439086551a6230143888d4700861c0c0eb90a31ace35bc34d937d0aee33343de82a91745195638c87210002084c3bd81d518021954651477b9d321c643908ca1045a34b238cc1ab0a3a00041098e99033e1c643bd81d50eff02945ff477b814a30023a2cd2d045e34fa391c723172607545c8472383be0794696451d8a6e1d4c28e87548e4306ac29a80010426083474c87030e2207945ff8bb119411c466988c05194e00f486c470397222dcc5c286558086436229ac555071600ac29b87028a0f) (ReplayFast.packedGroup 6 0x346a629caad06ae2b3226fd34d09bd2e1e5c38c531b96082c6dd4c53842a083c715436586ca459c6d74c078bde44da5fdc64525dd08fe12b823e86b70e2c1ad43e18c3a0f822aec3090ab9196e01a865a97e71b3c89442f3863a0bca5c9c02b1be121ae267886a9417134c20946a589921a924efc06b262d18c62459378880f130c20345a38d1e2e4a007c5a3001d14fe318853e80671b54019408d811a4b721c0c15907011b5e26786d683eb07d49414991892245da473c4112509238e20892bc91c3103c91a46dd89a21b7425384a521191b762688099079a44243c484a90fea1b7246ccfc32385233e02382a50329232e13f82831c05073e8bc8e8c838b086c62f41b9838a232c0dc81b5037a373a0e2c1cf038a07040e48e0e839f36ac6d481cf1b61232e0d681b313bd231646281af038e2ed2462cdb503762eba461c5a9015123069128cea9177191c4c8487b97ea2fec13e8bf290d70fe46b5484799223bc410d8dfa850b09fc1424845936219144db44798bee045418f80bf08f205b423b90be9083100466f474785b212740b7912a8297133404a80f302950566435874702b2304444284d322b221a241bc2531b6d056641b874702aa0564435801b002a03044208845004e2312422c097027a121c263840320c1210640d800d0036028c058809b17d120de3a38155106e21ac00d80150182210418b8812908348f404b80b117d120de3a3886b106e304441e83f1100d20f624b8b96906f1d1c435883710e62234184883d09464d0241ec15910d61d1c41b8873111a0c242438d1e906f419c3a3886b106e21ec407883b880a201a41bc8610e8e056443583211076121c41e840309be1e94796878d106d20f600c888c9077147c28d80190bf220f441d831711c120f618b88d8907721ac2eb82ff1dc120de2019123231d1d1e65284eb02b21a6408a8837199a1d1c4394837994a1d1c18e8f5b10e51d1e6528fcf0e8d20b621d8bfc8e8f329467288608e1f13646034499918222ea1d2c403153105660ac8ca50e8e126438783a511691c3e24c887f1f0e223224cc82d0e1e05d424c470f89321c3c43f882d21ae109c16c8ce88e1f126428f887f193e1be428d85f9105a0564435800d0036005406080a102ea20dc2eb88270e1e231a41bc0b1195d20b624c882d09aa20da416c82d107520de4358747016200540ac801b0182126443f834f106e327c447924f197d20ee3a38860906f1be4435851f0a36228c2fc85d7198920b69b28498886713941a9843309ae496a3a3c87f093221ac006801f003600543a392a1074a057c44647478e8e2c4c446474790d2327c432830901623d443c98747101e057609e815c82b305644398171001a006c0508c111ff221a224cc15910e50636267818c874b427c43f430fa1de4cda05dc48522921e3405d415990fe21ac18781591a5a211446584c322b220aa1bec7890fea4b920acc159002a006c06084ed10d60d3c1a8837d084a12642c783ab00c60e9405886d5107a20ec20188091e5e1ec439592310496094c1278837105a0bfc18682d706810e9636a8403074a20ec41e84c308fe2024278809907ef1ec439580d8874b0d3c50686d508060fdc79783a50f62206c41cc72b1f7d0fde62983f711850e962018f2f0f621cac04d8a0a86fb100c8dc837d016232b42768177071b0bfc16c919286fb1b541a7800d003620ec41e883906ae0284643880882b321ac20184ed069e0d4421488e702b21b541be80b11076210441b883d269609741c68f2f108e20e43d585d709320e943e7861286fb13b4214801500360304471886a82b3239c2768429002a006c060886b0806147c28a85c9119e1a3c3678c8f1982056442088c70986447a0acc40319620df40ac8307232932c641d85bb1089323e20180b1107621044228837267e09742ea87d32175233e28a851f0b9213b42148015003603044358403119e34e48558cc301622102473c4ed0852005400d80c110d6100c7c388e301622104658884691c7100c661430f90fe21ac698858d191e34ac47186c902860c3c17f82f50a46007c28a92d311ae09d2471c40311ce232c47185d70fa64a12695cd31110a0c3c0a18d2a991f21fc2c68d3110d6100c276834f001a0d4400d8ce5112e22b42618a0d113a0284409847f013213c43d387b10f0e1cac3e3924f111e1264647858f0756018c06c80ab1a7f0c640b4cf6102d1323e45a886b0a3e146c21485f91146175c6474ce590d6100c006801b014213b400f801510d21e5c18c8099182e339454c4d3991ce32c447148cf918e32c44674d3190d634b626284031a5a13d2697c1a9048534b63d387871ad621a2695c523003e1b2417f90d104ea0bd2674c2630cb133960558f6086ef0ddc3c04ce181d649ca2b7c30722dd0e462b7839099bf1f4c94e49e1849e4e1a40bc0eb0ef5054e40b81531dcd230632288c0898309643d6438d88023cbc3d487850f4e1e1c260848506e20ecc1ab838d13c133567008c99041e3952669ce491ce6083476f4ccd892e4a1a665c44723aa49a2664c6db1f364242203c47f080d32c6435851f0a3617ec2eb85f908523bca601cc0319be09f41408ce081771e9405d4ca99bb24cc2421c1a9049114760b7851c850b0a146b9483d869e003400f801b002a20f450688428e1f02c43874ca78626))) (q (q (ReplayFast.packedGroup 6 0x3d163b58f711e89238678a8a6b1eae097404c8a8311c202ac195899e9eaf29ac09e8a831ea7449c3d74f4d863a05a27a2d1e514d53d064739289238d3cf62698e469e2b2944189c31312592fae78a87a686273f3c4cf831314d640145f587a686272a0c0ba8f3c82cf0c4c0b34315862a4e0a1f6c13d07d93cfe20d85049e7b29ac04c920e9e53170464c4f1f8132238278ec3eb08513c6604e8d1e8dbb16ec20886dc9e2b2a24789cf9b1ee22a1225bc4ad096e1bc2779c14920b2037a778c4d321da409c8fd4ee9898e470a74cc097271d06e67d6929481f3097407c91c2836b06d40dc418f859e063c74c4ee78f621cac11f4ec984ae4e1a74cc07103ed3a5e25391fa9d2b0b041964e718a8615343594e6f951604e45444e6b87de056272ccf710e61393e3d3929e9c8f47ec25490ec9b2b1ec43958d9481171b3c0a184eb063a440c0458f0890d70b6c33c437d86fa21aa71ad16d1c36114c8624e1ba2da449478a450389ae140a6f3cfed2221376e1758dc985d2358e04684bc9ab7125c0b88115026133e60c281871e81339e6418edf04263922658cf730ddd2f2e1098bca98b33dcc7f54c5799f239ac1418e5897c7356c7218be3041e379a60fc15909ce465a4e5cd8124290be625882f8842f315c60f82171395315e13c827d244d30ce6198e971bbe0a1c7534c1f983e372410c8dda9867358c6f582811d912f3690d921896e72e1c5b98d5896f3171c5068fdf009242a48ba4b7384f209f4616453596f230cc62b8c5919ce14d2121cc97050631920f0ce73039b32c472441c19ada090a0dac1b5038207840e68e6d035a386a0e6c1af16e506d66f58dd5039a06d45d781e11b69070671a8bcd03822f0a71ac1c722f538ce72492c71ce538b61a8835307ce0562138c2711e7d38ae16691ae9c2f492c3144e0f85fe4972647c4c9191d38363148d6d8bda05642f34ce796f230cc0df8c589963082c6414c439962310c673820b18fd339e7238c438432083462146e599ce33720fdc43103f518de37386e50c6d0076005801d021518de31b903899d733ac6b64e0b893a15f47b990731fb1004600880050215375e69e8083184936be72c8dd7042e3a4a6b6cdaf1b95357e2488dba879710241ab83ca9a7b00046af8d3d1ad9357e0008d5e9a7b082469e4a29985628a26f9d1bd029d371601e923923a61aba6ddc4d91f2a1c0c5ce445189b21142657c2191c51313671a8c4d0432394a5f8cbf10416084c67e4bf197e208345fc4cad995e32b26b3c209041a380261ec209042a313a60ecdf31ba928a66b38c1d043628a260ecc1d042230f2675d26119d530b6616820b1b8933ae6dd820d1bcd339e6d5820d19cd33069b18cc119d537e62b28f4c9be738dc1078c5e9be307147454d0b89220202003c0071a1537a60418ef89bb330bc6ea820b1b8d345610c8de688bb117468a8287051233aa68acd15051637aa6e8c5431e75373e2a6918a9b8700f40ca4db7a3ea2f726d8c21119f936be92f8e2a9b5733c4676821719b5368e04b879e9b3f092c9118217042a326234acda1067a3a2a2fac5f50d2a4cfa6c0c0171cdd35de69d8d8104f235da6cdc6511b49059e0b38d978962343a5b0c68f2201282e364830121d51d0626987fb16c24e343a08f9b0432282a5b0c13d16c12a3620885bb1519365604b90789b13131c8fd9303153204ec6c44d8d8f521ecc3d38579090a4c741c5869c9b1302ac7f84d7985b635e489943f787ee3cba6c1c40f1e5e03d43d38f71208d35fe09a8d79825e35d608a81769adf1e9c8024d6b8d9e0bea6b3cc2b1ba238cc1078c5a8f17026439d878b21e647926b2c3290ed21dc45c2cfa71f862e126b1c27904fa380a6b0d09b1ae9357648182c51265356e5f18213043636ea045c46f011535666ac8d5b1cc209e46e94d5b850e09f46e44d599cd6372c1408e588ceb136433a4d55859e4e2a22dc68908b642da6a9c64d0f71354623785ab1fbd353e26990bc9a9b49a478e8a469a97107c86b473f82e2045439f4d4981ea417c6a3cf1b233d14de24e82d3211d0d6629b803106b1351628791909a73197431b4d318002304c6af820f1a7911f6247847c8b37150c0f3859a8b33150c0f385989a5b393c646820f1bf117e60ac91f90bf134ae2a48f3a9a3f131c9ae8148951b129c2548a8d07991c2e5d88bd48d9b19ec7e444df8b7a137a365c6cb0d9a4034385442b8e66115c2154cc19bd609ec6ef4bb399822eca46cc8d90fed346e2fb902e82370d3c937811b24a9343e0b8850099cb05dc6c94ce38d023b8a660ccc11c41337e2488f52999b2c54916470b9f6a1c2a662c047268d330e0138a7e9983072c6d64b6984aa04ca5b0c30924c6430258ec31922850e7e58e8b6116d10b46168839e96c70f145aa429fa4760a7a58ec3c116c50a7e58e829f163d327e21884370fc90db601f836c972714cc0d985550ae91d2614587488ecf0e2c5c9404180824afa2efc6e7193d155e2ab8ff30ece177a65fc20d18863cec5f74cb19ce231541098e2c995f40a492c820b1c8532b68148e66985730ac10a82190416370a615cc1b185608246254c1b841a085c60d49cb850e272a5b0c3c516c132961628980993f15141ef4b6387862d8a571c41508322b8a647c48120292b86208841915c12f5e2058bd6990f343c7068ce3050e) (ReplayFast.packedGroup 6 0x194404c814914861cdc4de8799214a10842c7844302564bd209cca930272275c78a89948e0326a409e87010272152c53a8a671a92288209cca9f15263c5409c4701935221dc2a584530c5b04f44f88a7514ce0ffe1ff91e489ff3f7c7c84453893a1c8c23d8d550be619c4346846f0b2215f459e82610e0246946b681590c5a18a47d985a925b613e4799814722a601ac1579186812b025422982bd141e13fc77e4a0f85a641f41958f7904a602ac04b8a1901ea052439c872914f222068268a6c88a7037422980948ca70264521459f8b22167a229c4530ca51dd64f482bf1431194e0a186c906323de432989fd02b2025c70585110b8a081c0cb80a5189e30bc1088c988ca716448a385f304c21c0423b868d0cd219e4321cd6d06a646ac0ac44558436302a229d08705a619b436481430602419437786fd0c3e38b43ba40959fa602521ffc25920b2351a04ac0dd0cee0ffc507845308aa3bf43d385791ee21e943c6847f099a0cac7bc80ab143e29fc44080f520be100c7c9877b029210fc25390ef0ca6190c04a8c7d0bb2176c3c044559dfa1e9c78a87b10ee63dc408a8f791fe22852229ca9106563de40558a1914f2426422a84530f1e45b45364a0f952640a451a8a0f04b20cac7bc80ab161e41445834a358b220b6c52480f508fe1274266832b1ef202ac587840309e241ac86387a50f4e18e41aa878d1ee21acc82f8f01094e31f451a43ff9ef2045426683ff1dfa1e9c3d88f710ee63624534c40f080629a21ffc32b01560564074811504a621c453c9141012e041425c806300e6035c53087250e4e0ffc3c68f712002437a51acaf3146a3c545784ef182b2410435685850c3e1bb425986c700260e026a3c40b00ce48c2585c651013227340a44a439a8e05224d1c0a51915267618282f481bb03740994721a0fa17962f292768df716543b182db0b3d17961f889a9144204f44038a810836268a06ec0dd0cee1c8453d8a4324ee41f41f8825d099a2c444c380f510ea1ccc39c8f711f4e1ca43c4876b047e0cb407880ab057a260458584a7094a0ec42f284770d121bec2ea85d707de26722f2cfd90ec618e42f289989617471c4cd4a4394f649dc83e8a2101ea0fc443a87390e5208fc05589a9027a201c540817f134729d46a48a668e433bc433b89a314861c8420c84cd01f20c247f689868e4309743904a43865602ac05f9015143229e407a8097080a175c0a490ef0e65268e79e832b015602fc80a825d14862c2c04b80f5080a268c06d50538f4e1ec47b887731b113bc606e83211de205dc82e4fed81ea3fb2823c4191fd91c864d087211431405620c8a989fdb025c68f4f3d935228848db8a929de30cac05f815901721b2418c814313fa045418082d301d219b45058105057600f425c4d4f8612117a390c30901ea117a06ec67701ba1c8454f8fd3099a269c588c13d06123a620bfc17f25bd1cc683182b08e4304cc06e87311fa609743fd872113351cc606e86771fa626a409e84cd0e623bc439c84a50f12471c53a49dd9e7a1daa22ac0f516210376099867708aa353c26680dd15223bf43d38f71143e03d48db905f20a63d5c19584a7017e277453f40dd8cee11542668a911dfa1e9c7b880dd0e62269a06ecefd0f621cac20c825d1106221406e4f79817e0caa6a7c67708aa2a7a06ec0e9022a050c1958b1d015604147bc80dc88ab40540998fed04ba11543fd8f5688ab045422a8f151dfa10643d2832b015602fc88d8a1488ab286418c80f50ca242648738d4f08aa02fc3ff90fb0bae29e27f6d04704ba1fec7f689a0a08f1ae412e904709bf11fc20c84dea0c3089c7245047822a03a418c887310e2439c8a080ab017e041453c84b9080a446c03192d0a02b405409950299e2a288280aca931fdb3fb477e41f7830606040fb4783899a19449a891a888831e0c2204f5b82922fce04e899a8273288450c81391eb521de5498efd0f4e2a7c7898a748cef2c4c5f98877213e19dc41e83f1205204f482f87331e5a1e3418d8f090baa17dc8908a7c8cef2fcc33b909f202a40a684f88771f62269280ac13d20be1cf43fc8a9b221e04cc9468a7090ef2fcc07a901510ee3bf280ad09f151d2fce84f867714392c463288d4e8cef4054814909f162219dc43e887f17e540a680a909f099a2a6c7d889a5204f409c09984fb14fa009c53850279f62269409e91fb1de21ce42528789238e29c280ad015213e1334547847f09e61e9c7b889a5027a47945385015a13e2a3c23c8159063e045436780e90286439c4fe9143015604147c4825308d211fc26684f30f621cac3b9832d057a04d4031809701ad3fe62348d549fe3100c6c44fed9e7a1e9a6aac1051aa93cf67b88f9b1e793f9e18e8f088b6312b42d84fd1a2060c7423d90e69f8b0c740a182fa9f7f284c0138a149f6b04ac6c946f782ee1bda001c55300053e963678f80885704f42154a05940a3e92215d05f08561f2a7d2c4d70cd21bb27c3c5f702b23ed27bcc06309713d8625881649ebf409c36c4f5b952246dc50f4f579342261c4d38f1581ea47c2470c1330ccb2a1c4708f150cca3f4c4cf466584ba19949a48f45827a3d5a332c86f10da04f47a290b11eb60c6c784866516213d6e09e8a891eb21ce43c484d31de212948e38a6a9eb3134c3984f4584ba3d141964f578652)) (q (ReplayFast.packedGroup 6 0x401c4cd84fb09a226644d3898100ce3d8c12c915b246118b638184fb09aa401c7d2862c8e071f8420f83f109aa401c27d8fa5138a26f44e489850132019c12c8d471de61c9c07587870faa111a348c691162a1aba27dc4d5200e179490284950b220b6c8a282611bce4ae4092870303fd117e22f899f0e0a18e47c684fb10de21b44358a888e0b451427dca6b004e279c53b8259083e1fec93b8a8888bf29ac08f8fa5139d047e0138a8b09f629da08dc15b08be012438981330eea046c12e811f061204f46a7832901d61dac7dc8f7123ca29ca08fc687153d046e26a868f023e1b3c791811b199a1c144418fb68eeb134c84f825d08921fec53a47138266156434389a68ab3134c224899a89d31d8c213445f809200744cf8133213e4d2412e8f44849b1344535415b80921e0c22f815b1f7203ac12684e9023e1c4c444848e89d320c4247ca0d0cd60d3c1cac48f208213647f48fb916f21b24816424d9f7203ac3358fef228a047c3ba89a125860e54549415b8f06117c024801d08860c8454184c7133e3ebc9a48a1709d215740ad832701d60afc12689e689d33ebc545445f80921e0c00e886308be156427447138612056a2accfb901d604cc8508f710f4e3ba2274c1331f7203ac4cd840d1e31117e08f845e872b04f47b48f06823f28347dc866b091e10c4274868f226e1c4c83786ad05b6047c1ca855888bf26849618fb901d604cc549825508bd1e0e3c18049064205dc96b4863933e04f4541877f14d51166169849d0ce60424606812f22721162122cd6d048920fe1f990de879f170404e91631bba129c1e747ff85e247a417b47838f06179633982d3208a17923e5cfcd0f833e1c99f415ba142056c7b884571c9d1e0e024801d213e2a0c737899e80933f4c024477b82e23e8a3a0c41f017e46848694735889204ca391c0a5060a1c8604b8c828e033dc47cd8f7723c9114e2248a748093007402486c9022a114c08a870088a71c3c7dc8103020e19e2024c01d0092114c37ec32b01563de45348a9888a71bf44388a91065602ac7bc81590e42161453c872308a627a43ba82590e630cb43b787291101114e7bc81590656161419082611af20c145d8825308a51c8e3918a1914f204cc4f4840522361da40784723864235e453c813300c6101412e911b25a11c8608a814302123034074887310e212e401f8b1c8cf3050c18c86788e032a0c535840f20a6401237eca8314d62fac8024677a00a1dec3bf861f0f4e03ac25483551f3641dc36d461f8132400c80245e58ce6042460682d3066f12e419b86ae88b30cdc3594049803a11642f284eb08621b240a184d9097a0ec450683551f7203ac02486770c3d19e64fe91428cef026404291070291187e38790b9119a0ffa024cfb90206045450680490e1e42e40a188df1639179600e84590b1a179430f840f0132131c24790050ef61e9c0758f710f0e3e6c8f284a709520f241aa844f0c721b6c54f461f8b1a29d22f2c58d152516160818107228114de1b0844e88b31634545444981322a34947442b896204ec80f43ff9f7219ac26c843109d6050c36483ff0dda3ccc5bc844887d30fa40ac435f86be113a1ffc6c9152d02560c181850481007626680951622007206bcce101ad0e96184813d01bb133474c401d803a03721bfc41f06fd007600e8fd313490c962588fe282bb1cc415940dd812a007426680dd08fe3bf43d287a71ee205744d2813d061214dc22c415d81ba007409cc321063205a405580bf074a29f206ec01d151d025633b8a9d003b037404a849d02720ffc00e84e5064a04f4184858501ea10ac82f87830c721ccc8208f2d22de057408680ab0bca49dc26b841f02b23bc434684d721161b243769039012e218c52188668bcb04f482f87330f1a3cb45398e271a9229fc0bf8a648b0b0c942c29277083e3efa2c2c325099a287c509809927190c964c38325211603d404b899b14862662192c98701ea269c585899a803b04e406e809507fe0074192813906123bf43d284591dfa1e9c7b8813d08fe133429bcf3921010c9600e8309027a286407a842b20be18e43998f711e5a1dac536916f013a352422b87c114c20d542c790a91e021dd419289e8849b05dc8a6401d803a268477e87b10ee6093419682bf130d007629b89a7130210e419082db228e17cc31c8177227203ac00e8f93107e19e229bc6d51ead114e04b8c5487ff04e404a80dd0a6e179409e82d30a96110c2c2845314ca29cc1ff89ee8bcb0b4c2a58453087226644cd898106ae019c04c89a3229e43745c1445385a6114a29bc13901ba025429b8309027a110c26685b1152211fc77e90810f4a1e9c39a84588b63094c3fd4585899a1fec9c687410ffe3e6c10c84128a6f268477e87a71f363dc4221843f934e2a144cd41398cee037404a8139088610fc3908a92887f161416d8139088614dc09e847f099a288407a905f13e21cdc39c8f710f321d743d3843f09e229d41df83c10316093411045858272110c2f28139152614dc09e847f08861b2424e8a210f96223444486391c163fac2e282070bc616c229bc139088626546c189c488871b2433682d30a6e421c18090550b0a419437784b10b8a187c37e8e2d1fbd04e638082d305b604e42218a750c5a009c80392a31501110e1698139099a275c4ca89c501ea) (ReplayFast.packedGroup 6 0x3de40ac86ca8a77008454940d7812e035c0a4404f814a2e1a01ac035009d0e9637386eb208508860fb87b10ee600742f88e9513b10376093932880d71e7c00e402184420374010804900d60e94332424d899a093222fc41f1079008606e80210f1604cc41e841f0a763efa110c2210042117c3c58a2100421e2c06e86c906361c242fb883b1429088606e8021026620f41f8841f100e1eb206ec5f9004208845f980dc8bf341f4010453b8042117e1808441814a1c8221ecee5229e3242185d08b09ae1b24052809d1916459c97486ec8443008483e878b130d0376180920c804300841108309027a16c403580dd151108861108fd3134d08860108fd30d72134c00e868b00d6088415e8ca5133e120c322811f213a332407587f70aca1e7421e8355265a26645fd899a844317e44cf411f8906191422040b7813229ca010c30b0442047c29d845f162604cc3c58a1f1106221424b80e9107629fc2fb933f08ee11ec05b8d550041117e09e801d13de0b145898133099a117c7fd453b953e0c2e110811f061600743228b130266114e2de8f5f1eb10c2e129811f04421334185845302650c2e3c58a21027a29d400e84830c8a41c407584cd0e0247943b58737065a1e641628bfb087a27c45338355265508863fe82211f62269a110c11f0ffa2c4c5b48b13003a191426684830f1604cc34f85bd012e1b643c187f70fea0c2c39d879d0eba1d940a4843d04421c54079853b02f11a7e162903d0d3d1ff654f811f00d6007402486451352125c08a81711b4a364c3fe86808fdf40f43504783a03a1fbc194411f8f0601ac024811e8f1701ac024878b07aa238424b880309ae13f4535841f004e29da401c06b0f160f5440185b11511200e03580490f160f5408fc8e1023e29aa3eccf611a1d1e2e035878b1fa60074160868b21e2267a3c5c78b003a368c035804911c241f483389ce8f1700743c184cd209e40ac3cf8799095202643f98a75204a3ec44e1478380d601244708fd31626273a148d1e5142501ae3ec8783052201ac7f7939114251e0e0358fef100600743c5806b09161354160878314ea219c4348a329007212c510884d14651f663c5801d00d63fbc7e9814709aa122c3c1899a8f5b419c540478b80d61e2c84581328f1704cc03586c91fde122c26a843109ca4b8c4c88dbb1a16025c33dc6c9190630bc3738c9904223724627406f80de046205ec0bd13190b4633882d08c87086460d435b8a620d6a2fcd095003917c63d6801c8bcf0fe48ae455786a2190a222c6cf1f890d661e2835887b31a3469c43d5a5e200721e8d04b00390f3e189893e83ef1ebc00e40498d3201220d2c1f703490a4e0b782928123009404843b9a5aa43aa1bfc3f907b10dee2a68444852f0f44377415b8a8a366205ec69910b501b68d3801c80d701b49024021804201ac05e931680db01b400e8699180a0f3c26a90370cf6199c1ea815b1106179c16289ef01d20dec14b8309027a122c129888307723ef405580b1021a29fc6aa837e87ab0a5c2ab837a879f0dec14b829102b6287a14bc29702b70dec0ad86b90f1605c42698109088e0d541e7899a82b70dec00e878b02e2051c0ad837b86f60f5454f45598c6a337a1eac01d02e201b41bd84d507aa40dc084867b088e156415e82c5135227c409e826106aa18e400e8a7522ca47945338dcd0e6e102c6fc4559935215643b592928ab3134c72c43d584a60dec00e84d314423a543b58f711f360f5481245578612007434592911e0e0c9c075876d1006291a22fd2fd0ed5056e35c9293012e056a1eac4a923f50e3e1ea855686f72c4c03642918612007416087d91e0a4b84075876d08ae291c3d992f680db04cc0b8806d0522269c54f939114e50a46036817109a611242ac878b14e9051e160898680db051c1bd801d0d323014441806d1106042426a90370cce19ec34c8c05091618c4148437b803a13542458a1f05820e3a14bc171134d051e269801d0d323014224814708be219c0364147803a134c224825d1426277474a406d863613549838109088e40dc333867b01d21b3c24582911f0e0e6c036837b028e0a5a22fc109088e135481b86670cf6122c85a863100160a462fa831b0f8214a423d8207026a0a8c14882f0871f1e0c53941399f2a332a00ec1390039058626a848b08621394361838f1e56173488c8f3302c21c2214bc4d50862139425e808d05f60a5417b4139852e04e40248a71153a13447e980491622269214bc2970d9204e42458f2b0bea0c6c5898f090bee17c422f85f8852f04e47e98862852b0a5414b8a4690c704e402489a5153616c4269902715391f5615087d4907f1b3c18d899c8ff70c1475a418983122f723eac2a3148d056e0ad876a8f07026420884d11ff61dac3b88f710f051e2e269813d06123e3435c8639148e03ac7ae47838f1644340a4477581d64b620adc4d31ee23e6c50d8f748273012409c815b134a04f43bf8a708273012409c8a8e8bc3050c367831d13fa1c3c2f04713876620fa00ec049003a2a1a321c5150a46190a382c35106a639aa381c7b10ee61cac9c246cb863e49ea316c6cb23ed117e024887c872b08d473f415b80922a3a08dc66b0729012600e804902b6046c22f86910cd618e43f0841f0c5a1c0c7c68cc314e51c0e31686910cd618e43f083f109aa))))) (q (q (q (ReplayFast.packedGroup 6 0x1c8c09c8687028e2844099809724ee0fc409e801d043e29445278a4d083645cc5254147a4ee107c0a341398e4604e40b5824d11c204f400e809702a228ac51282570b7e009c8f28411144e1ce439487890f9e48c41e588e300c64aac5114151812e04f400e80f502a21ccc39b87390f321ca43c487cf209e2b4c55b82570b7e0f2c2f388e3082248c455592c9158505ae09c8097014a320c3648097014a122c26b801d02663cac0a392df1a9a1b9c64c85bf149904e609c908b003a117c123816b04b60c2c512416b827a0074815816a848f00745358027157904e609c80a5012e091a13fc9cd1eb1013e024801d009e09fc3918f8302e226244d8809701ea052439c87890f9e0a344da8257014a26b462f85bf0796473413389ab07ba26ba146c01d211626ac32989ac84ff00743bd8996809f013c024425b944a0d5c511413b95520d5c55a404f8276013c4f6801d02e207de4c489b71b4626c209dc04f003a0c1447286811b2200740b88989136e26e493a89b0809f48140b88097009e483400e89ad092e36ec04b898909aa10c427286c91e56029412389b50b7e326437385cd162a30cc1738f32809f00744db898909aa0c144dc84d30d72013c32386db060e1fdc39d8149029e03ac09d81f719be291c31982f4848f122c3648f2b0862135c272908b25c619ec6a6404995260124110c1752159087e09e80b1047e1c943938df71ee2127c8fd41f7892215647e441a7803a295a0b5cab7004e2b0a0a3c01d149a04fe0138a4e8223292c96f8a4e821f007452840bd803a2932043cf7f194e05ac3a380bf017221c401d8159010d029e03c89a1194e12c409f887105260c4c5498a911432134c07a811f151d01e600e8a5280db007452c406b803a265a027c64709a64062024c01d14b500b68b18a6c804318a4099401d809200741808021009e0c84672401d8042013c024801d059e0c8403c802d1f1205dc035402d805a07dc3d38f71017a01e41848f9b153e2a1453a401d805a07dc053813d0f4e3dc400e84c100d9029e016804f014e007205ec02d03ee1ec43b9930280f300b40fb87a71f363dc4027843e80db47944f2406b805a44e4075806c809300b40fb87a71ee21e9400e84c7009204f40a7806b06124a2c06290a680d700b40fb87a71ee2012409e806b052200b405e81f680d701e4016804900da03ac0fb806b0f521ecc00e848720ce0984446888914420b041e883d5060e4d24248844d0cea18e433190f91ada43340558247034e091205ec1330f621dcc00e82c11ff501e601681f70f4e3dc47cd8079143e2a145094079805a01240fb87a71ee2131c09e814f0f521ecc00e848700f23e243448ff5016d01e600e802d03ee1ec43b98e950f4e3dc4263813d029e3e6c54f864704321b62024c02d03ee1ea43d987a70af23dc400e8487009e051c0249189130e18e48279093133e269c22680eb1eb5012600e802d03ee1ec43b9804f028e0c9c18387a70af2012403c80bd1352261c4198831209e49ec47040bd80f2013c83389a880f300b40fb87b10ee600740278147065a092c19383070f521ecc3d38f71098e121c024832113521b3c7c484690d121a4c3508639017a10ac41f89fd04ea3bec227801f0d2617d436783051b023e543ff82070a52151c341406b80d600b400e804f00f20c24053c4c1130101ae016822100d62da400e9067098227c2049c6891fe901ae0168321044201e4191804900d501e60fb87b10ee600741e88327058a2762035c2dd0ff500b60278021064205dc016806b014e16c482e8a90805b007401092e700d6029c0498309027a007434580211f420c9c9488f0704b6128436086bf0ed21dac22b810f022203ac31c874325163dc48f38553029e14bc0168079089a087c1ea885910ae1c5a10fc8d111a61c5a049c3090b62007401088db11ba2904970845701262c02100ce6304fe3752035c201009e0084190817700d60c0404b80a5181508060358021014e2a4c18d8a1910e621c41ea927b1505029e010804f134101ae00e8021009e0c840bb80a71341013e37e804f003a0454010821f00d64bac439887104a6050c7bc832b01d229e40558b1d020a4c54530837106fe29b2035c115004201ac18390e71ef20802035c01d0d1601aa10fc01d00424b9c7bc832b040302ac53c82530e6101ae7d084a909423a62027c04f00d60c7c23c81f70f621cac3b987a71ee2131c08a8d8904a647ec2018415065a04ec15e816d0156035c24d8a5e80d707dc3d8872b0ee61e9c7b884c7022a362412991fb2606100c20a832d02760c1c15e816d015602fc06b849b15d5013e29d806b009e11e40ac811501d21b3c7c48ff90cf1013e010801d25d611e40ac831f022a0c840a180e90d9e3e244fe86790402099c3168f6b032635ac2b9828d009d0806367847902b204540748679020a11a419580ab063e050c4fe8253012e008400e832d0ed61db43b78f710eb61ecc39480d701b60fc41b182011ad60a342b942018bd61a241008207044e087c80685b30c5615942c38aed0d450d8e05283630ae6089c62a436388d20c7c0a186cf13fa0a341518445089e081c1b1900c80d714ec024801d0042025c129866521064b9c23c832b0be202ac470806b147628fc2029057047d19961908305241917e60a18b1c8be30c640a186cf13fa) (q (ReplayFast.packedGroup 6 0x954184801d06521da43b58fa70f0e439425084a5238e246a25dc309003a20944118975123e1a2c160825325263c947938fa10d6e1da431f864b0d82154c29685d3016212ea2e1c40526bd16de00e8928854305c415045b1827a1ae48b18a4c86bb13241ae45a5917628da2ccd2e50b0f40cc9814573803a23b22b0c01d106e23b22adc01d126d14be2978b7c8ab3007449942a1892e356c150912a8a9f007449a453b861223b2297cbcb177514b6184928a84ff191413f4519899646d223ecaab08162ada20bcb75170208445bb43f3803a240a1f4c4cb0c8a120c81a41cd9ce602940e6435b8a1e14642e8402b80560d6a1f0cae915de2bfc1f98b0881a72b7c06943d586a20d4c1f443d18b220b5c0fc43c388e204d214bc65d052d0f062a29376875f2e6c60580c319550e8601e92ae872f019c5564003814a320c04b800286db0c0c91c854d0d5d0d6661b8c6b03762dfa162c11502d908ee212862683e744dc119903a807300e486741b3882e2b82091c12303663ab40d78dee8367048c0de81b31bc106c60d88bb283df32ec5f3821b196506c60d881b3037e2eaa0d8cdef17a206c471041c9886211f2091ce211b5a072470a40d59da637b410d8c7a81a3197c2b040c587ba251a060cb910d69015e12988a2809705c406a40318b3a0e3a012cb5b16aa10ec5984003804a012c01880cd006202946418df500063b641078e49044e031c65e4003806200943118df50b9e012c00184ed085a0e6c76880a51906083c04d8e49075e151481f8ee314d6364c21d81251a3900c60258031007a00942a4819903d202946418e73018a32f40e6809b04a608ec49d404b97aa0294641853b004a07bc02b85490c46173c2e685a5009644c47fe8f94809707bc012862300ae152400184ed0096173c6a280c109364472060c6d503ce166c9bf859903321d341c182770d3219b40238ed11dc6196c68e405783de02940f98c82809707bc0128623000613b42164031814a41d2012c0251db202946418edf078624a2012c3d1014a320c76f800309da00941b68edd0a5a012c6fa81e5007a36f47688031078a2064484805707060d643be82130f7e0c0c724854d04463b8c3778e2512c215542de85b70ae218ec3c0405780ee015c71281bd0781012e0528c8304363b7a012c0a519062f540688bd507a2030476e8025037e0f52012c3d1000613b41f08ee101823b742a98edf0a5a00941c184c117aa029464182c50f761ef43a8877906b23b442a7804b033207548088e24804b0f440528c831dbe000c2768025085903062608bd507a202946418edf00062d745af81e70c4a08b40608e2507320e5c1d08ed1078a24240dd8d931d6a4c6c09186a90ab5130605283ed9906130476f43d1814a320c76f82191ce50f067da8eb4870f186488c436d8c4a0e8c21642f1881e2b8a162c5fd1ffd07ce6fa8bd5041e392411380d1818632f2066c549060500962fd8bd5000613b40688ed90c4a1874770802507a61092012cedd17aa000c066859d0aa614b401283c507164d5c45b87770efa1e043d087c30f7e17742e185750ae21a2c26281d30c76472a066ced10fb61302060c4ed085a14ea001c92f014a320c0f980031ce603340628ed91b2632f427c8055058a107c68780c1040a0732162c257013625720f9c00303df39cc5ea80a5019e320a001c24b05e20fb40528c830a5e07cc84590070842135476c81ef1626098c1c38edf0c3618841b68ee11dba3b441e0803114d624ec484896312c2000c16284830c8a1a2c3f74387814a320c063821320c232f20f7d00709aa422c1c185fb0356164c0f781e503be3b7475a854b1bea38940178b930f7a1d2c9b38277050e338a0f9c52f014a320c1f682f103e618943118edd1dbe09841098e49044638946c98125025618c475a90dd037a3b441e2890883e7029464187e11db243741e88ed11296031c1c38cbd1b263b7411681f3247224240958eb28a5f029464183ed05e22f5429784210a7514be5ea80a519060bc42978edf0c4614ee0688ed88a5f2f540528c8305e2098429783c51da21d34260c21b1be90bc617883ec87ab08b471242f187aa029426b86c90de2320c3798545075e39241078df526ca099c0d58f3109820bc2297c90900ce252a260c231046608ac1128cbd1dc2389472484938b423fcc03e875887a30f0c1e083d0881303445ea43fda61e25221b8c4931e7d035608a87d881a70ff4573840915e9033606980cd01aa0dc2254c90f09c2244224fc96109c2257a22bc8f311e20d5c47b445592c60d5c4aa443f841e320a215c0b112790fb64ad80a50136320a1eec9450c8a0f3a1eac5cf06c63b7a1e8cedf25d23b421bfc4cf08250dc665e870b19050d8e1b1895d0b8225da1b1c5bd0b7e2582191c5bd0b822c12154c2ab05524b12185c01d09a2134c55c4293803a2b3453583ed13610a463728dab041236c2146d0c314ad096e24b824d822a425a10acd691816085469b424798d637841078e3c82d7363c22a8d3682a331ac6f0821b1d5d029e0db8db4810f085468a4079803a278a027cdc3032a011c09740498a26476a016c02d00f2013c81082ff241900b60278049005a029c02789a100f2013c04340a7809e029a016ca91027a1ae4016407980f2013e110804e828f16fc64c41398e22322a027c01d009e) (ReplayFast.packedGroup 6 0x14ec64282e1046208cc1158c4f17d2326c2498c3a82ab24dc492802902aa24a412c907d24ee107c84583f109ae1b24052809b04a6317c31186250dda326464a866b22ce14ec645832908ae0d5c1de83850ed225943c692b484bb1204033835c84b349dc20f815921160fc44a6907d11e20c249978769102a0ca412c886b120d072e3c691e10c5105560e5892902aa25f405285cf04b505560aa81cb125224d41498925026609742a9837e852702fc0254155839605544a4897912d63f4c350890082ab072c494893502aa0a4c4a183fd127a23bc1bf93690fd90a4e0aa8929052a24d20aac929039624d40aa8293128624f427b811508221c6c1bf429382aa072c49a863f026506368c082a1031a1cfa0e5c925125200a4154841f0fc20a4c4b9837312aa11542058ee522ce44c478890dd228a37ec7768bdd0396244a149c029055224a4149832706ca0c121b9c41f1a9612542a5858f02563e721b2c029083e1f84169854b06ca0c242e085870c550d963f088f108ae102c04d843c864f12543a042a9926e0a4c7e98929052b1ae414a83090b310a561be88f4852724a4014849512fa0a4c20f87e109fa12b420e85ed12a63c2c1f3840b08ee0d94772429392d20fe47e988ff061202c4807932f0af21da4194832704b20af4488854b09f645144a989711e1618e42408f6684ff133c36f83c684df2f645c183c517bd096e04d8f2884430f1473b41f18c4a1aba02ac2d30096096c1508055055a17cc88a418d855a0e8c8424147813a1e6a054c5cf028d00a60148fe5005202a427682fd005902a60c686d5015200a40ba831305fa24843408d9a838f33640f88da4831b02a40148317153504e68f1841f137a009c57540a9805208840148313027224a40528645062e02a209cc029044200a40ba8313062e04e4340892282ff029404d8c9c82730c5c4b082cb014a026c0ba831701fa478c7858138823f1914054c09b015103f62e78363193100a60148a570ab200a624b84ed023e00a455d8949115e22cc07e907d172e26ec1f88027027a2b1c8f2845f08361cdc39c8ad7155e1e143cc878901e62b3c7f7802c81e715ac244809909a20d5c329906d191e0f2c1e480f301da0dcc1ba86490c7a16d41da40fd92922aec56e80fd159e1f8490281711376009c563841f0dba2b5a07ecadd0c8a252455d809909da25240168add157606344dd813d22d64792014c11f005203f40bf415f824a1fa207ec4ed1fde00b449d8497172e135c27286c901023cac04d815f128616fc64c86e72232264407e8c9a82bf24ec04d84971fde36ec27284d70d92020484484f7172e0fc484592e31272264449e842b0dce3d446cf815e82ff00a408f817f038d09ae5358a2525e226b20e3c4ed005a0f3c48b864d079e24ec052809b193a1b9c64c85bf1286422c8b4893882ff0c04014c11f02fe1f8490280290d1613b4016893b128e245c27b86b9099e191c7b187ed0f1a3e9c87480fd127212247a88cc9127a15ac20f894281fb108420d83fc805305fc3f084d50872047c24b82a90faa0a5408484470d9a0da413b80a5124a025c6178bfd170631dc634802901c2071c07e872d0e5e1d7c3a7826f0a1205e20c6c04b02e20a845d88c1682ff047c0bf8097014a305c0b88293031a09ac09e91e50e7a1fe436b8a5884d726e442280a8831b2ae413f89ac82ff029449d894701360f74054c5c1193a326495980a882bf3c3c3c9411f803a24dc08f818d02be3fbc902817109aa10c424b84e50d9226440408dbb0c721b9c129826b013630bc64c82110b7e313c0bf82e925c6174a135c01d11e6246c1608f2482bf3fbc902817109aa1f8424b84e50842106c0af86c90102026c0bf85bf19321b9c58a9269193a31dc1cc91b2831b047c2a7920502e2158208fc55b023e125c0c6907d172e00743648301014a24b412984d70d160074135809b18be0e543768c9d0c4619340bf852d11d50e56241801d0c72459c3f78c8b05820d5c48c426b803a23cc33d891a831b3f4c0c6801d0c9625c20c6c54f0a763d9208fc01d126e007408f84d720fa422c96f818d0d3e18b20c6c15f09920074180817f0cb6247433d88f482ff007425d88fa82bf0074479895d02be255a08fc01d023e25c47e9864a823f09ac26486cb023e09742088fd3031a05fc20d8395205d063600e86bf0d0e0634265424d86c61a8a08fc01d092e168c322811f07d249f407582bd049a23ea365c26b200e10842569181014a026c648841d07f21afe00e8663260223d2135c01d092e2584535826b0c8a047c1f4927d01d60af412688f28d6f0c044b08363014a1a8e2e792cc8d43057c49b469f92ca057c4b6468786123d944b4815f0b4519ee16083090fce207a33ac559128919964bd801d15b1198e4b4801d1589168e56a801d12ed132e4dc801d11fd0a8e34784950b460a8c35a43fd87fa250a135c4cb04d5196e1d985d71e810aae15592390d65192e41b862c8c7f007431f8fd3120118fe7e9801d11e6063447a463b89aa4e22315c6b925ca18aa318c01d103518b64d8801d11ed18ae20984cb14d517d60a78149099a17d230ccd411af60a2c69945199f3614622fac77511c117c600e89148bcf0074984453b803a14ea2a9c01d0ff21dcc2a988ec8bbb007498545d385d6358a2a9c30906510dfe2dd837e8a5b))) (q (q (ReplayFast.packedGroup 6 0x10542078aa083e705840f9821f02ff08840b082fd004e4be43d8877304b23d340f9817f04d509fe0fb892882ff11e40ac817e84d73574949425985fa093601381768443058407e421f806623b20fbd2f90f4e1e1c26285c10136103c8aa80bc83e7058417e892483973c4c6b74161803a0bf40b08a56834f225c0558f7922822ac41b08c7d154105fe3678143063a27f408a80e91f123fe48a041738b82027426984f10f4e1e1c7cd91551bb9058609c8487253e1e9c789801d05fa293209dc01d022104e600e82fd0223009c529404b89a6012a087c4d310010436246853681fb009c49740f38b7a02f678b92f8800300046d0408b9d16359c72a406b8416395202ac48d06bd012e77487a71ee23e6c723402998ee39b410c8ec6804f04e401382ff00520154013804b1fca05d408785cf014a01ac04e868123be28f460a402994e20154014802702ea012c7f2831302e61a0404589c325e228e2045c08b1b4901ae01480271f0a1a4c954831102ea4d9425884af067244e477d8afc80ab009c0149365095e0c540258027014a043c2e78175092e14141f8802902e601ac9aa8055182617042df80fd13a1015602a89c080d7043c099802702ea043c24b8505084e0b2c0259365095e00a403583310e0e44bc89c83a3055a3672035c097014a480202acb03043e2be2013c029021e009c12c8055092a1b3c3478a0524ee44d45b084d705c60b8416f80a503e60e1c21983d91452060482d8c0709d1015612c84d7009600a401386cf021e139424b817f172e015404080bd01e61f7400e809900d63252079c04b04b2135c07980bd003a4b7c09f40f3809600740bf899680ab0fc400e88e1021a04f40d3902b039628ac427885323ca015439b873908361e143cc878901e6288a086c01d03ed01ae0998a4b0ad6295a013c259004e00a436184d700d5009e01381a70095009e087804b0d3204444708fef021e012c34c811111c21f5426a848b0fc205840148109180a40dc22386cd0cce0da409a810d027601b436e813d003a228401391e5084e1ccc2f78f2d0ade484209dc10f00961a6408888e102c2135481b8639003a2ad42298ab88223012c0b0813d0d32043c00e84cd092e04ec26b8b9707e2025c2fa87390f12293452a85bf07960f341d98110827708840b0810f009600a4126864504d61b7409e801d0276479478d92ec84d719140258161021e00a401385bb0db21fdc39d8a62804f00740138d1b1581093609e801d0b46229c455802723ca104433187370e721e143cc878901e6346c556422180960584087801d156a2ae4322845282c31a64087804b003a09344708161136a26b42688fef04410586902810f0052058412cc10f00960c2c05e873500d90936025810f003a05fc4da8301003a26b426682218892132a0e5c01d04d505fe7d88028823f170464b40fd804e2c3205ec0bd0095022e53586450b49012e014804b213e24ca025c04b021e24a4052802900320932025c0fd060a00a426b808b107a0fc408789290136012c4a188ef04ae0c6c08f8f09127a1754967404b925203f41828029107a0fc408780a504a6179c0bf809b0636047c78485d5259e259c2df804a82ff00a407e85e701360c1426b808b11f623ac2df8c9918ee1b9c58a817f0c9a18b20b3cc5f04423a2a0aac2571d1503f601480fd1ede043c12c80fd860205d4014909f005203f408fc31b240d03f608f810f084e1f8407e411f82ea047c09cd09f0051047e07e87e10faa0424223839b1e4211ec7c4802881fb043c49480a50d6e19d407e811f222d043e589802880d70a8c89b866d1f821bb2025c611065900a6276827f005a09fc150804b240a0c4c014829506ae0e0c04c806a80530a840aa827f02ce00a486b81cb021e04e42e78ff7064616fc58b415580520a8486b83f104fe059c08789c515ca05541b88b05043e2bea14ac16714e909fe49b816782ce0a84856406ba40a00a402582cd00d61c620e5c2ff0095059e0b3802900960a8486b920507e20c4c0e58929064e249c16c83930c72323c3cc87f30529072e02580290542481418990d707e2059c0878d4b12520aa40e5827f05b20e4c31c8c8f0f2a1e347a8892a84ff059c49341cb8d72352c902831321ae0fc447888f508ae0b641d983930c72323c352827f0f2a15942d9826303950c9e01482a105533e0c49a418d819e2f7a0b3c2a102ce00a402590d7092a13b416c83270059059e014818d0d720aa415090d706e20fc40b3837f0fda2afc4954327a69e0ab484286b1074644ba154c18d02aa043c014804b11e625740ba90d706e20fc44ab80b10bae446c3e686e0831b055408780290096063415090d71e463e0c1b883f1097e23fc4bb8969076602c42eb91ed0f1e1e1c8e342a182ea012a0c6c31712c1059e0998155809600a48f1833b0a95043e0b3804a80d7459c78886ae80970554276804b0059015600e8a27004e2622025c04b14f600a2025c155003a296c0aa84ed005a00a40aa804b00aa0c2c05e809900d601b409e814f0e7a1fe414a406b803a26e422489b480ab0b4c31d854b021e02f4035801d1496026401383570816293c20f843c809700a48c0804b031a0154537429586fe04ca12cc5cf06c636820aac937124a055412c892885272d9c5b683c5165d0966052809b04a6317c13381ab1fa6) (ReplayFast.packedGroup 6 0x187a0a4c4c7003a0dd427a87a50f4e1e347b88f9b264218e422783550c3e2ac40a48aa0870f0cac0558f79093a3f3c263801d144e100c27a87a50f4e1ec43c68f710e560e1c2c78a2504ff026406c806304fd0e1e7e78f79003a289c19580ab0292288a1c2cfcf003a0e14517887915990e1619580ab1ef20c6424e8fcf022a131c00e8385157a29ac201900501321e943d387b10f1a3dc43c3872b0e262e7c55280630b1e09121c2cfcf003a3c54508433786aa1e9c2278f9b1fb9052663e84a702910b465138f151589042619382d3022a0b440848673066e3032168cfcf022a131c00e80e906560ad47bc85f90156041425c806300e60b441ba84f310721ec2193cfcf003a0c9c56b8add0dba2aea193cf791f9e13b400e8429064e2b0420182b71db10c9e19580ab1ef23f3c00e8ee9064e1e921bfcac914563c5456a437d82120b4c1514375882a4c921b9c18703020aca1b4c01f069e28340854365898e10546ca87b486c748746be43618bfa39f21afc7af06bb14643d341a3814a068c83a433187122a82196c00b1b250c9e09985c3149d0c8e3f8806881af007406b8664863f46b496943158016000a188cc9518ee1a6c64e430b9d1e3ad20afc49102bd07de10c81f6806b0a0c01a430580163d22069c0d307c10c06005802c82b7002c0ad42fd8016142a0efc3130c5900e60ef803885c73fbc6af40d18d1a0342166c00b23810ae600582b88577002c15d42b380160aca158c00b05610ade0058304856b149c2ab42ad8d8a0f62155c00b0bbd010600580408553002c6dc42a380164a6a14fc00b1e6d0a560058b5e84ff130c71a424587f2386a0d2c00b0349025604a8244842f092c10b426b80160ad20aec00b02b909662398d5084430a7c90b41f7997e190a0e5c00b24e1069e16d859e82ff1c3c1ff414fa3ae30b20a4c4d323f5046600e8d5c82231b4c8bf41018156131c04b8419174502ee4948927017624aa037c115262a0404082914100dd043e08a846908ee35548a089df023101b62018a4e80170c04005403f861201b2005c03f001605fa01fc01d126a002e00582fd01f9004e410801d113d003e0098a528017002c007803f0ab5003e005803f05fa25240078adb02224be2007c00b001e00fc08782fd1292009c0bb8f5908b23dc47cb8ace821f0bf405ec901003a26ea01fc6b9007e02f4184814f25ca16da05ec03f05fa16c4492403f801e15cc00782fd132d003e007800b0ab60bf4110800f801e00fc00e827f126500fe0748115028612741958f79063202cc05c80ab02b202f416981150ce6042460684b904b200fc8a140bd803a094c496892b0f2e3bf420181050e05003e0a482fd001e25140fb893a801f003c17e802701d21ae426281cb25f2405c87080bd0f4a18e418385c10f1a1d140b48893021e129c0d341cb85fa05240e58ab682931794007c00f05fa052456581f714d5052617e86b908fe0a543228a5681af3c4c55b400f801e035c13583ce81af0a8c49284c51dfa1e9c3d8872b1ee21ae423f82950c7212741698115012e052407584b901ae0c1c16f8fa9056e1a2415540d7822a0a8c04b814901d612e4031849d05a6009c0b48b9f0156105406b824f14964c544f142a385a61472135c1cb14d508860058a5a838b488c6cf81c50d2906466cf8df1244505ce0a7841282c3307461e8dd8829f1fb45c287f68277313c10d8dc681fb04ec07e41399366007447c400f801e03f4007813880db1da42ae8f2d1f4e128c2509264801f003c17e806d1269003e0078133098a16f446c8412801f002c2ad800e829b355433c400f85fa04cc005800f029a1ae42f284df14a105360a68ad71376252409e826b157505360a688a11146050c4a1849d05a604542f280e9159211fc96587a70f623dc4395832b163a02ac6aa899301ad0536025892482231e9c7898aba801f0bf400740f39ef22b0a007c4c5001604cc52d8a570d7203ca005c00b03e6003a009c01d125d002e0b0868f001e0c840138013093a0b4c088935300163f647d582ad0ded04460b0800f003a24d4099868f267e17dc2ea801d108224aa009c58d02c1003e17e8221001e4d4c013849d05a61a3c7d58fd9055a004c37b800b801600343e840138d1e0b4c7d59353093a045465181350fa2004c0058076801f04440078ad5059a280412888a904420b4c24e868f267e0aa42ea85f70ce2198c35984010fa6184a007c2a3001e228441a8811027a09ac449400f84420b3434782d3093a0a8c99f82a90baa17dc3388e710d66003c2c4854107f6303416882e3029a24144a18191079d053626284f50f561f3c3d38f71027a05cc0a7814d011e03ac15b82e51856493455a42e3936a260c0c889b085a311fc82442cd82220b3445488a100962042166c1610d1e127416882a98d1e1f0433087ca85470c7c110849d0d1e0b4c15186b30ce2198415087c08547088465182a1022a0b4c24e82a3026a0414080814322850a8e11082a3022a1a3c169849d1f96439c133823d001e0aac5d88a2885470884651849d022a355407486cf0cf10a860c38185088906461288190852b13147bd426b8b7a027420691ba83233cbc0c8924c84b3061c0c082b68443295c34c816083e7007407e416183e605842a741f382c205fe17e8a5882c305fc0b0893282ff05fc78181f2843f)) (q (ReplayFast.packedGroup 6 0x1b6080806d210601ba036c0d708f2035c0398fcf003a013403688e509da3d3405586cf063a29443d787b10e561ea43d987a70af21e943c6848701ae3f3c00e87b9209e4c7404280eb145e0d54201845b0fbe1a7415e8565254a276c996810d144501ce036804d1f9e00745658ad91e2a28b2036cfcf003a2944039811501ae3f3c2768f4d015601b41e981010bd23f2c234801d054203a4367814309b6307c05a8d5501b21ebc3d487b30f4e15e42438689009a03cc500924713ea0de434e8bfb06aa1fac52540f38f5e1ec439587a90f66007452c801d0fbe293404c907e80e7045406b8fcf09da3d3403683d3020217a47e5801d054203a4367814309b6307c05a80d90f5e1ea43d98689081e105410f8a6b157201cc0a440d9809a3f3c00e80f280db035c0748fcf09da3d340558115063a0074150804d098e056408d87af0f521ec43d9872b00da3e24344810f012e4e1c06c824f00c627e450092471b1a052654a87df01d60af47908a4a8237056406b80e91f9e13b47a680ab063a0074150804d098e2b0c2018f89021e025c4f089fe821b24c4252830e82033f3c03784ed1e9a02ac26380970266020620c8ec880df3f3c00e805514b5013602a8fcf003a01bc2c688b511620134221811b14622b3c6c18aba80df127408a8fcf09d613b400e806f010242e43478f4d1f96072405585d506de0f940808ad504fe2ad2080c01d08323ba43d2878d07b62b1436e8ab0810301bc02a8fcf003a2b5c1938fb901d6411a037cfcf09da007403790b91e9a02041bf806f1f9e13b47a680ab08323b9c7744085803a0b42040c68f010101be02a8fcf098e00745678ad708fe106427887a71ee201bc06d8a3080df3f3c02a801d15ae11fc45888b5010a3f3c195831900de264c080408580aa3f3c00e832715ae1064263847f09e21ea43c286c9093a2abc0428f79158d021607488b5022a02140a68a02810b019c1c8408180160bca02ac11509d6131c0a180550936021408686c90e1e13640fd930707620204802840f01321e9c3c383c906aa112c0818678810301540428149021a1c3c7e7801d0286224c08d84eb09b21b2424d808103f63fbc263832b1e1a0c646dd80ab0b0a023455882f7012e3f24201815b18564e1a0a4c08500aa126c0a184eb021a1b240fd83b1029213642639005081e02643d3878707920d5440b844a82933f3c276801d1ef210a455a8419047d02167bc805509363f3c263801d010a2af453584030766401404c832b0f4a1e9c3d880ab0f1a1e1c39591c71e3e0364564824f00c6063c4fc40859dfa1e9c3c38f710f4a1e3404286c900aa126c0a18fcf098e00740a4832b063202ac4fe809701b605742078f1f07ee093c031815f144e276c0c7c5930489057e0a1831913fa0cac05587a70f0e1e943c681590936002c03782f5022227dc139857f048905760ac8ab1144a100c0379387049e27d20a4cefd0f4a3f3c276801d08520cac05280ab012e41ec55885c31569021637c8fcf003a013444d8efd0f4a1e9c7d385790109036e07a887480db3f3c00e806c810b11fc37c8fcf098e007402688a9030e060435c8f9910a2002c0ae92d505a6069a02acf7902863f3c27584c7003a05641ba84f50f4a1e9c3c68787021a1b2406d849109b207ec1d8832b063202ac4fe80970b0a112c1aa808500aa24c4550405589d6036c7e7801d06ea043436484d9092202042768425028607ec1d881d1098e13d43d487b30f4e1e1c0ac8aa311322ac4242811b013201541e48ac3181e18e4345815f22761a7206dc1d11f9e00741ba810d098e13d43d38f710f4a1e340ac832b01560cdc11b81491f9e131c27a87b10e56025c19580ab01b6093c12580b906321e9c2bc8143031d08de00e8aa315620d5c30f418f8d9227f400e89f310d62aac8278a23001603a450582f7046e063a11fc0a5012e32420e8cfcf003a0dd426384f50f621cac3d38f710f4a1e3419580ab047e2b040a48aa8821b1be406bcfcf009a0c6415b92d480ab025c248844d173a03ac1aa90f4809b3f3c00e8a5b1f9e015408a84eb003a035c248832b1ef202ac0ac8585009a1994562868b0f5e100c3d287a70f621e343c3872b021a07445568ab901320fd43e380d906de0d540318f43075614fc22741d18e262ae2086c7af0f621cac7e78f79003a2b142018159065602ac2488115098e03a42fc8d5515720744500404d89223f3c00e810d2062013413f8a24809b0cac7bc81590b0a0c642488fcf022a002c07485f9009a002c276801d06ea109476c410d89223f3c00e827f156d0136039810d009a04d47a5902283a3026482880d920fe07448e440d79f9e015400e8a591f9e007406b828d14a1035e7e7801d15963bf406b87a6866f007455e8a6b21662a92187c4c706ba13ca146c6b906bd069e183828c82131d8c0d3914480ab042424e8fcf003a015456e8a311e2a2b3c55d827f898e19da02ac109064e12747e784c7003a0cac7bc80ab00aa2b1420184f50f4a1e9c3d8878d1ee21cac187858f04fe2ae2187cfcf1ef20074562832b0156131c55681499d2e31f202ac2b506560e142c280ab1ef217ec24e86991f9e131c00e838702920e0c2c783371562224444a8403061e13d42ed85d90f4e3e6c99086390c9e190408680550a1a1eec2b882b7033a346219bd005066e) (ReplayFast.packedGroup 6 0x64452889d0c8a225c29185150cfa147c2e48fe11145005600e80150c62028c0ac8353083a007a051c019010a145428f85c90146148c33e926b01ad028e00e80851055007e0098865080e21ba00ac0850032003400f801b002a20ac41486451039004e009809f813e208404f81490146054c2de882682a7147c28a80850146172c08fc52300321454042867d01af3bdc42a800b1dbd028e0a4809f02b20d4c20e811f010a003428f801b0a2a028c2e880d70626438c40d40d780320d3c46a80d71191047e29180190a2a021433e800d0a3e006c45f84990146174445c809b023d0526042809f1055035e04d8eea810b203c00e8861101e021404fc04b10e5021600c8159069e003400f801b0a36145400a8099013e106c2cb8085105220740a9881a810b026400c801d01ae021445240d7813200644708159013e48f420d834f01ae231c8df88bc81af00740ac809f0836026406b8085111d035e28a851b013200640ac809f0836165c91e856b012e325204fce2d07aa08f411a8027001a006c04f81e08133056420f8148810b135c28f85150b9a383a02bc167039e29aa00cd23d00ae053400c82d902b2147c28d8515004e02646a58f830ba20dc40ae836d0b3644bc71c401980ae0cb40a6834f01ae283460880190109035e06b814d05b2015c67440d7829a015c91e800d0a3e14542e581570016067469880d71849055e006851502ba063c0ce414b801a007c00d80150295015e006801f0036005402b817102de055a02bc15f00ae05d491e82ff02f21c844104179869e2834006801f003600540bc415f80ae05d491e815f031f0d3c006801f00360054606887302f3012c3cb415f8a2a147c2e8800d033a057419e81c480af015c0bb415d8592035c3414057a47a056428f851502ba107c2e68056818312747aa8e3880af056491e815d0836107c013849d001a007c00d851b002a015c06b82c90b36057c0bc819b01820b4c842847b055e04d20bcc00d0a2a0b6c3578e39033a0abc23d84b882bf003400a81e500ed015e91e802700ae2e84219405782b2057420f885d00ae3a2a0aec02702b2147c28a83d51c5a49dc2f6823d046a17246214157802601343cb414d801a007c00d801510c2052e00e879680af095c02b41498bda38b2090c03f06123c1208dc03f20d1043e9b08d4281db092c07680f2821b2acc00e895a8203260c00e88e881eb03d473c8e810bfe3a0a07ac0f50c12180c74340f586c239ea079cd130c0e183477a40ed8c0a183c77740e9857e0b0448740df850234d206dcc251bd234f206cc2131c6d035e11482270e0903266a18da10436305a05ac583266502c626b8503238a109a057c2f103662bbc2058afe815b160c99c40a996de2d9c21d8b38814f0aec07382b28133009c1a44085809600b2039c04d005901be039806f0386029a040cbe117b210ec5c7407380de2ebc0d68bb480df2f0c0e18dd480d312a448940638a2609d202acd3304f634d2025c04b00aa018c13182ff061a48dc0d1406380de015602a8063062611fc26384f30f4e15e4827806900db04f43bf8a1280d30154031831308fe131c27987a70af2413c0394055862611fc26384f30f4e3dc406d8055143a018e099831308fe131c27987a71ee201b409e814b00aa012c04b8fdb01d603b406b8081015a02bc23f84f30f621cac20c825701be1eac3e787a70f0e006421780631116221c04c8a7480c7029418684f30f621cac20c825701be018c04080ab0f561f3c3d387870f4a3cb400584ed00d212b48ff82cb1f76324421684291e3a3c840648229047202d42b2856d03fa2792034c081015a02bc05884f30f621cac20c825701be1eac3e787a90f661e9c3ad87a51f4e1b24005827709ba1a2c04280a90ace15a42b680690e3a1c7c3ab834d0e9611840bc815721ca1bfc36085fd0406087206bc4f30f621cac20c825701be018c3d587cf0f4e1e1c3d28f2d09da0b2c0528c91085a10a47908a71016b239c8e385d50762436a04ccf7d0b7e0f2c191406d82660264026831308fe131c279804b059610643d587cf0f621cac364809704ae037c031830d00da266c4198f7d11c626042b2825f03490266026831308fe015426384f3009600643d387ab0f9e1e1c4ea89c101322704276808111ce471c32d80ab0baa0ec41f589c681531a7437a8614810b458489e84ee80ab01541c6804a80ab012c18986c905fe015413b80f505b20c3467c82970f7234743ff86390152081c04240a9801a0da202ac31308fe015409e84c70ec213ca042cfd90d5e46b47ef405580960bfc189830d052e015407580851df61ee4811900a810b0c3417f866d1c56235c192831e80ab012c17f82d9061a0d0412f824b052e0d0c67c804d0d920c4c23f84c700aa20bc4c787ff12fe13cc20c8097040e0d943d387b1131615e439580df00c63c8409085812089015617f866d11ae415415d826923fd012e189804b236e0c4c0258f1500a9012e0258a1f062611fc26384f30f4e3dc47ac807300970b2c8d1804b0266025c53980a50151012e037804b026501ce026898680df0b2c8d1406d801609c202ac9a7009b3de403681011f9e007402685e114b201b42488fcf003a09fc526404d80da124402680551f9e007456d80d7158e1ebc26c84030f4e1e1c55d80990f8e0d5422580eb1a3d)))) (q (q (q (ReplayFast.packedGroup 6 0x26437382d180920dea04cc2d105d2002c6e78cad06763582045c20d0132022c62481d916ed0b460058dcf05d2050c01381771ac10b2e05e853b132d07a60f48dc28587294c0268924856b1bb426c89ca855f0af4619428d80da0d8c6c3428b85160a347338e5d04f633f2146c28d055e09ec67f85fd19f50abe73285fd1cd10a3672f85fd1cb50a2e14586010c16348c74f827b1d810a2e761828b04f634843028d2485173a743028ea0850312743564255986601b210fccc100d9085e6e38cf50516395a100cdd51a060a2c74641f98c32494466b41b991d2003c48240df9b0a037c6b941738c6a37920aac2011a0504c623284750261046e00f80f7824e01ba00fc01f1bbe03dc75340f99d22378c1408eba81ef0a2c68640f180da46dc53540e9804e26fc0078ab2817702ec6e0821b189102ee10882131851024e7208ebf042631ba01fc01d01d1003e00e8093093a00fc49a811b0d9e3e04049849d003a00fc49a811b0d1e1b3c0138321001e202c036813301f20c1c38693450baa24ac20090fd0f4a1e9c3d8878d0af21dcc078890305b602ec49687c9051a19448f884a50d7a1aec2dc85bb263a03dc0aa40bb804e0c84007800b002a085c05d40f9803a04cc0138321001e00fc49a84c501f102ee347801d13d64cfc9a285d50175046e0138321001e007403689370bba046c7cf81730d72359415e815f0c7206e41578132837316443598689218220144948fc3200900fe04980270642003c00e806d001600549a589370bba00fc08d832902be095410f813282433bf47d681868127024c00e832100da009c0078937024224ca049c01d064201b40138093001e24cc16081f90d12419c9a2813312563fec20081b883f300740138321001e01b41608f6d125a002c00a831b03f1024e00e832100da009c00789351266121c97c87a91f121ecc0494187a68601b20b9c4c5061205ca0aac3e306ee0f5a036c06d0016009c50c406d830e0554005806d122908762f5821c855f3f1c3008742830f01340c341558016261a07acc4d1d12084c62e40f39c5205541098c5081db03d4076860b01e50a866348bfd0506327214bcd031cc60a0c746428d9dfa194427142879c3a2f3c7658ecd03b23b3a142c02b27261dda13fc2ff000509e61f58f1d013e362a139c263003109c632f866f0129003600684fe812b003404a4259801a32c212bc00d18b109160068e0a8483003431b423f801a3f7a11ec00d04b108de0069038843f0034435421d801a0d9a10bc00d1f6d082600683b883f700347a341f9801a49ea0fbc00d0d8d07460068fb2839300347b94141801a05020e2c00d0a5104ee66a9323042204ea0e1c3b3191e0d5c2e090c8836b254427089528367118c2388136835b0b0c52b402d84ee00b20d3c9ad003a23ca0d2c42d015e2e9202ac1a5050a01520d2cccf19a209e466341a380f2240a0cdc019056d063e3dc890c82cf3bec61940a182ee02846c3415f924a0afc48140a182ee0d8a042cb87010a028414482871df6059c0af8cdc830f002c48a404b80960c020c1cc9d105a322a0bcce5719ea10ec726416f9df611720b3cefb04ea33bc6798009050e473c66d415f84162fb20a4c43f1be900660a4801882bb0a0c6c2415982b2057413d81f719d905766578c3e82b32fc4106821304f631420abcb8304322f0a0a7ccad02aa09ec0a7414d829a055c74982831d89055e0a6828904f63a8a0aace5d18ca082c71d401980322e646d0414b9a5209ec7524019829600645cc800b0676052434a8ec700d634a48ea8f3b1dee144c13e8efb1d4901ae005828904f63bdc7528dcf05ca01ac64c414985fe05220a9c27b18c9053e5f88cf0829b349c684827d1a21052e00582ff026648245cc814b00160bfc0999209173205520a5c24b0d29052609985bf0b7a29ca00ccb99014a006208fc2891bfd035e19d8c2481470ce461940879ab2085c6d7808718ea0a0461040a196e62f3204fc0a1013e0fe42018afe81431014208841915e9027e584840f15ed026670282191861022e7178c448113384473a87671d0102160a791dd1ba501be6a18d7d05023692019d2f3264d006e0df8ba6802b006c00a885e803f232c460401b803a203200ac01505fe212c00f801500660cbc00d8181030606d4424401f83020054019832f0036060c0fc85210a2e02142c8801e8067006c0c08183006601bc1e880859106149428b867f010a21f2037c1850302060c424824102c22ec40374085830a06043238e8d1cae082470140338036148428b801f8b9606140c08883026616f4045401b802a14840c08517030e0ce444182630b9604cc2de8ea51d8e09e47004015a5aa212c0c28181030e37d474d8e3304f20cd475a4013801a0614044400d901e004c00684d9069e124422580eb002a006c0268832802b006c8d38014803700340a6831710e5003600f800d115a0074415400d803e006c006817710c2005400e80331011003615a800c80370264006c14b003e003400d80a10a2a147c2e488ad112e228c87f8812803f48f4006851f0a2a174400f83150339007e0ae8019838a0cf40644015803221fa009c01302b20d4c1a88015083e444a00ac0850a3e14542e5885d023d004e042801902b20d4c04f8013002a22b4452889d112e1914203888f083a021404f8015115a) (ReplayFast.packedGroup 6 0x2d445aa8b5716b61a6c01c8043163e0e2c0ec8a0703aa2d12021c041039900e60e981bd163e00e45a24025804a008c15482d6804b010c218809f0f6e009495892c11dfe474a011c02303c60a7c5fb8b590046078c14f8f37051e233c9588431013e1edc5ad8b49166200d45aa402383c610c404f87b7096a11c4011921700ca01b43178339261a01ec04e8213168e0b941708227028205b41e28a6b034e03a400791b7127502760368435086e09d40ab407b886a10dc13a814880cb078c0119217086210dc03d87e500c901ee25984ab0a9a02da032c1e30046485c0bc402383c60af4218809f0f6e09dc00582a5051e0a9c0bc8065168e008c5ad8b55004a2c945a48b310a720274070936a80cb12d4259822505e9008e2a48199004610c404f87b702fa2d540128b2516922cc4110834b129e242c03d80e100ca03ea0bcc431013e1edc0bc409f813e2d740f0c00b1f2907360928b3a836711bc23186b316aa2d6c5a88b57164a2d141e2869b037a28220bac54304d5027e04f817482f32d642188179004a29aa0bccb63164905d60ba803d00ea06520bac46308da0eac2a183a7193e0294238819d1f1607d4790415796422cb41418b2282932cd45b58283169905065b28b3305062d2a05bc6f307bd027e0058b5c80bf06cc8a582cf193d01260ba809f014a058402f81cd0666029404f80b702920784024815724060d6c00a8549033a4aec7ca8141042a3e3c18981cf041605e210ac00905f5078617f81e082af052404f815705fe0c220abc05f0292027c05285cf06120cec0b09217004217ca0a4c0a5013e002c0f040b780be029410a833b18ee02dc0a482150016067400482ff009234ac03680a504ea055a10ac0a5013e07840bac26302e9073604f81cc82eb09fc2e740b7813e017c05280b7014a027c0b041498a92027c05281610a92027c02f80a5016f0cf40a440a7813602dc4b0409f813e05d402f409f8b52017c052809f06760bfc461833d014e174204fc09f0b52152413f85d0813f0c8c04f40b196822d0c25e409f814a09a483a85a90b9a151429e805f014a0cfc113831704da0c2c9aa82291e3a027c64840a78a9241d403682e5186501be15d80a701ce32a416a405f80be16a405885d10a8a152410a806d05ca01ba10ac05f0b5202c42e88549014a0854058832084db0b641e040b180be09b400c80a504d20c941a280b1044e0c5c11482788163089c00c8317211202c4233822907dd0c96112907486470294131907485f712c413a82fa80bf029402f8c168643098c2e742b98572341c16a42bb8576321c16a431f9d5e084c635409f87e2027c36880ae863b0334097831b8a92011c0cc43178b9e169c80484b6862b02940b5430f80924ab20a4c149189d018e0ca81970012018a184c3091c650b56187831505aa2764187824f00da457a18ac06d23260c3e2f88a108613334c8c681e085f30b042ac42f783d23712168c37d00290a8e151801484d70dcc135429b8a92150c3134153803a054c53542038c460fb20fec4af05f1076e09283a8836b2ab455c8c5314020e5c5eb4173892e13f20a7c14f129d01a6034890a82b324ec49c933b1209054e24f8a74829f06d44aa414b93e6102c4fa407d85a60032026c04d120900a62d0807d040500868ea854d0016428c6e7803d02b202d41ef814b00421f14319814f02a600a45c68b1903b605ca0a9c04919f900a605a800b00421f1414d81590052373c03691d502a5053e8ea800b02b202d4010829b0f8a01b4014827b029e07f46e781538092033c0a941fd809239720a7c0b500420a6c851803d05ee2efa010c0b5056e0064035800b1f2a475492a84b105a2056401482bd214600f46e7862f00da16440fe8f310042053a17bc14b0016153405a83df02b2428c01e8dcf05361f145e38b1b16f618cc1058bb903b70ba416884bc829702d4256837b0092052a0b9cb8904162dc20a5c0b5095a15348ea800b1f2a05cc0ac8029029601b2010c2bd004102d6035815900520af4851803d0016373c317806d23aa060437381db1e62053c2d780b483b71ba437186e702b200a40058dcf23aa3cc415e806d029e056c17484bd169e09ec59b415b969a09ec59a406b82b200a48ea81db02b60adc036869500d634a20a9c15317f1076e03680270c720c2417f855915a20c1c4a289b705c604f49c08aca8043076c010415985ee0562184c02900da0b0401382ff05862494171899725e229420acc5b30052002c6e7806d23aa15347988158860f25140268ad085ef0b94014800b1b9e475403682f70432055a17bc2bd245201b20abcc6904f62ff204cc17b0eaa1e8c2aa853107161d9c8ef857481132f0404d8088805302640058dcf214600f4317802903ae07ac0ab8e8b060e002c6e790a3007a18bc04c802903ae07ac0ab8f951d0a0bdc73b43078016373c851803d0c5e026401481d703d62f0c0abc30702ae2f7a183c00b1f2a0c1c0678c98860f086464a8c8b04320c060ec8c3a85ef076470942f3989e083464c42f180520cec0058dcf01320a2e60b8da1043235c2014c00b1b9e026401440b5816a0722010c2390516008216bc46307850b46178862f05ee0b5a04cc6e701320bcc16882f78dce12bc15b833311863cc417d42f385e20b5c31742f18dce173a16bc15b060a0b5c67440998962)) (q (ReplayFast.packedGroup 6 0x16400d80ab0606049405282b105920bb403d40ab857a01f41318261015606640238d75097102ae15e80590036130203dc2bd0546006c088807a812709840cc80470abe48fc3a6807d00b2013c00d8263012604640378fbb092e332c05583f10842107c64180a78232025c4ac80a7149624a4062893d0992070a055c74d074e06d40ac809718fe31e45bf8c7b0b820cc2049c2610332011c2af818100fa0164131849d026a11ec08a817700f638e42f1862521aa12b432a407d80b2098403e923f244209842af923f044e024a04ec1010bba278a049c01b075d01f602c801b062901be08c809280c3006c1f64059809e02742d485d100c2098c130809d030a088c2d4807d007e0b5411286230c42006c2a285470a920aec03782b3020a0bbc102811903f60824185847d00b206244ff406184c6098404e8185044616a403e803f05aa0a5411382250c46186c310801b0156143c28985450a8e152415d806f05660414177927f040a046405281fb04121a5c185847d00c24d5459481290fc502ae04e85a9009e174203ec61b0c42466c1e090f7047e01f42b181d105a9027604e80a500360984310922f06da0c6c060409f87e6052a04ec0a50c461884027801b04c6098401f82d5023202743f087d7061e027c72281cb061647440ed847c813f0c3c1ad874d019a0c6c2a4819908d600140ac81a9012e0c441ac89fe813b098408c8263014a006c9178093063901f601f823f1c7101ee24e807c809f006c75a826104c6006c02782d505fa01ec7f78a51124a025c266809d14a60b0c4cb813d1be5027649284d71a1e117c526813f132d01ee1308118807f00fc04e404f8882057a00dc26304c2002c036801500f6006c15e804f0552015415b809d048a081c2e2809e813b06b44f1405580f6009c1318092809f006c036805504c601ec0d6826300f6006c02782bd004e38e48978093858605da02ac26104c601ec4f1404f84c601ec13089e304c2002c7c586250c4201b401382630316013c116822b02d20152027c26100163e2c462801b80f601b4013826304c2013c049804d031637ac1308263004e01ec027804d0632050c0b48227016602fc116809309d6002c7ea812b025a02ac04e80bb0036163c16e401b80da062c15b86c9075a11b405283a5003502ae036818b0c461894052801a813b0984131800b009e3f54013812d063205a40b1812b00da01ec026818b017e02e4116809309d62cfc0c482dd0d561aa41c0404d809a27ea049c263009e050c130807b00164dfc3179217053e024c05880ab013a009c125807312824d6c49d40b18016065c2878195000a009c0d480b1044a05a2058c3190491024e1318261045208d4119802902da0b7423d828080ab0294049404f80da0984131807b009e015405b818b016202945ff809b8136025c49d40b793f2009c4fd806d0372360c4fa405584c602dc02a40bb86ea2a9a05bc00b002a123c15b4055809e098c01380b700aa05dc6ab8d35041e0294604405580da009c15b8177040a0b9402a80df1df21b9c06440b784c6002c13082dc813f0294698404f813e013a058c2630499027e1308263013e002c5ca8dc3004e05dc8a8409f801618bc9bf828105b9013e0058261004e098c0bb804e813b419c04e409382ee34c45ff8d3b044e031c650407b84c6024c04f807b00da062c1268d428123005411f828080f7029404f806d01260afc0c58deb04c6009c049806d0316027c18c8169044e08b405f807b056e050c05980b70d9242bc09580910b8a1bac1dd80b0816f077409d407b8b6604ea00dc09100f602ec109801b1b4d027e130809d0e9a18bc5ca845103e6024c0908a6b1e9e061a04ec263056d024e00e802704c2243400e82610496024c055935b1211024e00e826304c2009c69f81b8812336cc6fe81bf175901ee6148c19037e105a028cdbf0426309a014cbe3012632b401580290a5e0aa463582131c7900a60158051195a2f8c03d80290426381c11680c3196900a661a8c4103aa31ac3178b9518ea2fd4342822d0eee08bc5f28757005231ca03dc02b03b201465f18051042638fc0f08e3c80a32f8c6368c4103c20c7a015ccad17c6390c638817d1d5e01b415481e10a5e3adc1c5853100f63b1431791d503aa344470c805102f61d4c048877901de00aa03dceaf03c23adc298806d001618e403d8b9500c6053203dc38b1d5e01b40d581d51c32155403d85770c9a0a1203dc7bd0ef2026c28340659a2e387c65c8ed71bda1d2476a404184520b22012c2d901a20b448a2859104ca19bc6b680490c51008e052843100460094535809f08621edc1494039873e2c9c59583bf1651008e01c8023019a0b5a012cb5d004a01041558431013e1edc0544041804a00e695d82991a5612d42599233248900962188437004a010401c4043840e0712020c0470532042a012c023004a2d4c5a6804100da056c13e91d516d501065ac8025804a01040ea8223168e2d740368b950c5e084c0ab4041886210dc01c80470082002c0854041808200e40118431013e1edc0128b4916a247545928b5516b62c7c1e2827d14ba284c1c5817516ad010601c80230862027c3db8025055207945ed9239036500e60128039055207940bc854d0abd00e601182d6804b495c0118431013e1edc2378463004a01048ea86b316b2) (ReplayFast.packedGroup 6 0x316a00ec01d0115003e0368027003a00b4007813911fa02f40ef82cb028a207a016c06512890076036801d005a0234049804e814f078c5ca405d80da00ac07a80f30506017204fcd7302ba334203cc07903710276045806c8133002c07382df24f21c1a049c0f1027a3d4a032c06d004e0f3c0328948811b251401f8aca80ff01fc675408b85f22492032d2ff128101460a680510432019462b4061804201b4656802b00c101fe08f829080a3014443d403f803a01b40138307007e26da03ec96f003a2b2a03dc06d004e10b405780f880ef01b401381771aed01a600589ca80cf092c6cf806f05e63264641800b00da00847ca8c9d00d2019c645819d0a860b9464a8c6904fa31dc0f481d706022e0a037c2191dbe002c12580211dee01b41058e5505ca3a9413e8ec703d20632033c06d008e019a034c06d172a019e17282a080cb0194144827b1cc10196680827d19ed018607a828900bb2fc4676405180a2319c13d8c7480a30a241418c608057002c7ca802100da00ac0288bf1041a090c6448c97051232b40f48b8100a630e40db8099192601660f58f8a80a7075c0314051804200ac0058f9500da312c6268bef05060a2461f8cad03d2018c0f581d7011500ae036820b043200aa022cd2d008a086c028404f80da009c4d989b711de15ec0ef402b84ee394c0298cf1266a144c5ca8dd11ca2013c015827d1df638ea027cf951c9607a40278bbc80a709dc7ca8e4b05120a0c7218e3b03d22ef4031804f835607ac0eb81e31ca202647044045984e32341088c46808303b4099403fa36e2b4201bc0051c1900d6093803523aa1b9c06480350dce049c6f48000806b0adc018c339057a0bc419d804901b500be2d486eb0ba201242e382b6805327ec00e890c80470014133401b893a0b6c056400d88f611a48098ef9026900165898005001a05c46cb8028801b0034002801b04c6098401a8023254e0b52011c263000a006c006827700464dec112822702d1008e00d86210c363b7477080a5005d00361308263003600342a4854d0a8600140188022806b0fcc02640318e9a4214031930d006900a608a8165046242ba011cfd50a1e144c34b802300de3ad42a185490e9a13ac287812d025601740594005800a006c1318ce4800b029401b8029003600141648059048d001601b8029000a0034295801b0bf608a41138223006218842a280590616088c00d8eab0246014a018c15101aa07bc0638c37184606bc0184037801a0014027801b006d00a6002804f001a006c0148037853608a401b4029800a013c00d80a5006e00a431083ec806f47fc0b94029801a00141308263014a00a42a385450c3614ac00d822704461f5c093812b006e0ea40d8809f00c900a600d80410c4d0016022800d0036098c1308029000a029410180a5092e143c289869705ba108431184e50046233c0c9865700cd001601486250c46013c006850f0036098c130803f00c21d3446782d305aa018c6e18195000a06a4143809d00d2389476e81bf17160a0c5e240699db62f4c0df8e2280c31254356846f0aa2107c21084e50d22029416382c90572023417782ed097a13e40b5403f801a145c288850f0a9a074416a8093031601f2014c623001a006c014854d098100a620f84210c4a187431183f1009e011400685130a1e006c131826103e21a5c014803f05aa1e4408c80a500d2029c18880b8805313942878029044601840a8874d004602ac01e8077092e1f8a030c0b723621542014c029249201fc421404f808a003400d826304c20894119804f00f6018405d83f10c4a108420f80bf03e202c401f82d50f220464034830b017102ee006801b0176189a05fc54d26f502ee2a1937a816302940144061844a013c03d82630161013e0528225001a006c02786210a860b22027c22500360984027922f242e339a027c26304660894006801b009e152414781fd00c202c60bb800080c30984006854905a6011400d8263119e189c033812b0a01013e112801b245d0116006801b04c60984027850f0a26145c11b851104b20b3416e400d80c209840cc8197008a02c4006801b04c6011c05d874d02323ad4153828f006b3b7c74d8ee31da200d468e40bb8e422492033c74d07e210846658d5b00d2019c390894704b624ea033c11900ce17742b94067803a053c0a9806704dd01a608080bb003a04642ee8068817724144fc89f3140227d4923814681734d545558ab715860974565406181620184022c261247e02c400d937b044e088c041839d2026011405986251db232f40658bd4816f01141ce40b39dbe3b747688e2503b22f52058c0a504c60984006807b05ba09dc311861b0c42006c76e8ed91dc2320c017855f081100be641922f1bea089c111802f0a6632f45228e2480f7016403d40ab9c2a3ab49368bc90ece3aa2006c0ab001a006c1698eb48157006c13082d5032e4a9c03e4093803637d203ec26304c2068a029c01b0bf608a411382231d6232dc70a8053071e03fc2ce8ead0c423aba03dc01b1d69003600682bd04c2065c02c801b26f60034130826305aa065c00d8223014a01ea018cc37190200c463f407b82be007404b8c37184606bc4f1400d857a01ec24a80a500fa0614103800c80fb0af402c801b01260b2203dc2bd00b2006c03d822501264dea03dc2bd00fa))) (q (q (ReplayFast.packedGroup 6 0x7948ea82e1044e003c013816902ee04ba007c00d067a0ce4172825f0c5e0a32006c00f001a0c1400780210075003e002800d8092001c006806b0322003403582e500da003c19d8031021d003e041800d00d60b940368ef91981003600482e500da003406b8086801b0024172806d1bd2300c19d81f880130014004833b067246c414540098016001417f82e505c201b40048347033646c40288dd1261a18a411c80dc80130014172806d067a013c005800504be4c32002c007000a0024172800b002a0adc00692bb242e473c13486eb007a017c00780590262454480d8ddb048217b48fe400f809e01b2006c00505ca01b4008804f0022003400482b705d61bb426c91b10016003a008c00d0012001400880a700de35c2008c00b00120b94036806f052e078c16e400d801246c460b8005801600247ca82eb000a03ac6e88d2b056e1bb415a84d9024e0044188807d007e0032008c0090016001415b812705d634ac37684d9056a003e0758f95012e0036036808b1d7229ac0368027021a354c4af4005801a023c00580091f2a0bac17482e500da08141038011000a2c4c14b80670a92473c01785d11f1e003c27580731ef2410c05489588023003400580091f2a0ba417282e100da066c134845100de0a5c1138229058a3c24007400d80120b9403691b105410026172806d002e007a003c011001a001c0058c6300124abc009800d000e002c0088c6300124abc08982e5053a0adc9298d81067a0124514401385fe1b9c0058c6305ca008c6c08a288023002c00680110a9a001c0cb4011801a004435582d9000e002c00a801b0dce19a432e8025024e00dc0094025801a006c373800700220b640118c25001a006c373800700220b64011806d1bae3be4087401b80220b6415b4013804601b44c981548023009401c849d003615f400680070016001418680130352016c08b813504e20042009c02500360c34002800b001a001c8c18039005212742be8639002a004c08b81350082197c33780430381004e012801b001600340039183007200a40368cc1061a0014005800d000e460c24e857d0c720054020865f0cde040c083809500260702020c0eb00da009c189804b031e093c0c58dcb00ba2ea2012c039093a006c2be800d000e002c00a80271afe001415b866b0dd219a432e8257004a00446b68207063234ba01cc00b001a001c1d0821f0016003400383a1003601b4013811d024a3f5c67480a08053006c00580150439009600686e70cd6001c013849d1afe2f6c0058177026e038c90a80231849006e003806d0032008c4c99228801b002c006800705b21abc7c58fd90d1a01b40b7800b0d5e3e2c12a401781ee30ca006c2b70016001c0068f35141a0a7c17f9217261a019c0118056801b01b4006818b002e001c17f813304a2008c6ea400d802e003415e800705fe006c03c800b16c2001c17f8027005200540bf8073009a242c4c98ebc803701b416f811a802f002c00a849d2082001c00b85c50b8e08dc04882ad0c2e068417282df2485005e0058015091e005c036801b1396007c17282171ace0014100401b802e00140c84017800e01b4005829f242e018c9868067000a0a5a006c007093a002c0368fd90d5e4114346800d198a059a006c2ff00da002c09a8c0118060b9413a8017001a008c042807e800f127403682db000e006c3579045026a07b422e401b804a006c01c800b056e0bdc373803b814a064201cc01b000e0b6c036800b2266044c63180211981006e0128007004e00e400d8d752265006e003801b05b601d4154806d004e069201cc2db13a6067a012c0190037001c16d806d001645348a385910d1a006c17f833d004200949888e17145233ac1488d8104f609d4682401b803604248a3846f08e6001c013914d02ee16440058015056e050c37481c90dce1b8c25e85ab076e0102003c00704be00ec01c82b68077001c16d806d00163f64357868d03ce059a01cc00b004e19ac01c80e505ce042c023803b0df601148a3801900ca10b40304065807219ac00580e50216011c01d8045228e1bec01380ae80c30b6c0a18076808b1bec173800705b6009c897833d000a050c21680af00ed00e600386e90cd61b8c034800b0dce006c00a81c90c7203ac01385ad0df601140f385910032018427383b7097a10b401c810d14d602bc83540618df6009c21180d3108d011637d86e905b619ac24e86e300d219a4373801b001600540e480270d6a11bc239823d097a16bc1db80410846034c99a80448083009c11d400785b601840328041000e1a9c05a81fe800f002c16d86af0b2a005400d80650b1607dc4c88007228a01040138ef9085a02bc6db404180ca0184346800b1df6006c16d806d00ea01c402091450d5e07b4157807a808311cc237800b002a009c353866b0dd20724373810b01ca16ac314842d0081019616d8089024a0192044c089228a066a044c2db00c21a9c8ea81fe80c3451c030819a80cb196415b40618ec6127416d86b106d6002c50680071df2127416d86b100161b9c00d8015039202d41038a2880bb06ec6d44053804201b402882e500c1013e04f804f19ae09ec6bd404f84fa0a24667401d804e3d32007c06d003a003a015c00b1f2a0174015806103d2014c0278535042638bc7028e31176e0f143b3404f8112) (ReplayFast.packedGroup 3 0x3cc404c8063245608d401581eb00a5003e052800f0002009c0bb801d046a3f9a000c0a5000a4dcc0528011000a002c15b920b00023e549bf80230dce4aec0f186af08a2071c6ce807c80230014005920b00024dcc90b82650031003e002816080130024052800d800a019c74580d918bd00260058073000a0adc37380a502c23e548e792bb05c600f400483cf039e02040678182801300140b0800b00423e541298c5f039e445a002c009001a0c14002400d84e60032004c00d00da0b9400780050012028a007c2e105ca003400782270022004c036802702d205dc087401380da009c01a816901410046006862f03c6)) (q (ReplayFast.packedGroup 2 0x1b9c2268127013631da008c001004e05dc003800b001e01cc04e40098002009c0bb800b001e01cc003806d0116002400780fd00160004013817700e6001c94987711f8640144af400981fa0004007806d0582121c0198133004e05dc02a8008801f00040138177014a003c00586cf000a3f4422291031fce) (ReplayFast.packedGroup 1 0x180a50002001419e80490019001600080a5000a002c0138177000e003c03982b70012004401682e30276))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26141 : (runProg 6 (evenMask 217) (s26141,get4 s26141 0) p26141).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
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
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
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
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h27 h30 h64 h72 h76 h78 h87 h91 h93 h102 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s26141 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3883,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1042,Z5380,Z1042,Z1042⟩,⟨Z2057,(R Z6918 u16 16),Z2057,Z2057⟩,⟨Z2844,(R (R Z7485 u64 64) u128 128),Z2844,Z2844⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4505 u27 27) u91 91),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1316,(R (R Z5692 u27 27) u91 91),Z1316,Z1316⟩,⟨(R u43 Z2244 43),(R Z7006 u30 30),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2995,Z7678,Z2995,Z2995⟩⟩,⟨⟨(R u76 Z488 76),(R Z5072 u78 78),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1552 93),(R Z5830 u102 102),(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨(R Z2484 u128 128),Z7236,(R Z2484 u128 128),(R Z2484 u128 128)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5196 u27 27) u91 91),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1833,Z6727,Z1833,Z1833⟩,⟨Z2662,(R Z7356 u16 16),Z2662,Z2662⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4172 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R u22 Z1121 22) u30 30),(R (R Z5597 u27 27) u91 91),(R (R u22 Z1121 22) u30 30),(R (R u22 Z1121 22) u30 30)⟩,⟨Z2092,Z6936,Z2092,Z2092⟩,⟨Z2879,(R Z7534 u30 30),Z2879,Z2879⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z4574,(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨Z1345,(R Z5753 u102 102),Z1345,Z1345⟩,⟨(R u45 Z2300 45),(R Z7053 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3075 u64 64),Z7727,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u76 Z596 76),(R Z5124 u78 78),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1625,Z6034,Z1625,Z1625⟩,⟨(R u113 Z2517 113),Z7283,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3357⟩,⟨⟨(R Z960 u27 27),(R (R Z5253 u27 27) u91 91),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1880,(R Z6777 u16 16),Z1880,Z1880⟩,⟨(R u49 Z2694 49),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4240,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 Z1195 87),Z5645,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2178,Z6961,Z2178,Z2178⟩,⟨Z2953,Z7592,Z2953,Z2953⟩⟩,⟨⟨(R Z348 u72 72),Z4616,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1426,Z5770,Z1426,Z1426⟩,⟨(R u45 Z2330 45),Z7159,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u45 Z3119 45),Z7760,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u109 Z659 109),(R Z5152 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1673 u128 128),(R (R Z6346 u64 64) u128 128),(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨(R u113 Z2551 113),(R Z7305 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3462⟩,⟨⟨Z1000,(R Z5289 u102 102),Z1000,Z1000⟩,⟨Z1956,Z6825,Z1956,Z1956⟩,⟨(R u22 Z2754 22),Z7418,(R u22 Z2754 22),(R u22 Z2754 22)⟩,Z3800⟩⟩,⟨⟨⟨Z139,(R (R Z4476 u27 27) u91 91),Z139,Z139⟩,⟨(R u87 Z1234 87),(R (R Z5675 u27 27) u91 91),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u43 Z2225 43),Z6982,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2976,Z7641,Z2976,Z2976⟩⟩,⟨⟨(R u1 Z414 1),Z4708,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1494 93),(R Z5791 u102 102),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7192,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R (R Z7795 u30 30) u64 64) u128 128),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨Z753,(R (R Z5170 u78 78) u102 102),Z753,Z753⟩,⟨Z1772,Z6630,Z1772,Z1772⟩,⟨(R u113 Z2617 113),(R Z7330 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3560⟩,⟨⟨Z1025,Z5348,Z1025,Z1025⟩,⟨Z2032,(R (R Z6883 u64 64) u128 128),Z2032,Z2032⟩,⟨Z2815,(R Z7444 u30 30),Z2815,Z2815⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4124 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u22 Z1096 22),(R Z5394 u102 102),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2061,(R Z6922 u16 16),Z2061,Z2061⟩,⟨Z2852,Z7497,Z2852,Z2852⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4510 u27 27) u91 91),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1323,(R (R Z5696 u27 27) u91 91),Z1323,Z1323⟩,⟨(R u43 Z2250 43),Z7018,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2999,Z7683,Z2999,Z2999⟩⟩,⟨⟨(R u76 Z501 76),(R (R Z5080 u78 78) u102 102),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1582,Z5843,Z1582,Z1582⟩,⟨(R u49 Z2492 49),Z7244,(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R Z3261 u128 128)⟩,⟨⟨Z883,Z5237,Z883,Z883⟩,⟨Z1850,Z6751,Z1850,Z1850⟩,⟨Z2668,(R (R Z7363 u16 16) u30 30),Z2668,Z2668⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4180 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u87 Z1178 87),Z5611,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R (R Z2099 u72 72) u102 102),Z6941,(R (R Z2099 u72 72) u102 102),(R (R Z2099 u72 72) u102 102)⟩,⟨(R Z2888 u128 128),Z7567,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R (R (R (R Z299 u72 72) u78 78) u86 86) u102 102),Z4582,(R (R (R (R Z299 u72 72) u78 78) u86 86) u102 102),(R (R (R (R Z299 u72 72) u78 78) u86 86) u102 102)⟩,⟨Z1350,Z5757,Z1350,Z1350⟩,⟨(R u45 Z2311 45),(R Z7058 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3087,(R Z7734 u30 30),Z3087,Z3087⟩⟩,⟨⟨(R u76 Z606 76),(R (R (R (R Z5130 u27 27) u78 78) u91 91) u102 102),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z6078,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2521 113),(R (R Z7289 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3395⟩,⟨⟨(R Z986 u91 91),(R (R Z5257 u27 27) u91 91),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1886,Z6781,Z1886,Z1886⟩,⟨(R u113 Z2714 113),Z7399,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4266 u27 27) u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z1200 87),Z5652,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2202,Z6966,Z2202,Z2202⟩,⟨Z2960,(R (R (R Z7604 u30 30) u64 64) u128 128),Z2960,Z2960⟩⟩,⟨⟨(R u8 Z359 8),(R Z4640 u102 102),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1450,Z5775,Z1450,Z1450⟩,⟨(R u45 Z2334 45),(R Z7174 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7768 u64 64) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z5156 u78 78),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R Z1677 u128 128),(R Z6498 u30 30),(R Z1677 u128 128),(R Z1677 u128 128)⟩,⟨(R u113 Z2555 113),(R Z7309 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3488⟩,⟨⟨Z1004,Z5297,Z1004,Z1004⟩,⟨Z1965,(R Z6839 u30 30),Z1965,Z1965⟩,⟨(R Z2781 u102 102),Z7423,(R Z2781 u102 102),(R Z2781 u102 102)⟩,Z3823⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R (R Z4484 u27 27) u91 91) u102 102),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1254,(R (R (R Z5680 u27 27) u91 91) u102 102),Z1254,Z1254⟩,⟨(R u107 Z2229 107),(R (R Z6991 u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2983,Z7649,Z2983,Z2983⟩⟩,⟨⟨Z455,(R Z5057 u78 78),Z455,Z455⟩,⟨(R u93 Z1500 93),Z5798,(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7200,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3203,Z7833,Z3203,Z3203⟩⟩,⟨⟨Z774,(R Z5176 u78 78),Z774,Z774⟩,⟨(R Z1780 u102 102),Z6658,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2639,(R (R Z7334 u16 16) u30 30),Z2639,Z2639⟩,Z3614⟩,⟨⟨Z1029,(R (R Z5358 u27 27) u91 91),Z1029,Z1029⟩,⟨Z2044,(R (R Z6900 u64 64) u128 128),Z2044,Z2044⟩,⟨Z2821,Z7451,Z2821,Z2821⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4150 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u22 Z1102 22),(R (R Z5588 u27 27) u91 91),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u8 Z2065 8),(R Z6927 u16 16),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨(R Z2864 u64 64),Z7508,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u8 Z251 8),(R Z4557 u102 102),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1337,(R (R Z5700 u27 27) u91 91),Z1337,Z1337⟩,⟨(R u107 (R u76 Z2272 76) 107),(R (R Z7026 u64 64) u128 128),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨(R u107 Z3033 107),Z7691,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u43 Z530 43),(R Z5086 u78 78),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u93 Z1602 93),Z5857,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u113 Z2507 113),Z7253,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3318⟩,⟨⟨Z924,Z5244,Z924,Z924⟩,⟨Z1862,(R Z6764 u16 16),Z1862,Z1862⟩,⟨Z2672,(R (R Z7368 u16 16) u30 30),Z2672,Z2672⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4206 u27 27) u91 91),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u87 Z1182 87),Z5616,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6946,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u113 Z2921 113),Z7573,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u8 Z309 8),Z4586,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1354,(R Z5761 u102 102),Z1354,Z1354⟩,⟨(R u109 Z2317 109),(R Z7066 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3101 u128 128),(R Z7738 u30 30),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u76 Z613 76),(R (R (R Z5134 u27 27) u78 78) u91 91),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1653,(R Z6198 u30 30),Z1653,Z1653⟩,⟨(R u49 Z2525 49),(R Z7295 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3418⟩,⟨⟨Z992,Z5271,Z992,Z992⟩,⟨Z1890,Z6794,Z1890,Z1890⟩,⟨Z2731,Z7406,Z2731,Z2731⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4430,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u22 Z1214 22),(R (R Z5666 u27 27) u91 91),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2206,Z6971,Z2206,Z2206⟩,⟨Z2965,Z7623,Z2965,Z2965⟩⟩,⟨⟨(R u8 Z366 8),Z4673,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1454,Z5780,Z1454,Z1454⟩,⟨(R u45 Z2338 45),(R Z7178 u16 16),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7781 u30 30) u64 64) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z696 u30 30),(R Z5162 u78 78),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6534 u30 30),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2574,(R Z7318 u16 16),Z2574,Z2574⟩,Z3498⟩,⟨⟨Z1008,Z5308,Z1008,Z1008⟩,⟨Z1969,(R Z6851 u30 30),Z1969,Z1969⟩,⟨(R (R Z2785 u86 86) u102 102),Z7430,(R (R Z2785 u86 86) u102 102),(R (R Z2785 u86 86) u102 102)⟩,Z3830⟩⟩,⟨⟨⟨(R u76 Z181 76),(R (R Z4494 u27 27) u91 91),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u93 Z1286 93),(R (R (R Z5684 u27 27) u91 91) u102 102),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u107 Z2234 107),Z6997,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2987,(R Z7656 u30 30),Z2987,Z2987⟩⟩,⟨⟨Z476,(R Z5064 u78 78),Z476,Z476⟩,⟨(R u93 Z1513 93),Z5810,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R Z2457 u16 16),Z7223,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3207 u128 128),(R (R Z7839 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u76 Z810 76),(R Z5181 u78 78),(R u76 Z810 76),(R u76 Z810 76)⟩,⟨(R u43 Z1789 43),Z6714,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2649,(R (R (R Z7342 u16 16) u64 64) u128 128),Z2649,Z2649⟩,Z3618⟩,⟨⟨Z1033,(R (R Z5362 u27 27) u91 91),Z1033,Z1033⟩,⟨Z2049,Z6905,Z2049,Z2049⟩,⟨(R u87 Z2828 87),(R Z7457 u30 30),(R u87 Z2828 87),(R u87 Z2828 87)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4157 u78 78) u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u22 Z1111 22),(R (R Z5593 u27 27) u91 91),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨(R u8 Z2069 8),Z6932,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2869,Z7527,Z2869,Z2869⟩⟩,⟨⟨(R u8 Z262 8),Z4562,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1341,(R (R Z5704 u27 27) u91 91),Z1341,Z1341⟩,⟨(R u107 Z2276 107),(R (R Z7033 u64 64) u128 128),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3052,(R Z7703 u30 30),Z3052,Z3052⟩⟩,⟨⟨(R u107 Z551 107),(R Z5118 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u93 (R u87 Z1612 87) 93),Z5964,(R u93 (R u87 Z1612 87) 93),(R u93 (R u87 Z1612 87) 93)⟩,⟨(R u113 Z2511 113),(R Z7260 u30 30),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3326⟩,⟨⟨(R Z932 u86 86),(R (R Z5249 u27 27) u91 91),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1875,(R Z6769 u16 16),Z1875,Z1875⟩,⟨Z2676,(R (R (R Z7387 u16 16) u64 64) u128 128),Z2676,Z2676⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4220,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 Z1187 87),(R Z5630 u102 102),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2155,Z6955,Z2155,Z2155⟩,⟨Z2946,(R Z7579 u30 30),Z2946,Z2946⟩⟩,⟨⟨(R u87 Z343 87),(R Z4592 u102 102),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1358,(R Z5766 u102 102),Z1358,Z1358⟩,⟨(R u109 Z2326 109),(R Z7139 u30 30),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u45 Z3108 45),(R (R Z7753 u64 64) u128 128),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u76 Z617 76),(R Z5148 u78 78),(R u76 Z617 76),(R u76 Z617 76)⟩,⟨Z1662,(R (R Z6230 u64 64) u128 128),Z1662,Z1662⟩,⟨(R u49 Z2530 49),(R Z7300 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3455⟩,⟨⟨Z996,Z5275,Z996,Z996⟩,⟨(R u109 Z1931 109),Z6807,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2745,Z7412,Z2745,Z2745⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4451,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u8 Z1218 8),(R (R Z5670 u27 27) u91 91),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u43 Z2221 43),Z6977,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2971,Z7633,Z2971,Z2971⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4696,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u76 Z1458 76),Z5786,(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u109 Z2361 109),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R (R Z7786 u30 30) u64 64) u128 128),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z5166 u78 78) u102 102),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1754,(R Z6586 u30 30),Z1754,Z1754⟩,⟨(R u113 Z2602 113),(R (R Z7323 u16 16) u30 30),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3519⟩,⟨⟨Z1018,(R (R Z5340 u27 27) u91 91),Z1018,Z1018⟩,⟨Z2018,(R (R Z6868 u64 64) u128 128),Z2018,Z2018⟩,⟨Z2801,(R Z7435 u30 30),Z2801,Z2801⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4499 u27 27) u91 91),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1309,(R (R Z5688 u27 27) u91 91),Z1309,Z1309⟩,⟨(R u107 Z2239 107),(R Z7002 u30 30),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2991,Z7673,Z2991,Z2991⟩⟩,⟨⟨(R Z480 u12 12),(R Z5068 u78 78),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u93 Z1517 93),(R Z5820 u102 102),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨Z2476,Z7228,Z2476,Z2476⟩,Z3211⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5189 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1807,Z6719,Z1807,Z1807⟩,⟨Z2653,(R Z7349 u16 16),Z2653,Z2653⟩,Z3633⟩,⟨⟨Z1037,Z5376,Z1037,Z1037⟩,⟨(R u8 Z2053 8),Z6913,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2834,Z7475,Z2834,Z2834⟩,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3884,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1068 u23 23) u29 29),Z5381,(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨(R u8 Z2058 8),(R Z6919 u16 16),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2846,(R (R Z7488 u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4506 u27 27) u91 91),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1317,(R (R Z5693 u27 27) u91 91),Z1317,Z1317⟩,⟨(R u43 Z2245 43),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2996,Z7679,Z2996,Z2996⟩⟩,⟨⟨(R u76 Z489 76),(R (R (R Z5076 u27 27) u78 78) u91 91),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1558,(R Z5832 u102 102),Z1558,Z1558⟩,⟨(R Z2485 u128 128),(R (R Z7237 u64 64) u128 128),(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3237⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5198,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1837,(R (R Z6730 u64 64) u128 128),Z1837,Z1837⟩,⟨Z2663,(R Z7358 u16 16),Z2663,Z2663⟩,Z3653⟩⟩,⟨⟨⟨Z35,(R Z4173 u78 78),Z35,Z35⟩,⟨(R u87 Z1175 87),Z5608,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R Z2096 u102 102),(R Z6937 u30 30),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2882,(R Z7537 u30 30),Z2882,Z2882⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),Z4576,(R (R (R Z296 u72 72) u86 86) u102 102),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨Z1346,Z5754,Z1346,Z1346⟩,⟨(R u45 Z2301 45),(R Z7054 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3077 u64 64),Z7728,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u76 Z597 76),(R Z5125 u78 78),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1630,Z6058,Z1630,Z1630⟩,⟨(R u113 Z2518 113),Z7284,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3359⟩,⟨⟨(R (R Z962 u23 23) u27 27),(R (R Z5254 u27 27) u91 91),(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨Z1882,(R (R (R Z6778 u16 16) u64 64) u128 128),Z1882,Z1882⟩,⟨(R u113 Z2708 113),(R Z7395 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4246,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u87 Z1196 87),Z5646,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2180,(R Z6962 u30 30),Z2180,Z2180⟩,⟨Z2956,Z7593,Z2956,Z2956⟩⟩,⟨⟨(R u8 Z354 8),(R Z4628 u102 102),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1428,Z5771,Z1428,Z1428⟩,⟨(R u45 Z2331 45),(R (R Z7162 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 Z3134 109),Z7763,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5153 u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1674 u128 128),(R (R Z6348 u64 64) u128 128),(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u113 Z2552 113),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3464⟩,⟨⟨Z1001,(R Z5290 u102 102),Z1001,Z1001⟩,⟨Z1959,(R (R Z6828 u64 64) u128 128),Z1959,Z1959⟩,⟨Z2755,Z7419,Z2755,Z2755⟩,Z3816⟩⟩,⟨⟨⟨Z141,(R (R Z4478 u27 27) u91 91),Z141,Z141⟩,⟨(R u87 Z1236 87),(R (R Z5676 u27 27) u91 91),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u107 Z2226 107),(R Z6983 u30 30),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2978,(R (R Z7642 u64 64) u128 128),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z434 65),Z4716,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1495 93),(R Z5792 u102 102),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7193 u30 30),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3191,(R (R (R Z7796 u30 30) u64 64) u128 128),Z3191,Z3191⟩⟩,⟨⟨Z755,(R (R Z5171 u78 78) u102 102),Z755,Z755⟩,⟨Z1777,Z6638,Z1777,Z1777⟩,⟨Z2626,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2626,Z2626⟩,Z3581⟩,⟨⟨Z1026,(R (R Z5353 u27 27) u91 91),Z1026,Z1026⟩,⟨Z2038,(R Z6885 u16 16),Z2038,Z2038⟩,⟨(R u87 Z2817 87),Z7447,(R u87 Z2817 87),(R u87 Z2817 87)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4141 u27 27) u78 78) u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u22 Z1098 22),Z5403,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨(R u8 Z2062 8),(R (R Z6923 u16 16) u30 30),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2853,Z7502,Z2853,Z2853⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4511 u27 27) u91 91),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1327,(R (R Z5697 u27 27) u91 91),Z1327,Z1327⟩,⟨(R u107 Z2269 107),(R (R Z7021 u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u43 Z3005 43),(R (R Z7684 u64 64) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z510 u78 78),(R Z5082 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R (R Z1598 u23 23) u27 27) u29 29),Z5846,(R (R (R Z1598 u23 23) u27 27) u29 29),(R (R (R Z1598 u23 23) u27 27) u29 29)⟩,⟨(R u49 Z2496 49),Z7246,(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R Z3262 u128 128)⟩,⟨⟨(R u22 Z894 22),Z5238,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1853,(R Z6755 u30 30),Z1853,Z1853⟩,⟨Z2669,(R (R Z7364 u16 16) u30 30),Z2669,Z2669⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4184 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u87 Z1179 87),Z5613,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R Z2100 u72 72),Z6942,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2889,Z7568,Z2889,Z2889⟩⟩,⟨⟨Z300,Z4583,Z300,Z300⟩,⟨Z1351,Z5758,Z1351,Z1351⟩,⟨(R u109 Z2314 109),(R (R Z7059 u16 16) u30 30),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3093,(R Z7735 u30 30),Z3093,Z3093⟩⟩,⟨⟨(R u76 Z608 76),(R (R (R Z5131 u27 27) u78 78) u91 91),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R (R Z1650 u16 16) u64 64),Z6086,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨Z2522,(R (R Z7292 u64 64) u128 128),Z2522,Z2522⟩,Z3399⟩,⟨⟨Z989,Z5268,Z989,Z989⟩,⟨Z1887,(R Z6784 u30 30),Z1887,Z1887⟩,⟨(R u113 Z2718 113),Z7401,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4422 u27 27) u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1201,(R (R Z5663 u27 27) u91 91),Z1201,Z1201⟩,⟨Z2203,Z6967,Z2203,Z2203⟩,⟨Z2961,Z7614,Z2961,Z2961⟩⟩,⟨⟨(R u8 Z360 8),(R Z4644 u102 102),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u76 Z1451 76),Z5776,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u45 Z2335 45),(R Z7175 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 Z3143 109),(R Z7769 u30 30),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z5157 u78 78) u102 102),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6506,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2556 113),(R Z7310 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3489⟩,⟨⟨Z1005,Z5300,Z1005,Z1005⟩,⟨Z1966,Z6844,Z1966,Z1966⟩,⟨(R Z2782 u86 86),Z7424,(R Z2782 u86 86),(R Z2782 u86 86)⟩,Z3825⟩⟩,⟨⟨⟨(R u76 Z175 76),(R (R Z4488 u27 27) u91 91),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R (R Z1275 u27 27) u29 29),(R (R (R Z5681 u27 27) u91 91) u102 102),(R (R Z1275 u27 27) u29 29),(R (R Z1275 u27 27) u29 29)⟩,⟨(R u107 Z2230 107),(R Z6992 u30 30),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2984,Z7650,Z2984,Z2984⟩⟩,⟨⟨Z459,(R Z5060 u78 78),Z459,Z459⟩,⟨(R u93 Z1501 93),Z5801,(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7201 u64 64) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3204,Z7834,Z3204,Z3204⟩⟩,⟨⟨Z775,(R Z5177 u78 78),Z775,Z775⟩,⟨Z1781,Z6694,Z1781,Z1781⟩,⟨Z2645,(R Z7336 u16 16),Z2645,Z2645⟩,Z3615⟩,⟨⟨Z1030,(R (R Z5359 u27 27) u91 91),Z1030,Z1030⟩,⟨Z2046,(R Z6901 u16 16),Z2046,Z2046⟩,⟨(R u87 Z2822 87),(R (R Z7452 u64 64) u128 128),(R u87 Z2822 87),(R u87 Z2822 87)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4152 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u22 Z1105 22),(R (R (R Z5590 u27 27) u91 91) u102 102),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z2066,(R Z6928 u16 16),Z2066,Z2066⟩,⟨(R Z2865 u64 64),(R (R Z7511 u64 64) u128 128),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z256,(R Z4558 u102 102),Z256,Z256⟩,⟨Z1338,(R (R Z5701 u27 27) u91 91),Z1338,Z1338⟩,⟨(R u107 Z2273 107),Z7027,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u107 Z3037 107),Z7693,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R Z5087 u78 78),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R u87 Z1606 87),Z5858,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u113 Z2508 113),Z7255,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3319⟩,⟨⟨Z929,Z5245,Z929,Z929⟩,⟨Z1863,(R Z6765 u16 16),Z1863,Z1863⟩,⟨Z2673,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z2673,Z2673⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4208 u27 27) u91 91),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 Z1183 87),(R Z5617 u102 102),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6947,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2924 113),Z7574,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u87 Z340 87),Z4587,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1355,(R Z5763 u102 102),Z1355,Z1355⟩,⟨(R u109 Z2323 109),(R Z7073 u30 30),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3102,(R Z7739 u30 30),Z3102,Z3102⟩⟩,⟨⟨(R u76 Z614 76),(R (R (R Z5135 u27 27) u78 78) u91 91),(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1654,Z6206,Z1654,Z1654⟩,⟨(R u49 Z2526 49),(R Z7296 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3451⟩,⟨⟨Z993,Z5272,Z993,Z993⟩,⟨(R u45 Z1892 45),(R Z6797 u30 30),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2734,Z7407,Z2734,Z2734⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4431,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u22 (R u8 Z1215 8) 22),(R (R Z5667 u27 27) u91 91),(R u22 (R u8 Z1215 8) 22),(R u22 (R u8 Z1215 8) 22)⟩,⟨(R u43 Z2212 43),Z6972,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2966,Z7628,Z2966,Z2966⟩⟩,⟨⟨(R u8 Z369 8),Z4675,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u76 Z1455 76),Z5783,(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u45 Z2339 45),(R (R Z7179 u16 16) u30 30),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7783 u30 30),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z5163 u78 78),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6554,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2576 49),(R Z7320 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3500⟩,⟨⟨Z1009,Z5310,Z1009,Z1009⟩,⟨Z1996,(R Z6854 u30 30),Z1996,Z1996⟩,⟨(R (R Z2786 u86 86) u102 102),Z7432,(R (R Z2786 u86 86) u102 102),(R (R Z2786 u86 86) u102 102)⟩,Z3831⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z4496 u27 27) u91 91),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u93 Z1287 93),(R (R (R Z5685 u27 27) u91 91) u102 102),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u107 Z2236 107),Z6998,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2988,(R (R (R Z7659 u30 30) u64 64) u128 128),Z2988,Z2988⟩⟩,⟨⟨Z477,(R (R Z5065 u78 78) u102 102),Z477,Z477⟩,⟨(R u93 Z1514 93),Z5816,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7225,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3208 u128 128),(R (R Z7841 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z813,(R Z5182 u78 78),Z813,Z813⟩,⟨(R u43 Z1792 43),(R Z6715 u16 16),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2650,(R Z7343 u16 16),Z2650,Z2650⟩,Z3619⟩,⟨⟨Z1034,Z5373,Z1034,Z1034⟩,⟨Z2050,Z6906,Z2050,Z2050⟩,⟨Z2830,(R Z7459 u30 30),Z2830,Z2830⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4160 u78 78) u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u22 Z1114 22),(R (R Z5594 u27 27) u91 91),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2080,Z6933,Z2080,Z2080⟩,⟨Z2870,(R (R Z7530 u64 64) u128 128),Z2870,Z2870⟩⟩,⟨⟨(R u22 (R u8 Z263 8) 22),Z4566,(R u22 (R u8 Z263 8) 22),(R u22 (R u8 Z263 8) 22)⟩,⟨Z1342,(R (R Z5705 u27 27) u91 91),Z1342,Z1342⟩,⟨(R u107 (R u76 Z2277 76) 107),(R (R Z7035 u64 64) u128 128),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨Z3067,(R (R (R Z7704 u30 30) u64 64) u128 128),Z3067,Z3067⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z5119 u78 78) u102 102),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u93 (R u87 Z1613 87) 93),Z5988,(R u93 (R u87 Z1613 87) 93),(R u93 (R u87 Z1613 87) 93)⟩,⟨(R u113 Z2513 113),(R Z7263 u30 30),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3327⟩,⟨⟨Z933,(R (R (R Z5250 u27 27) u91 91) u102 102),Z933,Z933⟩,⟨Z1876,(R (R Z6770 u16 16) u30 30),Z1876,Z1876⟩,⟨Z2677,(R Z7388 u16 16),Z2677,Z2677⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4224 u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 Z1188 87),Z5633,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2175,(R (R Z6958 u64 64) u128 128),Z2175,Z2175⟩,⟨Z2947,Z7584,Z2947,Z2947⟩⟩,⟨⟨Z344,Z4600,Z344,Z344⟩,⟨Z1359,(R Z5767 u102 102),Z1359,Z1359⟩,⟨(R u109 Z2327 109),(R Z7141 u30 30),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u45 Z3111 45),Z7757,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z618,(R (R Z5149 u78 78) u102 102),Z618,Z618⟩,⟨Z1663,(R (R Z6258 u16 16) u30 30),Z1663,Z1663⟩,⟨(R u49 Z2532 49),(R Z7301 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3456⟩,⟨⟨Z997,Z5276,Z997,Z997⟩,⟨(R Z1939 u102 102),Z6808,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2748,Z7413,Z2748,Z2748⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4460,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1219,(R (R Z5671 u27 27) u91 91),Z1219,Z1219⟩,⟨(R u43 Z2222 43),Z6978,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2972,Z7638,Z2972,Z2972⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z4701,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R u76 Z1459 76),Z5787,(R u76 Z1459 76),(R u76 Z1459 76)⟩,⟨(R (R Z2381 u78 78) u102 102),Z7189,(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7789 u30 30),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z5167 u78 78) u102 102),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1755,(R Z6594 u30 30),Z1755,Z1755⟩,⟨(R u113 Z2603 113),(R Z7325 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3528⟩,⟨⟨Z1019,Z5342,Z1019,Z1019⟩,⟨Z2020,Z6869,Z2020,Z2020⟩,⟨Z2804,Z7440,Z2804,Z2804⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4500 u27 27) u91 91),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1310,(R (R Z5689 u27 27) u91 91),Z1310,Z1310⟩,⟨(R u107 Z2240 107),(R Z7003 u30 30),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2992,Z7674,Z2992,Z2992⟩⟩,⟨⟨(R Z481 u12 12),(R Z5069 u78 78),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u93 Z1518 93),(R Z5822 u102 102),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨Z2479,Z7233,Z2479,Z2479⟩,(R Z3232 u64 64)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5190 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1815 107),Z6720,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2654,(R Z7351 u16 16),Z2654,Z2654⟩,Z3637⟩,⟨⟨Z1038,Z5377,Z1038,Z1038⟩,⟨Z2054,Z6915,Z2054,Z2054⟩,⟨Z2840,(R (R Z7478 u64 64) u128 128),Z2840,Z2840⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3885,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 (R u87 Z1082 87) 93),Z5384,(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨(R u8 Z2059 8),(R Z6920 u16 16),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2847,Z7489,Z2847,Z2847⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4508 u27 27) u91 91),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1321,(R (R Z5694 u27 27) u91 91),Z1321,Z1321⟩,⟨(R u43 Z2247 43),(R (R Z7015 u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2997,(R (R Z7681 u64 64) u128 128),Z2997,Z2997⟩⟩,⟨⟨(R u76 Z499 76),(R Z5078 u78 78),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R (R Z1571 u78 78) u86 86),(R Z5834 u102 102),(R (R Z1571 u78 78) u86 86),(R (R Z1571 u78 78) u86 86)⟩,⟨(R Z2486 u128 128),Z7238,(R Z2486 u128 128),(R Z2486 u128 128)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5207,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1840,(R Z6732 u16 16),Z1840,Z1840⟩,⟨Z2665,(R Z7360 u16 16),Z2665,Z2665⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4175 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u87 Z1176 87),(R Z5609 u102 102),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R (R Z2097 u72 72) u102 102),Z6939,(R (R Z2097 u72 72) u102 102),(R (R Z2097 u72 72) u102 102)⟩,⟨Z2885,(R (R (R Z7538 u30 30) u64 64) u128 128),Z2885,Z2885⟩⟩,⟨⟨(R (R (R (R Z297 u72 72) u78 78) u86 86) u102 102),Z4580,(R (R (R (R Z297 u72 72) u78 78) u86 86) u102 102),(R (R (R (R Z297 u72 72) u78 78) u86 86) u102 102)⟩,⟨Z1347,Z5755,Z1347,Z1347⟩,⟨(R u45 Z2309 45),(R Z7055 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3078 u64 64),(R (R Z7729 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u76 Z602 76),(R (R (R Z5128 u27 27) u78 78) u91 91),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R (R Z1647 u30 30) u64 64),(R Z6066 u30 30),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u113 Z2519 113),Z7287,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3392⟩,⟨⟨(R u87 Z968 87),(R (R Z5255 u27 27) u91 91),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1884,Z6779,Z1884,Z1884⟩,⟨(R u113 Z2712 113),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4248,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u87 Z1198 87),Z5647,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2195,Z6964,Z2195,Z2195⟩,⟨Z2958,(R Z7599 u30 30),Z2958,Z2958⟩⟩,⟨⟨(R u8 Z356 8),(R Z4632 u102 102),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1431,Z5772,Z1431,Z1431⟩,⟨(R u45 Z2332 45),(R (R Z7171 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 Z3137 109),Z7764,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5154 u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1675 u128 128),(R Z6366 u30 30),(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u113 Z2553 113),(R Z7307 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3465⟩,⟨⟨Z1002,(R Z5291 u102 102),Z1002,Z1002⟩,⟨Z1962,(R Z6830 u30 30),Z1962,Z1962⟩,⟨Z2762,Z7421,Z2762,Z2762⟩,Z3818⟩⟩,⟨⟨⟨Z151,(R (R Z4480 u27 27) u91 91),Z151,Z151⟩,⟨Z1245,(R (R Z5678 u27 27) u91 91),Z1245,Z1245⟩,⟨(R u107 Z2227 107),Z6988,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2979,Z7647,Z2979,Z2979⟩⟩,⟨⟨(R u65 Z437 65),Z4724,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u93 Z1497 93),(R Z5795 u102 102),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7195,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3193,(R (R Z7822 u64 64) u128 128),Z3193,Z3193⟩⟩,⟨⟨Z772,(R Z5172 u78 78),Z772,Z772⟩,⟨(R Z1778 u102 102),Z6646,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2628,(R Z7332 u16 16),Z2628,Z2628⟩,Z3609⟩,⟨⟨Z1027,(R (R (R Z5355 u27 27) u91 91) u102 102),Z1027,Z1027⟩,⟨Z2041,Z6891,Z2041,Z2041⟩,⟨Z2818,Z7448,Z2818,Z2818⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4142 u27 27) u78 78) u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u22 Z1099 22),Z5404,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z2063,(R Z6925 u16 16),Z2063,Z2063⟩,⟨Z2856,(R Z7503 u30 30),Z2856,Z2856⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4512 u27 27) u91 91),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1334,(R (R Z5698 u27 27) u91 91),Z1334,Z1334⟩,⟨(R u107 Z2270 107),Z7023,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u107 Z3028 107),(R (R Z7687 u64 64) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z512,(R Z5083 u78 78),Z512,Z512⟩,⟨(R u93 (R u87 Z1600 87) 93),Z5850,(R u93 (R u87 Z1600 87) 93),(R u93 (R u87 Z1600 87) 93)⟩,⟨(R u49 Z2505 49),(R (R Z7247 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3263⟩,⟨⟨Z907,Z5241,Z907,Z907⟩,⟨Z1858,Z6760,Z1858,Z1858⟩,⟨Z2670,(R (R Z7365 u16 16) u30 30),Z2670,Z2670⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4192,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u87 Z1180 87),Z5614,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R (R Z2101 u72 72) u102 102),Z6944,(R (R Z2101 u72 72) u102 102),(R (R Z2101 u72 72) u102 102)⟩,⟨(R Z2891 u128 128),(R Z7569 u30 30),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u8 Z302 8),Z4584,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1352,Z5759,Z1352,Z1352⟩,⟨(R u109 Z2315 109),(R Z7062 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3099 u128 128),(R Z7736 u30 30),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u76 Z610 76),(R (R (R Z5132 u27 27) u78 78) u91 91),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z6094,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2523 49),(R Z7293 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3412⟩,⟨⟨Z990,(R Z5269 u102 102),Z990,Z990⟩,⟨Z1888,Z6789,Z1888,Z1888⟩,⟨(R u113 Z2719 113),(R Z7402 u30 30),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3762⟩⟩,⟨⟨⟨Z87,(R (R Z4424 u27 27) u91 91),Z87,Z87⟩,⟨(R u22 Z1212 22),(R (R (R Z5664 u27 27) u91 91) u102 102),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2204,Z6969,Z2204,Z2204⟩,⟨Z2962,(R (R Z7617 u64 64) u128 128),Z2962,Z2962⟩⟩,⟨⟨(R u8 Z363 8),(R Z4646 u102 102),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1452,Z5777,Z1452,Z1452⟩,⟨(R u45 Z2336 45),(R Z7176 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u109 Z3145 109),(R Z7771 u30 30),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z5158 u78 78),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6518,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2557 113),(R (R Z7311 u16 16) u30 30),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3491⟩,⟨⟨Z1006,Z5301,Z1006,Z1006⟩,⟨Z1967,(R (R Z6847 u64 64) u128 128),Z1967,Z1967⟩,⟨(R (R Z2783 u86 86) u102 102),(R Z7425 u30 30),(R (R Z2783 u86 86) u102 102),(R (R Z2783 u86 86) u102 102)⟩,Z3826⟩⟩,⟨⟨⟨(R u76 Z176 76),(R (R Z4490 u27 27) u91 91),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R Z1278 u27 27),(R (R (R Z5682 u27 27) u91 91) u102 102),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u107 Z2232 107),Z6994,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2985,(R (R Z7651 u64 64) u128 128),Z2985,Z2985⟩⟩,⟨⟨Z466,(R (R (R Z5061 u27 27) u78 78) u91 91),Z466,Z466⟩,⟨(R u93 Z1509 93),Z5802,(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨Z2435,Z7215,Z2435,Z2435⟩,⟨(R Z3205 u128 128),(R (R Z7836 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z776,(R Z5179 u78 78),Z776,Z776⟩,⟨(R Z1782 u102 102),(R (R Z6698 u64 64) u128 128),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2646,(R Z7339 u16 16),Z2646,Z2646⟩,Z3616⟩,⟨⟨Z1031,(R (R Z5360 u27 27) u91 91),Z1031,Z1031⟩,⟨Z2047,Z6902,Z2047,Z2047⟩,⟨(R u87 Z2823 87),(R Z7455 u30 30),(R u87 Z2823 87),(R u87 Z2823 87)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4154 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u22 Z1107 22),(R (R Z5591 u27 27) u91 91),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨(R u8 Z2067 8),(R Z6930 u16 16),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R Z2866 u64 64),(R Z7522 u30 30),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u8 Z258 8),(R Z4559 u102 102),(R u8 Z258 8),(R u8 Z258 8)⟩,⟨Z1339,(R (R Z5702 u27 27) u91 91),Z1339,Z1339⟩,⟨(R u107 Z2274 107),(R (R Z7030 u64 64) u128 128),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u107 Z3042 107),Z7695,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(R (R (R Z5115 u27 27) u78 78) u91 91),(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨(R u87 Z1607 87),Z5869,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u113 Z2509 113),(R (R Z7256 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3322⟩,⟨⟨(R Z930 u86 86),Z5246,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1866,(R Z6766 u16 16),Z1866,Z1866⟩,⟨Z2674,(R Z7379 u16 16),Z2674,Z2674⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4214,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 Z1184 87),Z5624,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6949,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2928 113),Z7576,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z341,Z4588,Z341,Z341⟩,⟨Z1356,(R Z5764 u102 102),Z1356,Z1356⟩,⟨(R u109 Z2324 109),Z7097,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3103 u128 128),(R (R (R Z7740 u30 30) u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u76 Z615 76),(R (R (R Z5136 u27 27) u78 78) u91 91),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1656,Z6218,Z1656,Z1656⟩,⟨(R u49 Z2527 49),(R Z7297 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3452⟩,⟨⟨Z994,Z5273,Z994,Z994⟩,⟨(R u45 Z1899 45),(R (R Z6805 u64 64) u128 128),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2737,(R (R Z7410 u64 64) u128 128),Z2737,Z2737⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4448,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u22 Z1216 22),(R (R Z5668 u27 27) u91 91),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R u43 Z2213 43),(R Z6973 u30 30),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2968,(R (R Z7629 u64 64) u128 128),Z2968,Z2968⟩⟩,⟨⟨(R u8 Z372 8),Z4684,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u76 Z1456 76),Z5784,(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u109 Z2356 109),(R Z7184 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3158,(R Z7784 u30 30),Z3158,Z3158⟩⟩,⟨⟨Z724,(R Z5164 u78 78),Z724,Z724⟩,⟨Z1731,(R Z6574 u30 30),Z1731,Z1731⟩,⟨(R u49 Z2579 49),(R Z7321 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3506⟩,⟨⟨Z1016,Z5311,Z1016,Z1016⟩,⟨Z2006,(R (R (R Z6855 u30 30) u64 64) u128 128),Z2006,Z2006⟩,⟨Z2787,(R (R Z7433 u64 64) u128 128),Z2787,Z2787⟩,Z3843⟩⟩,⟨⟨⟨(R u76 Z187 76),(R (R Z4497 u27 27) u91 91),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R Z1304 u91 91),(R (R (R Z5686 u27 27) u91 91) u102 102),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u107 Z2237 107),Z6999,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2989,Z7669,Z2989,Z2989⟩⟩,⟨⟨Z478,(R Z5066 u78 78),Z478,Z478⟩,⟨(R u93 Z1515 93),(R Z5818 u102 102),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7226 u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3209,Z7843,Z3209,Z3209⟩⟩,⟨⟨(R u76 Z822 76),(R Z5187 u78 78),(R u76 Z822 76),(R u76 Z822 76)⟩,⟨(R u43 Z1793 43),Z6716,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨Z2651,(R (R Z7344 u16 16) u30 30),Z2651,Z2651⟩,Z3620⟩,⟨⟨Z1035,(R Z5374 u102 102),Z1035,Z1035⟩,⟨Z2051,Z6907,Z2051,Z2051⟩,⟨(R u87 Z2831 87),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u87 Z2831 87),(R u87 Z2831 87)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4166 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u22 Z1118 22),(R (R Z5595 u27 27) u91 91),(R u22 Z1118 22),(R u22 Z1118 22)⟩,⟨Z2081,Z6934,Z2081,Z2081⟩,⟨Z2876,(R Z7531 u30 30),Z2876,Z2876⟩⟩,⟨⟨(R u22 Z267 22),Z4568,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1343,(R (R Z5706 u27 27) u91 91),Z1343,Z1343⟩,⟨(R u107 (R u76 Z2278 76) 107),(R (R Z7036 u64 64) u128 128),(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨(R Z3073 u64 64),Z7723,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u76 Z593 76),(R Z5120 u78 78),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1614 93),Z5990,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u113 Z2515 113),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3351⟩,⟨⟨(R Z934 u86 86),(R (R Z5251 u27 27) u91 91),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1877,(R Z6774 u16 16),Z1877,Z1877⟩,⟨(R u49 Z2682 49),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4232,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 Z1190 87),Z5639,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2176,Z6959,Z2176,Z2176⟩,⟨Z2949,(R Z7588 u30 30),Z2949,Z2949⟩⟩,⟨⟨(R u87 Z345 87),Z4608,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1413,Z5768,Z1413,Z1413⟩,⟨(R u109 Z2328 109),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 Z3113 45),(R (R Z7758 u64 64) u128 128),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u45 Z622 45),(R Z5150 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1665,(R (R (R Z6292 u16 16) u64 64) u128 128),Z1665,Z1665⟩,⟨(R u113 Z2549 113),(R Z7303 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3458⟩,⟨⟨Z998,Z5284,Z998,Z998⟩,⟨Z1949,Z6814,Z1949,Z1949⟩,⟨(R u22 Z2749 22),(R Z7414 u30 30),(R u22 Z2749 22),(R u22 Z2749 22)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4464,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u8 Z1221 8),(R (R (R Z5672 u27 27) u91 91) u102 102),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u43 Z2223 43),Z6980,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2973,Z7639,Z2973,Z2973⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4703,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R Z1461 u91 91),Z5788,(R Z1461 u91 91),(R Z1461 u91 91)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7190,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R (R Z7790 u30 30) u64 64) u128 128),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z5168 u78 78) u102 102),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1756,(R (R (R Z6598 u30 30) u64 64) u128 128),Z1756,Z1756⟩,⟨(R u113 Z2604 113),(R Z7327 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3531⟩,⟨⟨Z1020,Z5343,Z1020,Z1020⟩,⟨Z2021,(R (R Z6873 u64 64) u128 128),Z2021,Z2021⟩,⟨Z2808,Z7442,Z2808,Z2808⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4502 u27 27) u91 91),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1311,(R (R Z5690 u27 27) u91 91),Z1311,Z1311⟩,⟨(R u107 Z2241 107),(R Z7004 u30 30),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2993,Z7675,Z2993,Z2993⟩⟩,⟨⟨(R Z483 u12 12),(R Z5070 u78 78),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1546 93),(R Z5825 u102 102),(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨(R Z2482 u128 128),Z7234,(R Z2482 u128 128),(R Z2482 u128 128)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5192 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1819 107),Z6721,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2659,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2659,Z2659⟩,Z3639⟩,⟨⟨Z1040,Z5378,Z1040,Z1040⟩,⟨Z2055,(R (R Z6916 u64 64) u128 128),Z2055,Z2055⟩,⟨Z2841,Z7479,Z2841,Z2841⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3886,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 (R u87 Z1083 87) 93),Z5387,(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨Z2060,(R Z6921 u16 16),Z2060,Z2060⟩,⟨Z2850,Z7491,Z2850,Z2850⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z4509 u27 27) u91 91),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1322,(R (R Z5695 u27 27) u91 91),Z1322,Z1322⟩,⟨(R u43 Z2248 43),Z7016,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2998,Z7682,Z2998,Z2998⟩⟩,⟨⟨(R u76 Z500 76),(R Z5079 u78 78),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1572,(R Z5837 u102 102),Z1572,Z1572⟩,⟨(R u49 Z2490 49),(R Z7239 u30 30),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5235 u27 27) u91 91),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1849,(R Z6748 u16 16),Z1849,Z1849⟩,⟨Z2666,(R (R (R Z7361 u16 16) u64 64) u128 128),Z2666,Z2666⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4176 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u87 Z1177 87),Z5610,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R (R Z2098 u72 72) u102 102),Z6940,(R (R Z2098 u72 72) u102 102),(R (R Z2098 u72 72) u102 102)⟩,⟨(R Z2887 u128 128),Z7552,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),Z4581,(R (R (R Z298 u78 78) u86 86) u102 102),(R (R (R Z298 u78 78) u86 86) u102 102)⟩,⟨Z1348,Z5756,Z1348,Z1348⟩,⟨(R u45 Z2310 45),(R Z7056 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3080,(R (R Z7732 u64 64) u128 128),Z3080,Z3080⟩⟩,⟨⟨(R u76 Z603 76),(R (R (R Z5129 u27 27) u78 78) u91 91),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z6074,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2520 113),Z7288,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3393⟩,⟨⟨(R u87 Z969 87),(R (R Z5256 u27 27) u91 91),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1885,Z6780,Z1885,Z1885⟩,⟨(R u113 Z2713 113),Z7398,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4252,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z1199 87),Z5648,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2201,Z6965,Z2201,Z2201⟩,⟨Z2959,(R Z7601 u30 30),Z2959,Z2959⟩⟩,⟨⟨(R u8 Z357 8),(R Z4636 u102 102),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R (R Z1437 u12 12) u27 27),Z5773,(R (R Z1437 u12 12) u27 27),(R (R Z1437 u12 12) u27 27)⟩,⟨(R u45 Z2333 45),(R Z7173 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u109 Z3139 109),(R (R Z7765 u64 64) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5155 u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1676 u128 128),(R (R Z6446 u64 64) u128 128),(R Z1676 u128 128),(R Z1676 u128 128)⟩,⟨(R u113 Z2554 113),(R Z7308 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3467⟩,⟨⟨Z1003,Z5295,Z1003,Z1003⟩,⟨Z1964,Z6835,Z1964,Z1964⟩,⟨Z2771,(R (R Z7422 u64 64) u128 128),Z2771,Z2771⟩,Z3821⟩⟩,⟨⟨⟨(R u8 Z160 8),(R (R (R Z4482 u27 27) u91 91) u102 102),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R (R Z1253 u72 72) u86 86),(R (R Z5679 u27 27) u91 91),(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨(R u107 Z2228 107),Z6990,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2982,Z7648,Z2982,Z2982⟩⟩,⟨⟨(R u65 Z440 65),Z4732,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1498 93),Z5797,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7198,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3202,(R (R Z7826 u64 64) u128 128),Z3202,Z3202⟩⟩,⟨⟨Z773,(R Z5174 u78 78),Z773,Z773⟩,⟨(R Z1779 u102 102),(R (R Z6650 u64 64) u128 128),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨Z2633,(R Z7333 u16 16),Z2633,Z2633⟩,Z3613⟩,⟨⟨Z1028,(R (R Z5357 u27 27) u91 91),Z1028,Z1028⟩,⟨Z2043,(R Z6892 u30 30),Z2043,Z2043⟩,⟨(R u87 Z2820 87),Z7449,(R u87 Z2820 87),(R u87 Z2820 87)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4144 u27 27) u78 78) u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u22 Z1101 22),Z5417,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R u8 Z2064 8),(R Z6926 u16 16),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2859,Z7507,Z2859,Z2859⟩⟩,⟨⟨Z247,Z4556,Z247,Z247⟩,⟨Z1335,(R (R Z5699 u27 27) u91 91),Z1335,Z1335⟩,⟨(R u107 Z2271 107),Z7024,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u107 Z3031 107),(R Z7688 u30 30),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u43 Z525 43),(R Z5085 u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u93 Z1601 93),Z5852,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u113 Z2506 113),(R Z7248 u30 30),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3317⟩,⟨⟨Z923,Z5243,Z923,Z923⟩,⟨Z1859,(R (R Z6763 u64 64) u128 128),Z1859,Z1859⟩,⟨Z2671,(R (R Z7366 u16 16) u30 30),Z2671,Z2671⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4204,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u87 Z1181 87),Z5615,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6945 u64 64) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u49 Z2902 49),Z7571,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u8 Z305 8),Z4585,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1353,Z5760,Z1353,Z1353⟩,⟨(R u109 Z2316 109),(R Z7065 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3100 u128 128),(R Z7737 u30 30),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u76 Z612 76),(R (R (R Z5133 u27 27) u78 78) u91 91),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1652,(R (R Z6098 u64 64) u128 128),Z1652,Z1652⟩,⟨(R u49 Z2524 49),(R Z7294 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3417⟩,⟨⟨Z991,Z5270,Z991,Z991⟩,⟨Z1889,(R (R Z6792 u64 64) u128 128),Z1889,Z1889⟩,⟨(R u113 Z2726 113),Z7405,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4429,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u22 (R u8 Z1213 8) 22),(R (R Z5665 u27 27) u91 91),(R u22 (R u8 Z1213 8) 22),(R u22 (R u8 Z1213 8) 22)⟩,⟨Z2205,(R (R Z6970 u64 64) u128 128),Z2205,Z2205⟩,⟨Z2964,Z7619,Z2964,Z2964⟩⟩,⟨⟨(R u8 Z365 8),(R Z4648 u102 102),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u76 Z1453 76),Z5778,(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u45 Z2337 45),(R Z7177 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7772 u30 30),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z5159 u78 78),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6520,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2558 113),(R Z7316 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3493⟩,⟨⟨Z1007,Z5302,Z1007,Z1007⟩,⟨Z1968,(R Z6848 u30 30),Z1968,Z1968⟩,⟨(R (R Z2784 u86 86) u102 102),Z7429,(R (R Z2784 u86 86) u102 102),(R (R Z2784 u86 86) u102 102)⟩,Z3829⟩⟩,⟨⟨⟨Z177,(R (R Z4492 u27 27) u91 91),Z177,Z177⟩,⟨(R Z1279 u29 29),(R (R (R Z5683 u27 27) u91 91) u102 102),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u107 Z2233 107),Z6996,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2986,(R Z7655 u30 30),Z2986,Z2986⟩⟩,⟨⟨Z469,(R Z5063 u78 78),Z469,Z469⟩,⟨(R u93 Z1510 93),Z5807,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R Z2456 u64 64),Z7217,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3206 u128 128),Z7837,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u76 Z809 76),(R Z5180 u78 78),(R u76 Z809 76),(R u76 Z809 76)⟩,⟨Z1784,(R (R Z6710 u64 64) u128 128),Z1784,Z1784⟩,⟨Z2647,(R Z7341 u16 16),Z2647,Z2647⟩,Z3617⟩,⟨⟨Z1032,(R (R Z5361 u27 27) u91 91),Z1032,Z1032⟩,⟨Z2048,Z6904,Z2048,Z2048⟩,⟨Z2827,(R Z7456 u30 30),Z2827,Z2827⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4156 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u22 Z1108 22),(R (R Z5592 u27 27) u91 91),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R u8 Z2068 8),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2867,Z7526,Z2867,Z2867⟩⟩,⟨⟨(R u22 (R u8 Z261 8) 22),(R Z4560 u102 102),(R u22 (R u8 Z261 8) 22),(R u22 (R u8 Z261 8) 22)⟩,⟨Z1340,(R (R Z5703 u27 27) u91 91),Z1340,Z1340⟩,⟨(R u107 (R u76 Z2275 76) 107),Z7032,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨(R Z3047 u91 91),(R (R Z7696 u64 64) u128 128),(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R Z5117 u78 78),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨Z1608,Z5871,Z1608,Z1608⟩,⟨(R u113 Z2510 113),(R Z7259 u30 30),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3325⟩,⟨⟨(R Z931 u86 86),(R (R Z5248 u27 27) u91 91),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1869,(R Z6767 u16 16),Z1869,Z1869⟩,⟨Z2675,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2675,Z2675⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4216,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z1186 87),(R Z5629 u102 102),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6950 u30 30),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2942,(R (R Z7577 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R u87 Z342 87),(R Z4589 u102 102),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1357,(R Z5765 u102 102),Z1357,Z1357⟩,⟨(R u109 Z2325 109),(R Z7128 u30 30),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3104 u128 128),Z7750,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u76 Z616 76),(R (R (R Z5137 u27 27) u78 78) u91 91),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1657,Z6220,Z1657,Z1657⟩,⟨(R u49 Z2528 49),(R (R Z7298 u16 16) u30 30),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3454⟩,⟨⟨Z995,Z5274,Z995,Z995⟩,⟨(R u109 Z1930 109),Z6806,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u22 Z2743 22),Z7411,(R u22 Z2743 22),(R u22 Z2743 22)⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4449,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u22 (R u8 Z1217 8) 22),(R (R Z5669 u27 27) u91 91),(R u22 (R u8 Z1217 8) 22),(R u22 (R u8 Z1217 8) 22)⟩,⟨(R u43 Z2214 43),Z6975,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2970,(R (R Z7632 u64 64) u128 128),Z2970,Z2970⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z4688,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1457,Z5785,Z1457,Z1457⟩,⟨(R u109 Z2358 109),(R Z7186 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3179 u64 64),(R Z7785 u30 30),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z741,(R (R Z5165 u78 78) u102 102),Z741,Z741⟩,⟨Z1742,(R Z6582 u30 30),Z1742,Z1742⟩,⟨(R u49 Z2588 49),(R Z7322 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3517⟩,⟨⟨Z1017,Z5312,Z1017,Z1017⟩,⟨Z2017,Z6863,Z2017,Z2017⟩,⟨Z2795,Z7434,Z2795,Z2795⟩,Z3847⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4498 u27 27) u91 91),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1307,(R (R Z5687 u27 27) u91 91),Z1307,Z1307⟩,⟨(R u107 Z2238 107),(R (R Z7000 u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2990,(R (R Z7672 u64 64) u128 128),Z2990,Z2990⟩⟩,⟨⟨Z479,(R Z5067 u78 78),Z479,Z479⟩,⟨(R u93 Z1516 93),(R Z5819 u102 102),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7227,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3210 u128 128),(R (R Z7851 u64 64) u128 128),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R Z5188 u78 78),(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨(R u43 Z1801 43),Z6718,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2652,(R Z7347 u16 16),Z2652,Z2652⟩,Z3632⟩,⟨⟨Z1036,Z5375,Z1036,Z1036⟩,⟨Z2052,Z6910,Z2052,Z2052⟩,⟨(R u87 Z2833 87),Z7474,(R u87 Z2833 87),(R u87 Z2833 87)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4168 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u22 Z1119 22) u30 30),(R (R Z5596 u27 27) u91 91),(R (R u22 Z1119 22) u30 30),(R (R u22 Z1119 22) u30 30)⟩,⟨Z2083,Z6935,Z2083,Z2083⟩,⟨Z2878,(R Z7533 u30 30),Z2878,Z2878⟩⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),Z4572,(R (R (R Z294 u72 72) u78 78) u86 86),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨Z1344,(R (R Z5707 u27 27) u91 91),Z1344,Z1344⟩,⟨(R u45 Z2299 45),(R Z7037 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3074 u64 64),Z7724,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u76 Z594 76),(R Z5123 u78 78),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u87 Z1618 87),(R Z5994 u30 30),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2516 113),(R (R Z7282 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3352⟩,⟨⟨(R Z959 u23 23),(R (R Z5252 u27 27) u91 91),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1879,(R Z6775 u16 16),Z1879,Z1879⟩,⟨(R u49 Z2688 49),(R Z7393 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4236,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z1193 87),Z5643,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2177,Z6960,Z2177,Z2177⟩,⟨Z2950,Z7590,Z2950,Z2950⟩⟩,⟨⟨(R u87 Z346 87),Z4612,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1424,Z5769,Z1424,Z1424⟩,⟨Z2329,(R (R Z7157 u64 64) u128 128),Z2329,Z2329⟩,⟨(R u45 Z3117 45),Z7759,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u109 Z657 109),(R Z5151 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1668,Z6326,Z1668,Z1668⟩,⟨(R u113 Z2550 113),(R Z7304 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3460⟩,⟨⟨Z999,(R Z5287 u102 102),Z999,Z999⟩,⟨Z1955,Z6818,Z1955,Z1955⟩,⟨(R u22 Z2750 22),Z7417,(R u22 Z2750 22),(R u22 Z2750 22)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4474 u27 27) u91 91),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z1232 87),(R (R Z5673 u27 27) u91 91),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u43 Z2224 43),(R (R Z6981 u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2975,Z7640,Z2975,Z2975⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4706,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R u93 Z1493 93),(R Z5789 u102 102),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7191,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3183 u30 30),(R (R (R Z7793 u30 30) u64 64) u128 128),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z5169 u78 78) u102 102),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1771,(R (R (R Z6600 u30 30) u64 64) u128 128),Z1771,Z1771⟩,⟨(R u113 Z2605 113),(R Z7328 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3553⟩,⟨⟨Z1021,(R Z5344 u102 102),Z1021,Z1021⟩,⟨Z2022,(R (R Z6880 u64 64) u128 128),Z2022,Z2022⟩,⟨(R Z2810 u23 23),(R (R Z7443 u64 64) u128 128),(R Z2810 u23 23),(R Z2810 u23 23)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4504 u27 27) u91 91),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1315,(R (R Z5691 u27 27) u91 91),Z1315,Z1315⟩,⟨(R u43 Z2243 43),(R Z7005 u30 30),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2994,(R (R Z7677 u64 64) u128 128),Z2994,Z2994⟩⟩,⟨⟨Z484,(R Z5071 u78 78),Z484,Z484⟩,⟨(R u93 Z1549 93),(R Z5828 u102 102),(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨Z2483,Z7235,Z2483,Z2483⟩,(R Z3235 u64 64)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5195,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1828 107),(R Z6722 u30 30),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2660,(R (R Z7353 u16 16) u30 30),Z2660,Z2660⟩,Z3641⟩,⟨⟨Z1041,Z5379,Z1041,Z1041⟩,⟨(R u8 Z2056 8),(R Z6917 u16 16),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2843,Z7484,Z2843,Z2843⟩,Z3882⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26141 ok26141)
