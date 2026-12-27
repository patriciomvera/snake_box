import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s37113 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293509) (lf 57349) (lf 57349)) (node (lf 10551960965571011592206) (lf 9371783738148436525072) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1441187619047669808) (lf 7600923348458071916596) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 8255266859) (lf 1071946878650286116) (lf 8255266859) (lf 8255266859))) (node (node (lf 79791760533807327459983364) (lf 3539325) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12416491657) (lf 9371765728147973521432) (lf 12416491657) (lf 12416491657)) (node (lf 5302231115) (lf 1044951121959649300) (lf 5302231115) (lf 5302231115)) (node (lf 16846315699) (lf 134152364916786) (lf 16846315699) (lf 16846315699))) (node (node (lf 1171471) (lf 900806791725080606) (lf 1171471) (lf 1171471)) (node (lf 32439284441139) (lf 1135017065582231580) (lf 32439284441139) (lf 32439284441139)) (node (lf 1744981) (lf 8707628889501600137224) (lf 1744981) (lf 1744981)) (lf 1711436585663037532)) (node (node (lf 99516071190661) (lf 1135017070347386952) (lf 99516071190661) (lf 99516071190661)) (node (lf 135801968418983) (lf 116559775957036) (lf 135801968418983) (lf 135801968418983)) (node (lf 942183) (lf 6789194530728616263694) (lf 942183) (lf 942183)) (lf 3375389))) (node (node (node (lf 1204363) (lf 3490127) (lf 1204363) (lf 1204363)) (node (lf 1581209) (lf 10200776728) (lf 1581209) (lf 1581209)) (node (lf 1663171) (lf 7379562420672666271798) (lf 1663171) (lf 1663171)) (node (lf 7315497005) (lf 1071947978161913894) (lf 7315497005) (lf 7315497005))) (node (node (lf 13490135177) (lf 878304191582781456) (lf 13490135177) (lf 13490135177)) (node (lf 10994736873683535806474) (lf 9371846792941266337816) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 100344827939109294114947140) (lf 1071972721602969648) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104664330421) (lf 8781695115361749106744) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 927828394254614662) (lf 12214362166) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 8929043885775664726162) (lf 100066161770526) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 974919) (lf 1044909887320621064) (lf 974919) (lf 974919)) (lf 17114718399)) (node (node (lf 2080563207) (lf 9663905808) (lf 2080563207) (lf 2080563207)) (node (lf 3825639449) (lf 102266795671606) (lf 3825639449) (lf 3825639449)) (node (lf 1990851) (lf 855761999895183374) (lf 1990851) (lf 1990851)) (lf 3326245))) (node (node (node (lf 9463472261) (lf 3514795) (lf 9463472261) (lf 9463472261)) (node (lf 88255274414894044026257412) (lf 7379409281792660979736) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8412670170696942895236) (lf 9371846811632964010042) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1957999) (lf 1071950177185169450) (lf 1957999) (lf 1957999))) (node (node (lf 11476885643) (lf 819744752580083736) (lf 11476885643) (lf 11476885643)) (node (lf 59926403964965) (lf 918828887084204060) (lf 59926403964965) (lf 59926403964965)) (node (lf 61028331806795) (lf 16376291444) (lf 61028331806795) (lf 61028331806795)) (node (lf 17114783975) (lf 130857453863016) (lf 17114783975) (lf 17114783975))) (node (node (lf 9731956877) (lf 14228676692) (lf 9731956877) (lf 9731956877)) (node (lf 101716973740197) (lf 9297969747952281223198) (lf 101716973740197) (lf 101716973740197)) (node (lf 729113) (lf 96766418878476) (lf 729113) (lf 729113)) (lf 3514795)) (node (node (lf 10330428896601853558792) (lf 6715389541134645952528) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 105015911276699) (lf 112163071557696) (lf 105015911276699) (lf 105015911276699)) (node (lf 16443613413) (lf 107762072190996) (lf 16443613413) (lf 16443613413)) (lf 3244337))) (node (node (node (lf 9597689991) (lf 3252619) (lf 9597689991) (lf 9597689991)) (node (lf 15503515783) (lf 116558433779736) (lf 15503515783) (lf 15503515783)) (node (lf 99135754527527676485877828) (lf 9372081013107238862932) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449944113) (lf 855780691592855600) (lf 7449944113) (lf 7449944113))) (node (node (lf 81000834017446539126980612) (lf 100066497314844) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130303739076749) (lf 864791188308672540) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535523156041) (lf 6493893499862860808200) (lf 44535523156041) (lf 44535523156041)) (node (lf 17114833147) (lf 1071984262045827152) (lf 17114833147) (lf 17114833147))) (node (node (lf 12013756563) (lf 878307492936286266) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 7822284265248361283614) (lf 1499191) (lf 1499191)) (node (lf 1663131) (lf 134149814779916) (lf 1663131) (lf 1663131)) (lf 3326223)) (node (node (lf 2080612379) (lf 7084360451406527102992) (lf 2080612379) (lf 2080612379)) (node (lf 69823350956087) (lf 139652204838996) (lf 69823350956087) (lf 69823350956087)) (node (lf 16040911015) (lf 96768029491236) (lf 16040911015) (lf 16040911015)) (lf 3359035)))) (node (node (node (node (lf 155655) (lf 3457353) (lf 155655) (lf 155655)) (node (lf 10671579287) (lf 9371810759746200797200) (lf 10671579287) (lf 10671579287)) (node (lf 175926222979120) (lf 7822320306140008218676) (lf 175926222979120) (lf 175926222979120)) (node (lf 15906726091) (lf 8560081975002093977638) (lf 15906726091) (lf 15906726091))) (node (node (lf 9740205143287027277828) (lf 3441023) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 15637881009) (lf 7600896311467144855576) (lf 15637881009) (lf 15637881009)) (node (lf 15772262603) (lf 14161313828) (lf 15772262603) (lf 15772262603)) (node (lf 7852679221) (lf 12348686392) (lf 7852679221) (lf 7852679221))) (node (node (lf 9961593089371192508422) (lf 1144001175226966046) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 92487031301390908245950482) (lf 954876376337989660) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 102762974726248130400632852) (lf 8707664918298619166728) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 139105000128748)) (node (node (lf 810731505810817156) (lf 1144030866671910996) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9076626847213796245654) (lf 7527109346167288709164) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1892581) (lf 8560081961807954444302) (lf 1892581) (lf 1892581)) (lf 3490077))) (node (node (node (lf 1597587) (lf 3391829) (lf 1597587) (lf 1597587)) (node (lf 319523) (lf 864774695634042904) (lf 319523) (lf 319523)) (node (lf 97926681115941660810297348) (lf 9371810780636921724982) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 139104127639725) (lf 101166478721066) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 2885787659) (lf 918841536031588368) (lf 2885787659) (lf 2885787659)) (node (lf 129205167038635) (lf 9372080980121890029592) (lf 129205167038635) (lf 129205167038635)) (node (lf 100344827939107644646129676) (lf 14161477688) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1135041812513849524) (lf 127556100358206) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 44531361898509) (lf 12885426211) (lf 44531361898509) (lf 44531361898509)) (node (lf 31339638579237) (lf 112160789856286) (lf 31339638579237) (lf 31339638579237)) (node (lf 1728711) (lf 78074720927756) (lf 1728711) (lf 1728711)) (lf 2089153)) (node (node (lf 10268893319) (lf 1143993478645252112) (lf 10268893319) (lf 10268893319)) (node (lf 12416639157) (lf 113261912113206) (lf 12416639157) (lf 12416639157)) (node (lf 7852597349) (lf 1044913185855504398) (lf 7852597349) (lf 7852597349)) (lf 3260711))) (node (node (node (lf 10000375941) (lf 3342691) (lf 10000375941) (lf 10000375941)) (node (lf 12148056197) (lf 94568200896536) (lf 12148056197) (lf 12148056197)) (node (lf 13893181639) (lf 9298059838636526469184) (lf 13893181639) (lf 13893181639)) (node (lf 140203773485263) (lf 828759093828583472) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 15944059559947) (lf 864780748853870616) (lf 15944059559947) (lf 15944059559947)) (node (lf 59926672416781) (lf 12885426204) (lf 59926672416781) (lf 59926672416781)) (node (lf 100949364644900102929465358) (lf 116011630723140) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7852597305) (lf 134156391448686) (lf 7852597305) (lf 7852597305))) (node (node (lf 9731940489) (lf 17046683683) (lf 9731940489) (lf 9731940489)) (node (lf 134702322573477) (lf 7379517371482252951582) (lf 134702322573477) (lf 134702322573477)) (node (lf 1007711) (lf 8781442889593360089100) (lf 1007711) (lf 1007711)) (lf 3227913)) (node (node (lf 10330573028832560988168) (lf 98965710602256) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 138001260109995) (lf 139650862661696) (lf 138001260109995) (lf 138001260109995)) (node (lf 16443547813) (lf 130851816718356) (lf 16443547813) (lf 16443547813)) (lf 3277107))) (node (node (node (lf 10134610055) (lf 3449251) (lf 10134610055) (lf 10134610055)) (node (lf 12416508069) (lf 6862999526919656341528) (lf 12416508069) (lf 12416508069)) (node (lf 99135754527527676485877768) (lf 950360685572194312) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7315529777) (lf 1044931877553176624) (lf 7315529777) (lf 7315529777))) (node (node (lf 95117487743115) (lf 107215269134364) (lf 95117487743115) (lf 95117487743115)) (node (lf 1062944631225090188) (lf 1135007169977434140) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535523123217) (lf 8781289765007005958152) (lf 44535523123217) (lf 44535523123217)) (node (lf 17114816755) (lf 8781713156148537688168) (lf 17114816755) (lf 17114816755))) (node (node (lf 46731190509587) (lf 1135014320964337722) (lf 46731190509587) (lf 46731190509587)) (node (lf 34638307680295) (lf 9371846796239801221150) (lf 34638307680295) (lf 34638307680295)) (node (lf 8389369941) (lf 1062926485121794060) (lf 8389369941) (lf 8389369941)) (lf 3457297)) (node (node (lf 10671579275) (lf 9297969740255699828752) (lf 10671579275) (lf 10671579275)) (node (lf 69823216705567) (lf 7527091336166825705524) (lf 69823216705567) (lf 69823216705567)) (node (lf 1908841) (lf 101166076067876) (lf 1908841) (lf 1908841)) (lf 3522875)))) (node (node (node (node (lf 1138821) (lf 3391821) (lf 1138821) (lf 1138821)) (node (lf 12819095695) (lf 9371846788543219826704) (lf 12819095695) (lf 12819095695)) (node (lf 1581247) (lf 7822347327737772490804) (lf 1581247) (lf 1581247)) (node (lf 16040943787) (lf 104464745218086) (lf 16040943787) (lf 16040943787))) (node (node (lf 110511187370119) (lf 878285499884830736) (lf 110511187370119) (lf 110511187370119)) (node (lf 1044936280432230564) (lf 7527136356769936703512) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 15772246155) (lf 14161330214) (lf 15772246155) (lf 15772246155)) (node (lf 7852564565) (lf 134152767569976) (lf 7852564565) (lf 7852564565))) (node (node (lf 113810124972175) (lf 11543273516) (lf 113810124972175) (lf 113810124972175)) (node (lf 133602945179827) (lf 1144030862041055260) (lf 133602945179827) (lf 133602945179827)) (node (lf 134154714497172) (lf 107761266884616) (lf 134154714497172) (lf 134154714497172)) (lf 14093884496544365527102)) (node (node (lf 954862087049461892) (lf 6641512492847125954576) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 35737953558581) (lf 102266661453876) (lf 35737953558581) (lf 35737953558581)) (node (lf 1876131) (lf 828740402130911246) (lf 1876131) (lf 1876131)) (lf 3440927))) (node (node (node (lf 2483101701) (lf 3539285) (lf 2483101701) (lf 2483101701)) (node (lf 1368227) (lf 1134990677302804504) (lf 1368227) (lf 1368227)) (node (lf 112713432342661) (lf 9298113876334496874550) (lf 112713432342661) (lf 112713432342661)) (node (lf 130307497500845) (lf 107763548586026) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 5033517067) (lf 107212584484888) (lf 5033517067) (lf 5033517067)) (node (lf 1053936882281627786) (lf 864777994168942620) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 130305886871693) (lf 14161576004) (lf 130305886871693) (lf 130305886871693)) (node (lf 2023543) (lf 13153992772) (lf 2023543) (lf 2023543))) (node (node (lf 26939175837705) (lf 13423370312) (lf 26939175837705) (lf 26939175837705)) (node (lf 64324987412517) (lf 139648580960286) (lf 64324987412517) (lf 64324987412517)) (node (lf 1630359) (lf 81373255860236) (lf 1630359) (lf 1630359)) (lf 3227907)) (node (node (lf 10671546503) (lf 6862900443329807499280) (lf 10671546503) (lf 10671546503)) (node (lf 12416622745) (lf 105565599039546) (lf 12416622745) (lf 12416622745)) (node (lf 7315693605) (lf 90169885884436) (lf 7315693605) (lf 7315693605)) (lf 3195179))) (node (node (node (lf 13221666949) (lf 3285391) (lf 13221666949) (lf 13221666949)) (node (lf 8412526040113556504708) (lf 9371720692151699734552) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13893165191) (lf 9371864829330008408128) (lf 13893165191) (lf 13893165191)) (node (lf 131407344877774) (lf 9002839867066505691184) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 24740957921293) (lf 954870333587488792) (lf 24740957921293) (lf 24740957921293)) (node (lf 97318390292621) (lf 14227767324) (lf 97318390292621) (lf 97318390292621)) (node (lf 113813078204559) (lf 1099005866588143720) (lf 113813078204559) (lf 113813078204559)) (node (lf 1693418338057388088) (lf 1071961172301447230) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 792713258540826760) (lf 878307492533633076) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 134702591025301) (lf 9371765731446508404766) (lf 134702591025301) (lf 134702591025301)) (node (lf 1007691) (lf 8707691942095406694412) (lf 1007691) (lf 1007691)) (lf 3178765)) (node (node (lf 10268893321) (lf 109960827043856) (lf 10268893321) (lf 10268893321)) (node (lf 1126004372998013082) (lf 139651399532616) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7449927719) (lf 6272640672762163413028) (lf 7449927719) (lf 7449927719)) (lf 3522869))) (node (node (node (lf 13356032135) (lf 3187075) (lf 13356032135) (lf 13356032135)) (node (lf 11879637129) (lf 9371756720948718764056) (lf 11879637129) (lf 11879637129)) (node (lf 128106595147913) (lf 950356287794053132) (lf 128106595147913) (lf 128106595147913)) (node (lf 1657385142991847472) (lf 8781695110963702595632) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 112709673787525) (lf 116561319460892) (lf 112709673787525) (lf 112709673787525)) (node (lf 4362477613) (lf 1135009369000722460) (lf 4362477613) (lf 4362477613)) (node (lf 5436448785) (lf 90169080578056) (lf 5436448785) (lf 5436448785)) (lf 16846250171)) (node (node (lf 46732801155093) (lf 900827140743299136) (lf 46732801155093) (lf 46732801155093)) (node (lf 101717107957927) (lf 9371900839435329765406) (lf 101717107957927) (lf 101717107957927)) (node (lf 8389369885) (lf 81373390077966) (lf 8389369885) (lf 8389369885)) (lf 3195157)) (node (node (lf 837756402512576650) (lf 7379517363785671557136) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 140200551866551) (lf 7084387492795500675124) (lf 140200551866551) (lf 140200551866551)) (node (lf 860233) (lf 11006509092) (lf 860233) (lf 860233)) (lf 3440961)))) (node (node (node (node (lf 1138823) (lf 3359055) (lf 1138823) (lf 1138823)) (node (lf 1302681) (lf 9371873810140984098832) (lf 1302681) (lf 1302681)) (node (lf 565315) (lf 7379535399074901999670) (lf 565315) (lf 565315)) (node (lf 1941613) (lf 129753513033766) (lf 1941613) (lf 1941613))) (node (node (lf 13490004101) (lf 878300893047848976) (lf 13490004101) (lf 13490004101)) (node (lf 1044936280432214152) (lf 9371810764144247308312) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 42336231399437) (lf 950367285326413872) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104664576181) (lf 1062950674377605176) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7600770206283894702214) (lf 12080021539) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 133603213631667) (lf 7379472335485979164702) (lf 133603213631667) (lf 133603213631667)) (node (lf 680007) (lf 130851011411976) (lf 680007) (lf 680007)) (lf 17114816751)) (node (node (lf 2080579607) (lf 7600743184681767469072) (lf 2080579607) (lf 2080579607)) (node (lf 4362543159) (lf 113261777895476) (lf 4362543159) (lf 4362543159)) (node (lf 1892515) (lf 127552879132686) (lf 1892515) (lf 1892515)) (lf 3178789))) (node (node (node (lf 4630618117) (lf 3359067) (lf 4630618117) (lf 4630618117)) (node (lf 10773132750418740527108) (lf 6641539518842936737816) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 117111747289221) (lf 7600923351756606799930) (lf 117111747289221) (lf 117111747289221)) (node (lf 1067481769849749676) (lf 130853293113386) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 13624254603) (lf 10201096216) (lf 13624254603) (lf 13624254603)) (node (lf 26941055131685) (lf 1134993975837704220) (lf 26941055131685) (lf 26941055131685)) (node (lf 129756131049612) (lf 15570985064) (lf 129756131049612) (lf 129756131049612)) (node (lf 974903) (lf 15838576720) (lf 974903) (lf 974903))) (node (node (lf 10035244958226898321416) (lf 13826023502) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 64325255864341) (lf 7379508364282998194206) (lf 64325255864341) (lf 64325255864341)) (node (lf 729173) (lf 91268860657676) (lf 729173) (lf 729173)) (lf 3318163)) (node (node (lf 1253401) (lf 7600770206279531741200) (lf 1253401) (lf 1253401)) (node (lf 11585104751532957909018) (lf 116560715481146) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15906709733) (lf 97866467393556) (lf 15906709733) (lf 15906709733)) (lf 3326251))) (node (node (node (lf 1006706695) (lf 3457393) (lf 1006706695) (lf 1006706695)) (node (lf 1324114368157466630) (lf 105563317338136) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 57729796874309) (lf 9372081002112122585152) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449976937) (lf 127555160834096) (lf 7449976937) (lf 7449976937))) (node (node (lf 42333143932933) (lf 107212987154460) (lf 42333143932933) (lf 42333143932933)) (node (lf 130303739125901) (lf 837768490630152220) (lf 130303739125901) (lf 130303739125901)) (node (lf 113813011087502) (lf 76974940848136) (lf 113813011087502) (lf 113813011087502)) (node (lf 8389615675) (lf 1062957271447371844) (lf 8389615675) (lf 8389615675))) (node (node (lf 10403094675) (lf 954870335600754742) (lf 10403094675) (lf 10403094675)) (node (lf 1098979476296319124) (lf 9371783745845017919518) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1728715) (lf 9395896332) (lf 1728715) (lf 1728715)) (lf 3162383)) (node (node (lf 101715094446217) (lf 138548129792016) (lf 101715094446217) (lf 101715094446217)) (node (lf 35738356244535) (lf 116562057658446) (lf 35738356244535) (lf 35738356244535)) (node (lf 15638257863) (lf 6567806592340562624548) (lf 15638257863) (lf 15638257863)) (lf 3506487))) (node (node (node (lf 13745036271621) (lf 3416479) (lf 13745036271621) (lf 13745036271621)) (node (lf 15637733513) (lf 7527091320773662916632) (lf 15637733513) (lf 15637733513)) (node (lf 1044945627757707400) (lf 14161133582) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16577896691) (lf 11946033202) (lf 16577896691) (lf 16577896691))) (node (node (lf 918813498284261508) (lf 10940039198) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12953460909) (lf 927847081589604380) (lf 12953460909) (lf 12953460909)) (node (lf 1745107) (lf 6567788562548890320904) (lf 1745107) (lf 1745107)) (lf 1711436586065756268)) (node (node (lf 83418980840614172431630340) (lf 1135014321366990912) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105015642841255) (lf 105564659515436) (lf 105015642841255) (lf 105015642841255)) (node (lf 843877) (lf 747675608838094862) (lf 843877) (lf 843877)) (lf 3408153)) (node (node (lf 1279072873654468620) (lf 7084387473004291375120) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1144019871287689398) (lf 7822257255745224917044) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 1925227) (lf 134151425392676) (lf 1925227) (lf 1925227)) (lf 3547567))))) (node (node (node (node (node (lf 90117) (lf 3342661) (lf 90117) (lf 90117)) (node (lf 10551960982613777399830) (lf 7379562399781945344016) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 175926223028280) (lf 7822284277342989189172) (lf 175926223028280) (lf 175926223028280)) (node (lf 7181262891) (lf 6567806593440074252326) (lf 7181262891) (lf 7181262891))) (node (node (lf 9740205138888510980100) (lf 3359103) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15637880997) (lf 7084387477402337886232) (lf 15637880997) (lf 15637880997)) (node (lf 5167996939) (lf 1098994317488193556) (lf 5167996939) (lf 5167996939)) (node (lf 9224480056519836713138) (lf 1071954575231680562) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 17043571204103) (lf 900827138461597726) (lf 17043571204103) (lf 17043571204103)) (node (lf 63225878470707) (lf 1144024264971190300) (lf 63225878470707) (lf 63225878470707)) (node (lf 64327135043605) (lf 96766150443016) (lf 64327135043605) (lf 64327135043605)) (lf 16980599029)) (node (node (lf 117108257235077) (lf 1144024269602144328) (lf 117108257235077) (lf 117108257235077)) (node (lf 7010591510958326464662) (lf 138550008840236) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 942187) (lf 96766553096206) (lf 942187) (lf 942187)) (lf 3391773))) (node (node (node (lf 1335435) (lf 3539279) (lf 1335435) (lf 1335435)) (node (lf 1581201) (lf 810731499300290584) (lf 1581201) (lf 1581201)) (node (lf 1613893) (lf 7527136373262611120182) (lf 1613893) (lf 1613893)) (node (lf 68726792233005) (lf 96768432144426) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7379382255801213173892) (lf 864780748316999696) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 90068884532266470469812234) (lf 9298077831044803428376) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 100344237589254090412032012) (lf 1098994319367241776) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 134705544077493) (lf 8781713129760258621496) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1187857) (lf 12482723875) (lf 1187857) (lf 1187857)) (node (lf 8929061900174174208146) (lf 102265185058846) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 581655) (lf 1071931485487497224) (lf 581655) (lf 581655)) (lf 1148555360443678910)) (node (node (lf 3691241495) (lf 819734300642738192) (lf 3691241495) (lf 3691241495)) (node (lf 4362543129) (lf 105565330604086) (lf 4362543129) (lf 4362543129)) (node (lf 1990819) (lf 8781505941087655018510) (lf 1990819) (lf 1990819)) (lf 3162407))) (node (node (node (lf 10000343173) (lf 3162467) (lf 10000343173) (lf 10000343173)) (node (lf 12148121765) (lf 7822131139562495524888) (lf 12148121765) (lf 12148121765)) (node (lf 8412670172895966150788) (lf 9371873833230728282170) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8523735147) (lf 97868346441776) (lf 8523735147) (lf 8523735147))) (node (node (lf 13624500363) (lf 878301993096364056) (lf 13624500363) (lf 13624500363)) (node (lf 59926403964941) (lf 12080021532) (lf 59926403964941) (lf 59926403964941)) (node (lf 61028331806735) (lf 16375513183) (lf 61028331806735) (lf 61028331806735)) (node (lf 17114783927) (lf 134155988795496) (lf 17114783927) (lf 17114783927))) (node (node (lf 97316511015053) (lf 16912449571) (lf 97316511015053) (lf 97316511015053)) (node (lf 101716973740181) (lf 9371756724247253647390) (lf 101716973740181) (lf 101716973740181)) (node (lf 761931) (lf 792710505600253964) (lf 761931) (lf 761931)) (lf 3547567)) (node (node (lf 10330573011789929414664) (lf 6862963493724590800912) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 105015911211163) (lf 113262583201856) (lf 105015911211163) (lf 105015911211163)) (node (lf 15906676933) (lf 9932767252) (lf 15906676933) (lf 15906676933)) (lf 3162419))) (node (node (node (lf 10134560903) (lf 3375481) (lf 10134560903) (lf 10134560903)) (node (lf 127005875298439) (lf 138548666662936) (lf 127005875298439) (lf 127005875298439)) (node (lf 99135164195684672269221896) (lf 950340894362599432) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449747505) (lf 8560145030894435418160) (lf 7449747505) (lf 7449747505))) (node (node (lf 81000834017453136398098442) (lf 107214597963804) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 792728653582860428) (lf 918834384642424860) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5436465229) (lf 78074452492296) (lf 5436465229) (lf 5436465229)) (node (lf 16980599027) (lf 1099005860212703312) (lf 16980599027) (lf 16980599027))) (node (node (lf 7748434236364146507923) (lf 900822190994817082) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638441930803) (lf 9298023791147809767454) (lf 34638441930803) (lf 34638441930803)) (node (lf 2056347) (lf 855760900383555596) (lf 2056347) (lf 2056347)) (lf 3375377)) (node (node (lf 3959660571) (lf 7379508356586416799760) (lf 3959660571) (lf 3959660571)) (node (lf 69823350956063) (lf 139654889193596) (lf 69823350956063) (lf 69823350956063)) (node (lf 16577781927) (lf 8781442902787499622436) (lf 16577781927) (lf 16577781927)) (lf 3391803)))) (node (node (node (node (lf 155659) (lf 3490121) (lf 155659) (lf 155659)) (node (lf 10671579279) (lf 7527172381168909221904) (lf 10671579279) (lf 10671579279)) (node (lf 12953575609) (lf 9298059832039456702516) (lf 12953575609) (lf 12953575609)) (node (lf 15906726059) (lf 101166210285606) (lf 15906726059) (lf 15906726059))) (node (node (lf 9731907719) (lf 3473791) (lf 9731907719) (lf 9731907719)) (node (lf 15637815433) (lf 9297996766251510611992) (lf 15637815433) (lf 15637815433)) (node (lf 13758980235) (lf 950363985986175012) (lf 13758980235) (lf 13758980235)) (node (lf 8389566565) (lf 127555697705016) (lf 8389566565) (lf 8389566565))) (node (node (lf 113809185431691) (lf 1144021518340046878) (lf 113809185431691) (lf 113809185431691)) (node (lf 92487031319405306755432466) (lf 1135020364117164060) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 134704470204565) (lf 101164197019656) (lf 134704470204565) (lf 134704470204565)) (lf 2089087)) (node (node (lf 954846693886673028) (lf 1144052856904466556) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9076653869361651826838) (lf 9297996777246626889772) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1925349) (lf 8781442890692871716878) (lf 1925349) (lf 1925349)) (lf 3522845))) (node (node (node (lf 7158066364012550996100) (lf 3424597) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 352291) (lf 918817891967795224) (lf 352291) (lf 352291)) (node (lf 97926681115943859833552900) (lf 9298059833138968330294) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 130307900154029) (lf 828755795293700138) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 5033271307) (lf 1135014318145765392) (lf 5033271307) (lf 5033271307)) (node (lf 129205167022219) (lf 10603446300) (lf 129205167022219) (lf 129205167022219)) (node (lf 100344827939109294114897932) (lf 1062965522885083192) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1103514964915290292) (lf 129755123646526) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 26939175854089) (lf 12886237248) (lf 26939175854089) (lf 26939175854089)) (node (lf 31339638579221) (lf 113260301500446) (lf 31339638579221) (lf 31339638579221)) (node (lf 2023635) (lf 7010402336126691033100) (lf 2023635) (lf 2023635)) (lf 2072769)) (node (node (lf 12282175639) (lf 86871082516496) (lf 12282175639) (lf 12282175639)) (node (lf 101717107974297) (lf 116560447045686) (lf 101717107974297) (lf 101717107974297)) (node (lf 7047258181) (lf 1062927584633421838) (lf 7047258181) (lf 7047258181)) (lf 3309863))) (node (node (node (lf 11074117765) (lf 3195245) (lf 11074117765) (lf 11074117765)) (node (lf 15369412773) (lf 6715389545532692463640) (lf 15369412773) (lf 15369412773)) (node (lf 15503794375) (lf 9371846814931498893376) (lf 15503794375) (lf 15503794375)) (node (lf 140203773452495) (lf 8560118009296671146032) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 24740957888523) (lf 878307490654584856) (lf 24740957888523) (lf 24740957888523)) (node (lf 59926403915789) (lf 13422362652) (lf 59926403915789) (lf 59926403915789)) (node (lf 100949364644900102929432590) (lf 130849266360400) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1693418338862825560) (lf 882809985938522174) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 97316510998665) (lf 17046986878) (lf 97316510998665) (lf 97316510998665)) (node (lf 134702322573461) (lf 7527091324072197799966) (lf 134702322573461) (lf 134702322573461)) (node (lf 680011) (lf 97865930522636) (lf 680011) (lf 680011)) (lf 3260681)) (node (node (lf 10330573028832560971784) (lf 100065222246416) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 855786745484361882) (lf 112163608428616) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15369543845) (lf 134150351650836) (lf 15369543845) (lf 15369543845)) (lf 3309875))) (node (node (node (lf 11208351879) (lf 3473785) (lf 11208351879) (lf 11208351879)) (node (lf 11208532105) (lf 7084360455804573614104) (lf 11208532105) (lf 11208532105)) (node (lf 99135754527527676485861384) (lf 14161084424) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047094321) (lf 1062946276331094064) (lf 7047094321) (lf 7047094321))) (node (node (lf 112709673787531) (lf 109964249595932) (lf 112709673787531) (lf 112709673787531)) (node (lf 1062946280693858444) (lf 1144014369366392860) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5436465169) (lf 81372987424776) (lf 5436465169) (lf 5436465169)) (lf 17114816747)) (node (node (lf 15944596496389) (lf 1144016570873266234) (lf 15944596496389) (lf 15944596496389)) (node (lf 93696104730989123407855638) (lf 9371864810638310735902) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6241820701) (lf 1071933684510752780) (lf 6241820701) (lf 6241820701)) (lf 3490065)) (node (node (lf 12550660251) (lf 9371756716550672252944) (lf 12550660251) (lf 12550660251)) (node (lf 69823216672799) (lf 7822239241346715402292) (lf 69823216672799) (lf 69823216672799)) (node (lf 860263) (lf 828752496758816804) (lf 860263) (lf 860263)) (lf 3350935)))) (node (node (node (node (lf 1204357) (lf 3440973) (lf 1204357) (lf 1204357)) (node (lf 105014032031887) (lf 7600977371862391160848) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953526449) (lf 9298113875234985246772) (lf 12953526449) (lf 12953526449)) (node (lf 16846250155) (lf 107763280150566) (lf 16846250155) (lf 16846250155))) (node (node (lf 13490004103) (lf 107212047613968) (lf 13490004103) (lf 13490004103)) (node (lf 1044931881714614408) (lf 7600923333064909127704) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 8634004080183119200394) (lf 1071972720931880998) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7852433461) (lf 855785089639366712) (lf 7852433461) (lf 7852433461))) (node (node (lf 113810124955787) (lf 13087637548) (lf 113810124955787) (lf 113810124955787)) (node (lf 102816485367955) (lf 1144052852273938460) (lf 102816485367955) (lf 102816485367955)) (node (lf 1098995421161226388) (lf 9127460872) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 14093884494345342271550)) (node (node (lf 954862087250813060) (lf 6715299469142098378768) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 31339772813337) (lf 105565196386356) (lf 31339772813337) (lf 31339772813337)) (node (lf 1925351) (lf 8781478919489890746382) (lf 1925351) (lf 1925351)) (lf 3473695))) (node (node (node (lf 4630585349) (lf 3359063) (lf 4630585349) (lf 4630585349)) (node (lf 1400995) (lf 1143997876691763224) (lf 1400995) (lf 1400995)) (node (lf 125908377215173) (lf 9372080996614564446262) (lf 125908377215173) (lf 125908377215173)) (node (lf 139104127393965) (lf 11409162282) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 9597722763) (lf 734173610880778264) (lf 9597722763) (lf 9597722763)) (node (lf 8633913990596238000266) (lf 918821190502694940) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 130305886822541) (lf 680016) (lf 130305886822541) (lf 130305886822541)) (node (lf 974963) (lf 127556503011396) (lf 974963) (lf 974963))) (node (node (lf 44531361882121) (lf 13691543628) (lf 44531361882121) (lf 44531361882121)) (node (lf 64324987412501) (lf 6715425577628246376478) (lf 64324987412501) (lf 64324987412501)) (node (lf 2023575) (lf 90169349013516) (lf 2023575) (lf 2023575)) (lf 3252619)) (node (node (lf 12282224791) (lf 7084261372214724771856) (lf 12282224791) (lf 12282224791)) (node (lf 864792845495992472) (lf 109963645616186) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 7852564549) (lf 91269397528596) (lf 7852564549) (lf 7852564549)) (lf 3244331))) (node (node (node (lf 13221798021) (lf 3375473) (lf 13221798021) (lf 13221798021)) (node (lf 1368103) (lf 98966247473176) (lf 1368103) (lf 1368103)) (node (lf 15503777927) (lf 9298086860234290741312) (lf 15503777927) (lf 15503777927)) (node (lf 139654017663182) (lf 104465416306736) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 42333143965709) (lf 1135014318682636312) (lf 42333143965709) (lf 42333143965709)) (node (lf 130304007577771) (lf 16912449564) (lf 130304007577771) (lf 130304007577771)) (node (lf 131405532717199) (lf 1099008065611399276) (lf 131405532717199) (lf 131405532717199)) (node (lf 1693417238545760312) (lf 8707908142365311565886) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 1204243) (lf 864791194952532022) (lf 1204243) (lf 1204243)) (node (lf 134702322458773) (lf 7084387480700872769566) (lf 134702322458773) (lf 134702322458773)) (node (lf 614427) (lf 8781478918390379118604) (lf 614427) (lf 614427)) (lf 3195149)) (node (node (lf 12416393367) (lf 112159850332176) (lf 12416393367) (lf 12416393367)) (node (lf 1126002723126591642) (lf 116561923440716) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6912794663) (lf 6567788577942053109796) (lf 6912794663) (lf 6912794663)) (lf 3359031))) (node (node (node (lf 7305658333200028598407) (lf 3219847) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15637815463) (lf 6863008534118911098904) (lf 15637815463) (lf 15637815463)) (node (lf 128106595131529) (lf 14161117196) (lf 128106595131529) (lf 128106595131529)) (node (lf 1657384043480219696) (lf 8781713125362212110384) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 112711552868493) (lf 138551552344092) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288702993) (lf 1144016568389681180) (lf 3288702993) (lf 3288702993)) (node (lf 5436416017) (lf 7231862342004387381256) (lf 5436416017) (lf 5436416017)) (lf 9372081034555501134010)) (node (node (lf 46731190509573) (lf 918839888039215168) (lf 46731190509573) (lf 46731190509573)) (node (lf 101717107957911) (lf 98967589650476) (lf 101717107957911) (lf 101717107957911)) (node (lf 778319) (lf 90169483231246) (lf 778319) (lf 778319)) (lf 3227925)) (node (node (lf 1279038238836817932) (lf 7527091316375616405520) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 140200551866527) (lf 7379535397975390371892) (lf 140200551866527) (lf 140200551866527)) (node (lf 15638257865) (lf 127554355527716) (lf 15638257865) (lf 15638257865)) (lf 3473729)))) (node (node (node (node (lf 1204359) (lf 3408207) (lf 1204359) (lf 1204359)) (node (lf 1302673) (lf 9298113855443775946768) (lf 1302673) (lf 1302673)) (node (lf 581699) (lf 7527109351664846848054) (lf 581699) (lf 581699)) (node (lf 8389501035) (lf 134151559610406) (lf 8389501035) (lf 8389501035))) (node (node (lf 10268844169) (lf 819734300642795536) (lf 10268844169) (lf 10268844169)) (node (lf 1400875) (lf 7527172385566955733016) (lf 1400875) (lf 1400875)) (node (lf 59928820162629) (lf 116010288545840) (lf 59928820162629) (lf 59928820162629)) (node (lf 134706483601589) (lf 1071957873766563896) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 927820697673220230) (lf 12080930868) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 133602945163411) (lf 9297933719155262193694) (lf 133602945163411) (lf 133602945163411)) (node (lf 679959) (lf 134149546344456) (lf 679959) (lf 679959)) (lf 17114816703)) (node (node (lf 1677910023) (lf 9297843639466133225488) (lf 1677910023) (lf 1677910023)) (node (lf 3825655833) (lf 116560312827956) (lf 3825655833) (lf 3825655833)) (node (lf 1990891) (lf 129751902421006) (lf 1990891) (lf 1990891)) (lf 3195173))) (node (node (node (lf 2483200005) (lf 3391835) (lf 2483200005) (lf 2483200005)) (node (lf 10773348927599370608674) (lf 6715326495137909162008) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 8412670172896167502018) (lf 7822284280641524072506) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1135037413930401964) (lf 134151828045866) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 10403045515) (lf 13087473688) (lf 10403045515) (lf 10403045515)) (node (lf 26941055131661) (lf 1144001175226662940) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062962225558880396) (lf 15839420524) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8523800631) (lf 15972810832) (lf 8523800631) (lf 8523800631))) (node (node (lf 10035389090457605750796) (lf 14227767331) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 64324987297813) (lf 7527082316872943042590) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973385241) (lf 6789167508031340363788) (lf 5973385241) (lf 5973385241)) (lf 3326211)) (node (node (lf 31337759301653) (lf 9297870661063897497616) (lf 31337759301653) (lf 31337759301653)) (node (lf 11585104751532957843482) (lf 138550948364346) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16443580645) (lf 101165002326036) (lf 16443580645) (lf 16443580645)) (lf 3457325))) (node (node (node (lf 2617319431) (lf 3482023) (lf 2617319431) (lf 2617319431)) (node (lf 10847144912192639614982) (lf 109961363914776) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535120437257) (lf 7600977402648716738632) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449976913) (lf 129754184122416) (lf 7449976913) (lf 7449976913))) (node (node (lf 42334217805837) (lf 1335324) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390243469) (lf 864790088797028380) (lf 97318390243469) (lf 97318390243469)) (node (lf 130855776895118) (lf 7010393326728413020168) (lf 130855776895118) (lf 130855776895118)) (node (lf 8523833459) (lf 1071964470836330564) (lf 8523833459) (lf 8523833459))) (node (node (lf 12013707411) (lf 1135014320695902262) (lf 12013707411) (lf 12013707411)) (node (lf 9002839869819446395028) (lf 7379562407478526738462) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2056403) (lf 127552744914956) (lf 2056403) (lf 2056403)) (lf 3211535)) (node (node (lf 12416393353) (lf 139647641436176) (lf 12416393353) (lf 12416393353)) (node (lf 35738356244511) (lf 138552290541646) (lf 35738356244511) (lf 35738356244511)) (node (lf 15638257831) (lf 93469494558756) (lf 15638257831) (lf 15638257831)) (lf 3522871))) (node (node (node (lf 40133315338245) (lf 3441021) (lf 40133315338245) (lf 40133315338245)) (node (lf 12416589989) (lf 7600878297068635340824) (lf 12416589989) (lf 12416589989)) (node (lf 127556839325832) (lf 950349691261059092) (lf 127556839325832) (lf 127556839325832)) (node (lf 16846332147) (lf 127555295051826) (lf 16846332147) (lf 16846332147))) (node (node (lf 918828891648401546) (lf 13087522846) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11879686289) (lf 954868679756480540) (lf 11879686289) (lf 11879686289)) (node (lf 1728707) (lf 8707610875103090622472) (lf 1728707) (lf 1728707)) (lf 1711436586065756252)) (node (node (lf 99516071190675) (lf 1144019869408149568) (lf 99516071190675) (lf 99516071190675)) (node (lf 105015642841239) (lf 109962706092076) (lf 105015642841239) (lf 105015642841239)) (node (lf 876645) (lf 8781397854696597929998) (lf 876645) (lf 876645)) (lf 3424537)) (node (node (lf 10478164980977407000588) (lf 7527109330774125920272) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1144019871287689374) (lf 9371783757939645825076) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 7315742763) (lf 855774094523088932) (lf 7315742763) (lf 7315742763)) (lf 3178821))))) (node (node (node (node (node (lf 155653) (lf 3408201) (lf 155653) (lf 155653)) (node (lf 10551960982613777399822) (lf 7527136352371890192400) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 175926223028272) (lf 9298023803242437673012) (lf 175926223028272) (lf 175926223028272)) (node (lf 16040960235) (lf 93469628776486) (lf 16040960235) (lf 16040960235))) (node (node (lf 9740205143286557491204) (lf 3383707) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15637717129) (lf 7379535382582227583000) (lf 15637717129) (lf 15637717129)) (node (lf 7181295691) (lf 950350791846445092) (lf 7181295691) (lf 7181295691)) (node (lf 2007157) (lf 104465953177656) (lf 2007157) (lf 2007157))) (node (node (lf 43432789811215) (lf 1144001175226703902) (lf 43432789811215) (lf 43432789811215)) (node (lf 92484965266054652776169490) (lf 927853678659469340) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 102762974726248130400632900) (lf 8781442887394336833544) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16980599021)) (node (node (lf 117110136316053) (lf 954875284275494988) (lf 117110136316053) (lf 117110136316053)) (node (lf 9076653869361651925158) (lf 139649520484396) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 942147) (lf 7231916388498450808846) (lf 942147) (lf 942147)) (lf 3440925))) (node (node (node (lf 1597579) (lf 3342673) (lf 1597579) (lf 1597579)) (node (lf 105563720712336) (lf 819738698689249304) (lf 105563720712336) (lf 105563720712336)) (node (lf 46734412161093) (lf 7600923349557583544374) (lf 46734412161093) (lf 46734412161093)) (node (lf 110016824868412175078228012) (lf 97867943788586) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1138699) (lf 878307490117713936) (lf 1138699) (lf 1138699)) (node (lf 10994736881380117200906) (lf 9298113859841822457880) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 100344827885064449117683724) (lf 14161428530) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1135041812513980628) (lf 107764890763326) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 9346855575561) (lf 12483584058) (lf 9346855575561) (lf 9346855575561)) (node (lf 8929061901273685835922) (lf 105563719991326) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 974871) (lf 6493893502061884063756) (lf 974871) (lf 974871)) (lf 2089213)) (node (node (lf 10268893331) (lf 837748699420655632) (lf 10268893331) (lf 10268893331)) (node (lf 11511056563710617616408) (lf 109963377180726) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 8929278100447367282850) (lf 9002866869972572291086) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3211559))) (node (node (node (lf 11074084997) (lf 3260771) (lf 11074084997) (lf 11074084997)) (node (lf 11611185285) (lf 9297870665461944008728) (lf 11611185285) (lf 11611185285)) (node (lf 1630279) (lf 7527172407557188288576) (lf 1630279) (lf 1630279)) (node (lf 7449927759) (lf 101166881374256) (lf 7449927759) (lf 7449927759))) (node (node (lf 7453250302387237781643) (lf 837759151089598488) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941055082509) (lf 12214255644) (lf 26941055082509) (lf 26941055082509)) (node (lf 100949364644900102929465414) (lf 116011228069950) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16577781943) (lf 130857722298476) (lf 16577781943) (lf 16577781943))) (node (node (lf 9731956873) (lf 16912769148) (lf 9731956873) (lf 9731956873)) (node (lf 134702591025331) (lf 6863008537417445982238) (lf 134702591025331) (lf 134702591025331)) (node (lf 1007709) (lf 8560081960708442816524) (lf 1007709) (lf 1007709)) (lf 3178761)) (node (node (lf 10330573028832560988180) (lf 9297933711458680799248) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 138001528610987) (lf 116561118134336) (lf 138001528610987) (lf 138001528610987)) (node (lf 15906676901) (lf 127553281785876) (lf 15906676901) (lf 15906676901)) (lf 3195187))) (node (node (node (lf 11208302727) (lf 3408249) (lf 11208302727) (lf 11208302727)) (node (lf 1035927981061849222) (lf 139648178307096) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99135754491495030974873608) (lf 950350789967396872) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 7315726417) (lf 8707718983484380266544) (lf 7315726417) (lf 7315726417))) (node (node (lf 81000834017453136196747268) (lf 102265520603164) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1062946280693907620) (lf 927841584031383580) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 44535523155985) (lf 7010402333927667777544) (lf 44535523155985) (lf 44535523155985)) (node (lf 16980599019) (lf 1071986461069115472) (lf 16980599019) (lf 16980599019))) (node (node (lf 1220629) (lf 900827140340645946) (lf 1220629) (lf 1220629)) (node (lf 31339772796967) (lf 9371810767442782191646) (lf 31339772796967) (lf 31339772796967)) (node (lf 137453047988378) (lf 882782498147827724) (lf 137453047988378) (lf 137453047988378)) (lf 3408145)) (node (node (lf 3959676955) (lf 7527082309176361648144) (lf 3959676955) (lf 3959676955)) (node (lf 34638576148511) (lf 6863008549512073887796) (lf 34638576148511) (lf 34638576148511)) (node (lf 15503777959) (lf 97867541135396) (lf 15503777959) (lf 15503777959)) (lf 3440955)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539273) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12819095707) (lf 7600959357463881646096) (lf 12819095707) (lf 12819095707)) (node (lf 12953575601) (lf 9371846808334429126708) (lf 12953575601) (lf 12953575601)) (node (lf 16846282987) (lf 828753596270444582) (lf 16846282987) (lf 16846282987))) (node (node (lf 110510650499207) (lf 3506559) (lf 110510650499207) (lf 110510650499207)) (node (lf 15637880969) (lf 9371783742546483036184) (lf 15637880969) (lf 15637880969)) (node (lf 15772278987) (lf 1062965521542905892) (lf 15772278987) (lf 15772278987)) (node (lf 8389566549) (lf 129754720993336) (lf 8389566549) (lf 8389566549))) (node (node (lf 87420906365063) (lf 11543085091) (lf 87420906365063) (lf 87420906365063)) (node (lf 102816619602099) (lf 1144027563506122780) (lf 102816619602099) (lf 102816619602099)) (node (lf 134154714497220) (lf 828737103596027912) (lf 134154714497220) (lf 134154714497220)) (lf 14093884496544902529118)) (node (node (lf 954862087250813074) (lf 684626310076760080) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 9076653868811560468630) (lf 9372080991117006307372) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990885) (lf 9002803819577788989454) (lf 1990885) (lf 1990885)) (lf 3359007))) (node (node (node (lf 872488965) (lf 3473749) (lf 872488965) (lf 872488965)) (node (lf 417827) (lf 927825091356753944) (lf 417827) (lf 417827)) (node (lf 117111747322053) (lf 9371846809433940754486) (lf 117111747322053) (lf 117111747322053)) (node (lf 139104127590605) (lf 8781478934883053535274) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 2885804043) (lf 1144021517400522768) (lf 2885804043) (lf 2885804043)) (node (lf 837764100167843978) (lf 810734797835190300) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 130305886871749) (lf 1071972722139840568) (lf 130305886871749) (lf 130305886871749)) (node (lf 9298262528114529304756) (lf 130854635290686) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 44531361898505) (lf 12885450816) (lf 44531361898505) (lf 44531361898505)) (node (lf 64325255864371) (lf 116558836432926) (lf 64325255864371) (lf 64325255864371)) (node (lf 1728663) (lf 639588118269378572) (lf 1728663) (lf 1728663)) (lf 17047716032)) (node (node (lf 10671546515) (lf 6641539514444890226704) (lf 10671546515) (lf 10671546515)) (node (lf 12416639129) (lf 138550679928886) (lf 12416639129) (lf 12416639129)) (node (lf 7047258149) (lf 1071934784022380558) (lf 7047258149) (lf 7047258149)) (lf 3326247))) (node (node (node (lf 13221601413) (lf 3244397) (lf 13221601413) (lf 13221601413)) (node (lf 99517413499013) (lf 7822194189957278826520) (lf 99517413499013) (lf 99517413499013)) (node (lf 13490512007) (lf 7600977398250670227520) (lf 13490512007) (lf 13490512007)) (node (lf 1144045712696983758) (lf 8707691961886615994416) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 42333143932939) (lf 900827138058944536) (lf 42333143932939) (lf 42333143932939)) (node (lf 11068262641749675245580) (lf 13690830876) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 100949364644899552838074382) (lf 130856044576848) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1693418338862825528) (lf 1044939574134571070) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 11879456909) (lf 17047249022) (lf 11879456909) (lf 11879456909)) (node (lf 101716973625493) (lf 7600878300367170224158) (lf 101716973625493) (lf 101716973625493)) (node (lf 1007699) (lf 101164465455116) (lf 1007699) (lf 1007699)) (lf 3293449)) (node (node (lf 10268893333) (lf 102264245534736) (lf 10268893333) (lf 10268893333)) (node (lf 1126004372998078634) (lf 116561655005256) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1892455) (lf 1044916484390387732) (lf 1892455) (lf 1892455)) (lf 3326259))) (node (node (node (lf 13355835527) (lf 3506553) (lf 13355835527) (lf 13355835527)) (node (lf 15637733541) (lf 7379508360984463310872) (lf 15637733541) (lf 15637733541)) (node (lf 128106595147973) (lf 950363984107126792) (lf 128106595147973) (lf 128106595147973)) (node (lf 1657385143260479568) (lf 1071953475720052784) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 112711552835723) (lf 113260637044764) (lf 112711552835723) (lf 112711552835723)) (node (lf 1450033) (lf 864793387331960860) (lf 1450033) (lf 1450033)) (node (lf 5436448841) (lf 6125057697579801018376) (lf 5436448841) (lf 5436448841)) (lf 17114816699)) (node (node (lf 29139004497941) (lf 1144021520219095098) (lf 29139004497941) (lf 29139004497941)) (node (lf 93696104730989123407757334) (lf 9371873817837565493278) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8389369933) (lf 8781695091172493295628) (lf 8389369933) (lf 8389369933)) (lf 3522833)) (node (node (lf 12550627475) (lf 6863008529720864587792) (lf 12550627475) (lf 12550627475)) (node (lf 106115691405495) (lf 9297978767246163886132) (lf 106115691405495) (lf 106115691405495)) (node (lf 860261) (lf 104464611000356) (lf 860261) (lf 860261)) (lf 3375425)))) (node (node (node (node (lf 1335429) (lf 3457357) (lf 1335429) (lf 1335429)) (node (lf 855771350710796430) (lf 9298077826646756917264) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1581241) (lf 9371900851529957670964) (lf 1581241) (lf 1581241)) (node (lf 15772246187) (lf 11140726822) (lf 15772246187) (lf 15772246187))) (node (node (lf 9731907717) (lf 10939924496) (lf 9731907717) (lf 9731907717)) (node (lf 1044936279761125512) (lf 7822284261949826400280) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1679437) (lf 14161362986) (lf 1679437) (lf 1679437)) (node (lf 68727329169461) (lf 8781505964177399201848) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 113810124955783) (lf 1135001675037114412) (lf 113810124955783) (lf 113810124955783)) (node (lf 133603213615283) (lf 94568603549726) (lf 133603213615283) (lf 133603213615283)) (node (lf 974937) (lf 127552476479496) (lf 974937) (lf 974937)) (lf 115457101795695841518534718)) (node (node (lf 1237015) (lf 7379382255796850196496) (lf 1237015) (lf 1237015)) (node (lf 3825655861) (lf 109963242962996) (lf 3825655861) (lf 3825655861)) (node (lf 1990887) (lf 107761669537806) (lf 1990887) (lf 1990887)) (lf 3490079))) (node (node (node (lf 1409392645) (lf 3424599) (lf 1409392645) (lf 1409392645)) (node (lf 1466531) (lf 6346391613663047041048) (lf 1466531) (lf 1466531)) (node (lf 117111478853765) (lf 7379562422871689527354) (lf 117111478853765) (lf 117111478853765)) (node (lf 1135037413930598604) (lf 127554758180906) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10403029131) (lf 10200834072) (lf 10403029131) (lf 10403029131)) (node (lf 1053944578863022218) (lf 927828389891653660) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 129756131049668) (lf 1728592) (lf 129756131049668) (lf 129756131049668)) (node (lf 1040503) (lf 129755526299716) (lf 1040503) (lf 1040503))) (node (node (lf 44533509398541) (lf 13691805772) (lf 44533509398541) (lf 44533509398541)) (node (lf 31339638464533) (lf 6862999530218191224862) (lf 31339638464533) (lf 31339638464533)) (node (lf 135254024700054) (lf 7231862344203410636812) (lf 135254024700054) (lf 135254024700054)) (lf 3285391)) (node (node (lf 12282159239) (lf 7379409277394614468624) (lf 12282159239) (lf 12282159239)) (node (lf 1531963) (lf 112162668904506) (lf 1531963) (lf 1531963)) (node (lf 7852564517) (lf 93468420816916) (lf 7852564517) (lf 7852564517)) (lf 3260715))) (node (node (node (lf 7231862348606289805445) (lf 3408241) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1324087979878400006) (lf 100065759117336) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 8486430125394151096454) (lf 9371873836529263165504) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 139654017630414) (lf 107763951239216) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 42334217707533) (lf 1144021517937393688) (lf 42334217707533) (lf 42334217707533)) (node (lf 95119232770189) (lf 17046683676) (lf 95119232770189) (lf 95119232770189)) (node (lf 131405532684431) (lf 5239505895649074839560) (lf 131405532684431) (lf 131405532684431)) (node (lf 2056315) (lf 8781695118660283990078) (lf 2056315) (lf 2056315))) (node (node (lf 3422724115) (lf 878307492667850806) (lf 3422724115) (lf 3422724115)) (node (lf 828761849185206420) (lf 7379535385880762466334) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1007643) (lf 104463000387596) (lf 1007643) (lf 1007643)) (lf 3244301)) (node (node (lf 10268876937) (lf 113259361976336) (lf 10268876937) (lf 10268876937)) (node (lf 9224227823600260169882) (lf 138552156323916) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16040927463) (lf 91270471270436) (lf 16040927463) (lf 16040927463)) (lf 3408183))) (node (node (node (lf 1122313) (lf 3375485) (lf 1122313) (lf 1122313)) (node (lf 12416508041) (lf 7084369463003828371480) (lf 12416508041) (lf 12416508041)) (node (lf 127556839325892) (lf 1062965519932293132) (lf 127556839325892) (lf 127556839325892)) (node (lf 7852679219) (lf 101167015591986) (lf 7852679219) (lf 7852679219))) (node (node (lf 112711552835717) (lf 139648916504604) (lf 112711552835717) (lf 112711552835717)) (node (lf 4362477585) (lf 900825483422728220) (lf 4362477585) (lf 4362477585)) (node (lf 12396576851988690042896) (lf 8707601867903835865096) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 2072701)) (node (node (lf 46732801187861) (lf 927847087293972544) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802102669491) (lf 100067101294636) (lf 135802102669491) (lf 135802102669491)) (node (lf 1040479) (lf 738668409583337486) (lf 1040479) (lf 1040479)) (lf 3293461)) (node (node (lf 10478164980977407000588) (lf 9297978747454954586128) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 140200551833759) (lf 7527109350565335220276) (lf 140200551833759) (lf 140200551833759)) (node (lf 15638241481) (lf 129753378816036) (lf 15638241481) (lf 15638241481)) (lf 3506497)))) (node (node (node (node (lf 1335431) (lf 3440975) (lf 1335431) (lf 1335431)) (node (lf 1581215) (lf 9372080975723843518480) (lf 1581215) (lf 1581215)) (node (lf 1614019) (lf 9297996782744185028662) (lf 1614019) (lf 1614019)) (node (lf 8389501005) (lf 855775194034716710) (lf 8389501005) (lf 8389501005))) (node (node (lf 110511187435657) (lf 819734301515366416) (lf 110511187435657) (lf 110511187435657)) (node (lf 10994520700901422022666) (lf 7600959361861928157208) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 44535388872717) (lf 1044951123838697520) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104664461525) (lf 1098979471933440056) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 927828394321764490) (lf 12214255651) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 133603213598867) (lf 9371720695450234617886) (lf 133603213598867) (lf 133603213598867)) (node (lf 974943) (lf 855758701360300040) (lf 974943) (lf 974943)) (lf 17114783983)) (node (node (lf 3691192343) (lf 9371630615761105649680) (lf 3691192343) (lf 3691192343)) (node (lf 35737953542169) (lf 138550545711156) (lf 35737953542169) (lf 35737953542169)) (node (lf 1925315) (lf 130851414065166) (lf 1925315) (lf 1925315)) (lf 3227941))) (node (node (node (lf 4630683653) (lf 3490139) (lf 4630683653) (lf 4630683653)) (node (lf 10773348923200854310916) (lf 6862900447727854010392) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7822338331541218279556) (lf 9371810782835944980538) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9298226494919463764140) (lf 855777393057972266) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 11476787339) (lf 810731499300347928) (lf 11476787339) (lf 11476787339)) (node (lf 59926672416811) (lf 11543085084) (lf 59926672416811) (lf 59926672416811)) (node (lf 129756131000460) (lf 15973638254) (lf 129756131000460) (lf 129756131000460)) (node (lf 17114783987) (lf 16375513168) (lf 17114783987) (lf 17114783987))) (node (node (lf 10035389090457605734408) (lf 14228414548) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 11363716797751741530132) (lf 7600869293167915466782) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 729161) (lf 93467883945996) (lf 729161) (lf 729161)) (lf 3350935)) (node (node (lf 31337759301641) (lf 9371657637358869921808) (lf 31337759301641) (lf 31337759301641)) (node (lf 11585104749883086422042) (lf 139650460008506) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15638241477) (lf 9002839851673342902292) (lf 15638241477) (lf 15638241477)) (lf 3178801))) (node (node (node (lf 2617368583) (lf 3506545) (lf 2617368583) (lf 2617368583)) (node (lf 12282290311) (lf 112160387203096) (lf 12282290311) (lf 12282290311)) (node (lf 57729259970569) (lf 9371873840927309676616) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449976881) (lf 130853695766576) (lf 7449976881) (lf 7449976881))) (node (node (lf 80999653353768227677749252) (lf 548892) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304007577765) (lf 1144013269854748700) (lf 130304007577765) (lf 130304007577765)) (node (lf 130855776862350) (lf 7231754255613330292744) (lf 130855776862350) (lf 130855776862350)) (node (lf 8523833451) (lf 1098986069003206724) (lf 8523833451) (lf 8523833451))) (node (node (lf 10403111059) (lf 1144021519950659638) (lf 10403111059) (lf 10403111059)) (node (lf 1098977826827436180) (lf 7527136360068471586846) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1728667) (lf 129751768203276) (lf 1728667) (lf 1728667)) (lf 3244303)) (node (node (lf 828746454143238280) (lf 6715425569931664982032) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 69823350956091) (lf 139651802185806) (lf 69823350956091) (lf 69823350956091)) (node (lf 16577847527) (lf 765702101975515172) (lf 16577847527) (lf 16577847527)) (lf 3178809))) (node (node (node (lf 40133852274697) (lf 3473789) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879620745) (lf 7822239225953552613400) (lf 11879620745) (lf 11879620745)) (node (lf 127556839309448) (lf 950350790772703252) (lf 127556839309448) (lf 127556839309448)) (node (lf 16443662515) (lf 129754318340146) (lf 16443662515) (lf 16443662515))) (node (node (lf 918828891447050372) (lf 810737553727979550) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105564995944592) (lf 1144019866924613660) (lf 105564995944592) (lf 105564995944592)) (node (lf 1990867) (lf 6567806576947399835656) (lf 1990867) (lf 1990867)) (lf 1711436586065690716)) (node (node (lf 117108257235091) (lf 1144021520621748288) (lf 117108257235091) (lf 117108257235091)) (node (lf 135802505322675) (lf 112161729380396) (lf 135802505322675) (lf 135802505322675)) (node (lf 942181) (lf 93468018163726) (lf 942181) (lf 942181)) (lf 3490073)) (node (node (lf 1279072873654419468) (lf 7600896307069098344464) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1144019871287656606) (lf 7379562419573154644020) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 8255299691) (lf 8781505953182282924068) (lf 8255299691) (lf 8255299691)) (lf 3195205))))) (node (node (node (node (node (lf 90119) (lf 3424585) (lf 90119) (lf 90119)) (node (lf 10551960982613777367054) (lf 7600923328666862616592) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1441187619047669808) (lf 9371810779537410097204) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16846266603) (lf 96768163708966) (lf 16846266603) (lf 16846266603))) (node (node (lf 9740205143287027277830) (lf 3408255) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12416589961) (lf 7527109335172172431384) (lf 12416589961) (lf 12416589961)) (node (lf 13893214411) (lf 950357388916310052) (lf 13893214411) (lf 13893214411)) (node (lf 8389566579) (lf 107764488110136) (lf 8389566579) (lf 8389566579))) (node (node (lf 9961376916589078724614) (lf 1144003926154002462) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 92487031319406406334308386) (lf 1135019264605519900) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 102762089264516544363790356) (lf 97865662087176) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16980549869)) (node (node (lf 117110136283269) (lf 1135023667417153620) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653869361651925142) (lf 9297969755648862617644) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 106994141370981130044981282) (lf 792711605111881742) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3473693))) (node (node (node (lf 1335443) (lf 3375445) (lf 1335443) (lf 1335443)) (node (lf 303139) (lf 837753097467166744) (lf 303139) (lf 303139)) (node (lf 97926681079912863791333380) (lf 9298023804341949300790) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 139104127639757) (lf 8707664936990316838954) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1006739467) (lf 900827137522073616) (lf 1006739467) (lf 1006739467)) (node (lf 102815948431499) (lf 9371900836136794882072) (lf 102815948431499) (lf 102815948431499)) (node (lf 100344827939109294114947084) (lf 1071972721737187378) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1135041812513980596) (lf 12751339582) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 26939175854093) (lf 13087752250) (lf 26939175854093) (lf 26939175854093)) (node (lf 1482805) (lf 109961766567966) (lf 1482805) (lf 1482805)) (node (lf 103367511432038938879508502) (lf 6789041407241773760524) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 17114833089)) (node (node (lf 10671562903) (lf 927820693310242832) (lf 10671562903) (lf 10671562903)) (node (lf 106115288719541) (lf 112162400469046) (lf 106115288719541) (lf 106115288719541)) (node (lf 1876069) (lf 882783597659455502) (lf 1876069) (lf 1876069)) (lf 3227943))) (node (node (node (lf 13221568645) (lf 3309923) (lf 13221568645) (lf 13221568645)) (node (lf 15369347237) (lf 9371657641756916432920) (lf 15369347237) (lf 15369347237)) (node (lf 5302198343) (lf 7600959383852160712768) (lf 5302198343) (lf 5302198343)) (node (lf 8523735119) (lf 7010591507102250238000) (lf 8523735119) (lf 8523735119))) (node (node (lf 1155085) (lf 878304192119652376) (lf 1155085) (lf 1155085)) (node (lf 59926672416805) (lf 12482723868) (lf 59926672416805) (lf 59926672416805)) (node (lf 100948774286038799349235726) (lf 1062965523287736382) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1144050111280365750) (lf 134156257230956) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 11879456911) (lf 16913031292) (lf 11879456911) (lf 11879456911)) (node (lf 99517816152213) (lf 7084369466302363254814) (lf 99517816152213) (lf 99517816152213)) (node (lf 761883) (lf 8707655913298387664908) (lf 761883) (lf 761883)) (lf 3211529)) (node (node (lf 84628054252196339615170568) (lf 9371720687753653223440) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 102816351084699) (lf 138551351017536) (lf 102816351084699) (lf 102816351084699)) (node (lf 16443547845) (lf 129752305074196) (lf 16443547845) (lf 16443547845)) (lf 3227955))) (node (node (node (lf 13355786375) (lf 3424633) (lf 13355786375) (lf 13355786375)) (node (lf 11879637157) (lf 6715425574329711493144) (lf 11879637157) (lf 11879637157)) (node (lf 99135754527523827993837576) (lf 950357387037261832) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7315726385) (lf 8781505959779352690736) (lf 7315726385) (lf 7315726385))) (node (node (lf 81000834017453136398098436) (lf 107214866432028) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1062946280693907596) (lf 954863182198259740) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5436465225) (lf 639585919246123016) (lf 5436465225) (lf 5436465225)) (node (lf 16980598971) (lf 1099009158747635792) (lf 16980598971) (lf 16980598971))) (node (node (lf 15944596496403) (lf 954870335869190202) (lf 15944596496403) (lf 15944596496403)) (node (lf 34638441930791) (lf 9298059819944828796958) (lf 34638441930791) (lf 34638441930791)) (node (lf 6241820749) (lf 1044912086343876620) (lf 6241820749) (lf 6241820749)) (lf 3440913)) (node (node (lf 10671579283) (lf 7600869285471334072336) (lf 10671579283) (lf 10671579283)) (node (lf 69823216705591) (lf 7084369478396991160372) (lf 69823216705591) (lf 69823216705591)) (node (lf 9076870068535266164902) (lf 8707664933691781955620) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3506491)))) (node (node (node (node (lf 1106053) (lf 3375437) (lf 1106053) (lf 1106053)) (node (lf 10671546511) (lf 9298059812248247402512) (lf 10671546511) (lf 10671546511)) (node (lf 12953575601) (lf 7822338320538517733428) (lf 12953575601) (lf 12953575601)) (node (lf 16040943819) (lf 8781478932684030279718) (lf 16040943819) (lf 16040943819))) (node (node (lf 10268778631) (lf 3539327) (lf 10268778631) (lf 10268778631)) (node (lf 828759099600830600) (lf 7379562404179991855128) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 13893197963) (lf 950360687585460262) (lf 13893197963) (lf 13893197963)) (node (lf 8389566517) (lf 130854232637496) (lf 8389566517) (lf 8389566517))) (node (node (lf 113809185431687) (lf 11544059948) (lf 113809185431687) (lf 113809185431687)) (node (lf 100617462112403) (lf 1135023662652096540) (lf 100617462112403) (lf 100617462112403)) (node (lf 117112082825364) (lf 104462731952136) (lf 117112082825364) (lf 117112082825364)) (lf 14093884496544902398014)) (node (node (lf 7822230218758660702340) (lf 83572547584016) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1515577) (lf 100067638165556) (lf 1515577) (lf 1515577)) (node (lf 1876163) (lf 101164599672846) (lf 1876163) (lf 1876163)) (lf 3408159))) (node (node (node (lf 1409359877) (lf 3490133) (lf 1409359877) (lf 1409359877)) (node (lf 1351843) (lf 954846689523630104) (lf 1351843) (lf 1351843)) (node (lf 125907840344261) (lf 9298077847537477845046) (lf 125907840344261) (lf 125907840344261)) (node (lf 139104127590573) (lf 104465013653546) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5033287691) (lf 89620398440472) (lf 5033287691) (lf 5033287691)) (node (lf 1053944578930204834) (lf 819741997224149020) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 112713566560397) (lf 14161526846) (lf 112713566560397) (lf 112713566560397)) (node (lf 1135041811574325428) (lf 134153170223166) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 44533509398543) (lf 13087801408) (lf 44533509398543) (lf 44533509398543)) (node (lf 29140480991253) (lf 138549069316126) (lf 29140480991253) (lf 29140480991253)) (node (lf 2023623) (lf 8781289767206029213708) (lf 2023623) (lf 2023623)) (lf 3162371)) (node (node (lf 12282159251) (lf 6715326490739862650896) (lf 12282159251) (lf 12282159251)) (node (lf 12953526453) (lf 139650191573046) (lf 12953526453) (lf 12953526453)) (node (lf 7315693637) (lf 1098956382189256718) (lf 7315693637) (lf 7315693637)) (lf 3162411))) (node (node (node (lf 11074183301) (lf 3342701) (lf 11074183301) (lf 11074183301)) (node (lf 125906229502117) (lf 9297933715856727310360) (lf 125906229502117) (lf 125906229502117)) (node (lf 15503843527) (lf 9298077853035035983936) (lf 15503843527) (lf 15503843527)) (node (lf 139654017663206) (lf 8781478938181588418608) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 15944059559941) (lf 918841536568459288) (lf 15944059559941) (lf 15944059559941)) (node (lf 97318390292645) (lf 13825064988) (lf 97318390292645) (lf 97318390292645)) (node (lf 131405532717255) (lf 134154579509328) (lf 131405532717255) (lf 131405532717255)) (node (lf 1693418338862694456) (lf 1062953972912488510) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 11879456905) (lf 864790095440904244) (lf 11879456905) (lf 11879456905)) (node (lf 134702591025317) (lf 9297978755151535980574) (lf 134702591025317) (lf 134702591025317)) (node (lf 679963) (lf 828739302619283468) (lf 679963) (lf 679963)) (lf 3326217)) (node (node (lf 84122774184073) (lf 105562780467216) (lf 84122774184073) (lf 84122774184073)) (node (lf 1126004372998078618) (lf 138551887888456) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7047274535) (lf 1071938082557263892) (lf 7047274535) (lf 7047274535)) (lf 3391797))) (node (node (node (lf 11208417415) (lf 3539321) (lf 11208417415) (lf 11208417415)) (node (lf 12416589991) (lf 7822230218754297856024) (lf 12416589991) (lf 12416589991)) (node (lf 110514274869385) (lf 1071972718918615048) (lf 110514274869385) (lf 110514274869385)) (node (lf 1657385143260282928) (lf 8707908134668730171440) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 95117487743109) (lf 116559171977244) (lf 95117487743109) (lf 95117487743109)) (node (lf 35737416605713) (lf 918836583665713180) (lf 35737416605713) (lf 35737416605713)) (node (lf 44535388905489) (lf 6567779555349635563528) (lf 44535388905489) (lf 44535388905489)) (lf 16846315707)) (node (node (lf 46731190542357) (lf 900825489529700416) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015777091763) (lf 9298113863140357341214) (lf 105015777091763) (lf 105015777091763)) (node (lf 6241755165) (lf 6493920524759159963662) (lf 6241755165) (lf 6241755165)) (lf 3178773)) (node (node (lf 12550627467) (lf 7084369458605781860368) (lf 12550627467) (lf 12550627467)) (node (lf 105015911309471) (lf 9371765743541136310324) (lf 105015911309471) (lf 105015911309471)) (node (lf 7047258185) (lf 107763145932836) (lf 7047258185) (lf 7047258185)) (lf 3408193)))) (node (node (node (node (lf 1597573) (lf 3490125) (lf 1597573) (lf 1597573)) (node (lf 12953313433) (lf 9371864802941729341456) (lf 12953313433) (lf 12953313433)) (node (lf 1581233) (lf 7084387493895012302902) (lf 1581233) (lf 1581233)) (node (lf 9224444023324234301610) (lf 127554489745446) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10268778629) (lf 13087408144) (lf 10268778629) (lf 10268778629)) (node (lf 1044936280432230536) (lf 9298023787849274884120) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 44535388921869) (lf 14161412144) (lf 44535388921869) (lf 44535388921869)) (node (lf 139104664576213) (lf 1044936275599687736) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 711647915559436422) (lf 1135014320024813612) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 102816619585683) (lf 6715389548831227346974) (lf 102816619585683) (lf 102816619585683)) (node (lf 729111) (lf 129751499767816) (lf 729111) (lf 729111)) (lf 17114816759)) (node (node (lf 1677910035) (lf 7526956208386795044880) (lf 1677910035) (lf 1677910035)) (node (lf 35737953558553) (lf 112162266251316) (lf 35737953558553) (lf 35737953558553)) (node (lf 1892547) (lf 9530114062) (lf 1892547) (lf 1892547)) (lf 3522847))) (node (node (node (lf 2483134469) (lf 3473751) (lf 2483134469) (lf 2483134469)) (node (lf 1351717) (lf 86871619387416) (lf 1351717) (lf 1351717)) (node (lf 125908377247941) (lf 7527136375461634375738) (lf 125908377247941) (lf 125908377247941)) (node (lf 1135037413930598572) (lf 129753781469226) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 11476770955) (lf 10939990040) (lf 11476770955) (lf 11476770955)) (node (lf 1417261) (lf 954849988058529820) (lf 1417261) (lf 1417261)) (node (lf 112713499443340) (lf 15570108499) (lf 112713499443340) (lf 112713499443340)) (node (lf 974951) (lf 15570108496) (lf 974951) (lf 974951))) (node (node (lf 44533509398537) (lf 13825761358) (lf 44533509398537) (lf 44533509398537)) (node (lf 64325255864357) (lf 7084360459103108497438) (lf 64325255864357) (lf 64325255864357)) (node (lf 5973385289) (lf 738667310071709708) (lf 5973385289) (lf 5973385289)) (lf 3293443)) (node (node (lf 6715326495144419672198) (lf 7526983229984559317008) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638576115755) (lf 113262180548666) (lf 34638576115755) (lf 34638576115755)) (node (lf 6778560549) (lf 96766955749396) (lf 6778560549) (lf 6778560549)) (lf 3309867))) (node (node (node (lf 1105927) (lf 3441009) (lf 1105927) (lf 1105927)) (node (lf 1324114369164140578) (lf 102264782405656) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 1646665) (lf 9298113881832055013440) (lf 1646665) (lf 1646665)) (node (lf 1144045712696983758) (lf 11811815472) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 24740957888517) (lf 89620801110044) (lf 24740957888517) (lf 24740957888517)) (node (lf 130303739125925) (lf 819754091852234780) (lf 130303739125925) (lf 130303739125925)) (node (lf 130855776895174) (lf 6493884492663606050824) (lf 130855776895174) (lf 130855776895174)) (node (lf 8523849851) (lf 8781713133058793504830) (lf 8523849851) (lf 8523849851))) (node (node (lf 10134659219) (lf 900827140072210486) (lf 10134659219) (lf 10134659219)) (node (lf 1098979476296319140) (lf 7527109338470707314718) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 104576584825608356753915930) (lf 107761535320076) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3293453)) (node (node (lf 12416393365) (lf 116557896908816) (lf 12416393365) (lf 12416393365)) (node (lf 1564735) (lf 139651667968076) (lf 1564735) (lf 1564735)) (node (lf 16577798375) (lf 747687703466000420) (lf 16577798375) (lf 16577798375)) (lf 3424567))) (node (node (node (lf 13745036271623) (lf 3391869) (lf 13745036271623) (lf 13745036271623)) (node (lf 15637880999) (lf 7379517368183718068248) (lf 15637880999) (lf 15637880999)) (node (lf 110514207752328) (lf 950349690858405902) (lf 110514207752328) (lf 110514207752328)) (node (lf 8255332403) (lf 104465550524466) (lf 8255332403) (lf 8255332403))) (node (node (lf 774698310208405636) (lf 139651063988252) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1369129474381414416) (lf 918839882200645660) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 696403) (lf 6272640657369000624136) (lf 696403) (lf 696403)) (lf 14020088513050675347548)) (node (node (lf 83417800140907063963435012) (lf 954870336271843392) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 135802505339063) (lf 102266124582956) (lf 135802505339063) (lf 135802505339063)) (node (lf 778271) (lf 8781388847497343172622) (lf 778271) (lf 778271)) (lf 3375385)) (node (node (lf 1279072873654468628) (lf 9371765723749927010320) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 864796144299327646) (lf 7600896326860307644468) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 128108541542600) (lf 130852890460196) (lf 128108541542600) (lf 128108541542600)) (lf 3522881)))) (node (node (node (node (lf 1597575) (lf 3457359) (lf 1597575) (lf 1597575)) (node (lf 1253521) (lf 711652306021744664) (lf 1253521) (lf 1253521)) (node (lf 1630403) (lf 9371783759039157452854) (lf 1630403) (lf 1630403)) (node (lf 8389500973) (lf 8781505954281794551846) (lf 8389500973) (lf 8389500973))) (node (node (lf 13490069641) (lf 878301992559493136) (lf 13490069641) (lf 13490069641)) (node (lf 10994736881380184383522) (lf 9298059816646293913624) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 59928551661581) (lf 1062965522348212272) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104664461493) (lf 8707908139066776682552) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 927828394321764486) (lf 12215148598) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 8929061901273753084066) (lf 98966650126366) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 778263) (lf 8781505937789120135176) (lf 778263) (lf 778263)) (lf 17114783935)) (node (node (lf 2080563219) (lf 711647907975233552) (lf 2080563219) (lf 2080563219)) (node (lf 4362543157) (lf 139650057355316) (lf 4362543157) (lf 4362543157)) (node (lf 1925283) (lf 134149948997646) (lf 1925283) (lf 1925283)) (lf 3309861))) (node (node (node (lf 4630814725) (lf 3318163) (lf 4630814725) (lf 4630814725)) (node (lf 10773348927598900822020) (lf 7084261376612771282968) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8412634141899923931268) (lf 7600959380553625829434) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1135037413527748780) (lf 8781505956480817807402) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 13624270987) (lf 810731500307120152) (lf 13624270987) (lf 13624270987)) (node (lf 24741897609229) (lf 837764092583575580) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 16375513171) (lf 1695823) (lf 1695823)) (node (lf 16577880247) (lf 129757942218856) (lf 16577880247) (lf 16577880247))) (node (node (lf 79724190736521) (lf 14227767363) (lf 79724190736521) (lf 79724190736521)) (node (lf 11363716797751741415444) (lf 7822230222052832739358) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 5973286937) (lf 6789194529629104635916) (lf 5973286937) (lf 5973286937)) (lf 3482023)) (node (node (lf 31337759285257) (lf 94567664025616) (lf 31337759285257) (lf 31337759285257)) (node (lf 105015911276715) (lf 109964048269376) (lf 105015911276715) (lf 105015911276715)) (node (lf 15638241445) (lf 104463537258516) (lf 15638241445) (lf 15638241445)) (lf 3211569))) (node (node (node (lf 4765048839) (lf 3539313) (lf 4765048839) (lf 4765048839)) (node (lf 15503646887) (lf 113259898847256) (lf 15503646887) (lf 15503646887)) (node (lf 57729796874249) (lf 9371900862525073948744) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449944145) (lf 134152230699056) (lf 7449944145) (lf 7449944145))) (node (node (lf 81000833945388945089052676) (lf 1597468) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130304007577741) (lf 837769590141796380) (lf 130304007577741) (lf 130304007577741)) (node (lf 1071970524325265550) (lf 630578719991365640) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8523833403) (lf 1062977062656868432) (lf 8523833403) (lf 8523833403))) (node (node (lf 12013723795) (lf 864793393975787578) (lf 12013723795) (lf 12013723795)) (node (lf 1098979476296204436) (lf 7600923336363444011038) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 2056395) (lf 130851279847436) (lf 2056395) (lf 2056395)) (lf 3293455)) (node (node (lf 1269787) (lf 6862999522521609830416) (lf 1269787) (lf 1269787)) (node (lf 35738356211743) (lf 138552693194836) (lf 35738356211743) (lf 35738356211743)) (node (lf 16040911047) (lf 8707628904894762926116) (lf 16040911047) (lf 16040911047)) (lf 3277113))) (node (node (node (lf 9739988966106397196292) (lf 3506557) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15637815461) (lf 9297978751853001097240) (lf 15637815461) (lf 15637815461)) (node (lf 1663051) (lf 14161182740) (lf 1663051) (lf 1663051)) (node (lf 16577880243) (lf 130853829984306) (lf 16577880243) (lf 16577880243))) (node (node (lf 918828891648401540) (lf 900806791724818462) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1466419) (lf 918844280247222300) (lf 1466419) (lf 1466419)) (node (lf 1728659) (lf 93467615510536) (lf 1728659) (lf 1728659)) (lf 14020088513050675347548)) (node (node (lf 117110136283283) (lf 954873085252239432) (lf 117110136283283) (lf 117110136283283)) (node (lf 100617327796375) (lf 113261241024556) (lf 100617327796375) (lf 100617327796375)) (node (lf 876647) (lf 765690007347609614) (lf 876647) (lf 876647)) (lf 3522841)) (node (node (lf 1302559) (lf 9297996761853464100880) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 7527136372163099492404) (lf 1581121) (lf 1581121)) (node (lf 7449960491) (lf 1044925280483409956) (lf 7449960491) (lf 7449960491)) (lf 3227973))))))
set_option maxRecDepth 524288 in
private def p37113 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x404e03e81c28f1b078436b83e903ee404c3c650878dae421c777508b910a220c82647978ff21e5a3ebc8690fad4226434877aa10f3c348255085a03e080a823c3e1208e413280dd01b1105420e3f68400a1031bac37485a4a0ff01240c4802101f9415627e86e90d051e563ca9055080941f637683f30e4541ee27c8510a0f310b42865077890e12da83ac1a3207d41ce2dc8636a0e313e4286506f8c0a3fe2836c1e303ed41ae0fb90698f061de2833c1e10332405410150659e2a0712831c199207d41862268534a0bf05bc814c4f72051417618683caa0b71b6437d5059860239da82bc30d079d40ae1c9836a8f1b15d43c68883205540b62b8902ca06314ec27b90308fb71fe43ed505590821fd2819d0331051414e4428882a0a30c341c3504f824a07d2826c5750d760f84387504b8aea1aec1f5870ea05b0f8c81650498e1e411e4418885208b1fb42015043889211ea820c87910ed40fe2bb83db03ca080a81ec87b1056142281dc46b207320a481bc879100920ae434882aa06b15d436b90170e1e21dc819c879110d40c628481c5205f20a443c8778a05b15d436b901710ee21e43c788872057080c292870ea053142441588690f0a07da813c5550df540964208794a0470f5c101478390f21e0a810c3df1dfa407e201901d8f1a406e44287eca03306ac3618386a02f1b5c37d501583ee1e34809c8850f0140460f784910ac908f601f823ca01f10b4287500d874615040e4500b891e3c72804c0b70c7d401e04187a38f4621c43a245e38bca178c29a50058c22193a801c59b0b3e0584191500190da1df6420877c9fff02dc07b4ffd8f861e627fdc5c70a161aba7fcc5b90c713fde1138305000a09027fac14301ed3fce30580b705b20aca7ebc3670ba23f5a7d7c5db1f5d3fc67e582e29fdf178432740ff8182159207dc0fb002203fa7b8c5e10c223dc41324fed8c160aba7f5c5bd1e8a17da7f4c5d70cfe0df438f86c69fb708d47ed4fe78b8e1a9a7f2c60505d13f8e2ff8fd88f63017411387b104b215e42bf823b1fa23f623d8c2270f461e9443888730f321ec411d857b1fb13f8605f84d11fbf045c7eec0690a693f6e0ad834b1ed93f6605682a09faf089c12b4fd5817a0ac27e9c49501c13f463d78798900320fc4004fcf8f4e1e627e6c0fd1f9712c42b24fc9889611ea7e3c15b1f8b01240c44fc38bf618927e0c5d70b493efe226802a81cb02a40724fbd8832140c2144fbb87b60f645994fb9814e049c06e4fb782b63ed6028850b03213cde0288f369f67181431b4fb183de07b40154faf80d609923a9c8730ea53eb63d987331ec93eae2cd864e8e5f1cbc0064fa9824e0bda7d3c1ed079d3e462ea8f909f4b171431b4fa38c2615927d0c8611099110e20e84b308853e7e20c85b30a0610aa7cec4ad0ac91f0e43887c28e871d0c3bf4f9b8e420fe27ccc55f09713e5e20e84429f2b01c429a4f67845e3d9a427c4d50a691cf639e884e8f4f21c43d147338e661e9a424c5870e7a21227c9c41f00da13542ef84549f231c843274f8f8c6a3e3630386090ac93e2e385872c9f1318143274f878b4a00ac13185a500561b147c2c1b507153e0e01082a706453e0633e86a69eff1e947bec8730f613dee30582b08f93055418247358e6a1f227bcc7af0ea13dde20e80530b9610fa3bac41d00a6172c220473982f21ce43ba47af90e21eba7bac60b0c713dce3d287c590e61f127b8c01905613dbe24584b88eaf20fc3ab4f6d8cfa0c8a7b5c84d0f3b21843ce4f698c2a030c1594f678b9219f4191801304a118fe30882b08c7718ec2c5863e9ecb08ac02e82589ec71d8c7b0c8850f193d7e2ea85f69ebb16f42fb411f8a4e1e444348834823b047400c811e98b719f41a486aa941b0d141b783b29417283427984ed1415283662d8a0b09c6283262dc4f109d6316a509c4ed0be23b7a505ca1309ce282a7adcdf3067637127acc05b0b9e09627abc0c30ac93d5633e85bb0d493d4e05e860b0569195e302865690131ad43688741880e1cfe43388690fe1071e435886d0e7e1d04404877d08d2148c0e34f5190d63d3e42d88089e9b17c459c4f4b803e003c2e384409e9313e429a4f478452089c1158dd09e8b11b429a4f438c2219427a0c3bf064a166c15a4f3f8c260ac2725ce4b0cd619a474f4e4b9c9619947264f3d8c1e193279dc3d30de31bc437785a49e733c1c10a81e900553cde20e850b0b8e110a307c60f0c1a159279ac87910513cce0f480c49e6315ac2838f2f83ea3cb64158f2b90d21e12794c22f04620a52410c74110413c9e2248f1d1e3e11ec24685d50c9d3c961d8818503b9147e292851f0e1d3c8e2248f21890e136278fc44909b93c7622484d89e371b9c3844f198dda1a0419146558c220ad2329c6550b26194a78bc1c91e2b1e3444287769e271b0c1fd4f118aee079436f82051e1f1c3c786c79510822232785c5350d8a1692784c1e307710f3630a856487970f342b183ca9e0f06b40f382149e0b16ec2fb4f03873e100a780c6270c5a169277fc2f509e2034c09d4efd8aee078477a4efb8c5218bc2d24ef986020daa77bc54107361b3a77ac3df1ddd3bce32f865b1d7d3bc61d881dc9ddf068c1014eed816a02e42b24d3582b60c82679c22704793376679803700623372679cd35005a33ca775c04901f1) (ReplayFast.packedGroup 6 0x8162bb820484ab08a412a4309845a0c22183c22d060d0c2e116830a860b08b418242598452096212bc22904ad0a8611582a0853b08ac14e42a384560a8a14fc22b053d0a9611582a4884f10642134429883210a2215c419085508ee113823a8483089c12044c78ae6131a284c4f70a11141627b85048e1f15d438742018aee0802103c577040d1c462ba87108e1b15d438647158aea1c52266c5730999132e2b984ca898b15cc26244c98ae6132211fc227047d08e611382388fd31fe43f447d18ff21f422abc8410aad1dae420876a8f1321043c4480b9082202a398c8610e611dce43087728e9321843a447fd90e61ff23b8c8730ee11e6e439879a907b21cc425481590b620523ddc85b0f751da642d87688e7721a439d483790d2219a41ac8791069204643c88108f9f21e43e74825910a20da3f0c8850fc11fae3f5882490071fac401475f907e1d7a3a6c83f0e991f7e42887de907721c441d472f90e21cba3acc8710eb1161e42285869077210c2c34839908e161a2abc83d0aad20de41c8556906b20ec2ab4527906e149a39dc8350a4d003639d800c8e631cc400651818d6a439e36f81e521cd45fe2e7825b8452096a8bec1a3040715dc10147138aea1c4a77bc6b91ded3bd62bb8ef49f3f00f47cf4faf84623eba7f1c22b1fc53f561198fd4a01308cc8044f5384663d4a62dc5c918b53db611a8f6c9ecf0d247b3517b8bc23d0a79fc2331e7d3c6611a8f188cab08cc32a4251845e094221dc41d0875110620e84408d0713f4341416389fe058a132c23104c90ab611982ac8a1f13e4287451389f2144a249c421092510f620e843c887f107421f4455883e115215ac23305690abe11982ae856708cc15942b184660ac2191c23506450c9611a8324864308d4190431f846a0c7a69ac2351a69437e1f790dea0ab1af482a4ff384663fca7b4c2331ed145e62258534a2ef08042a984c6a2eb121c25c5173a15a1b3a8b8c19d06d943e627c869d21f144ee0b8913aa2df112429a503d86720cec6f44fa18d2a40f23ffcfa10ffd45b62b8906ca2cf1a548b3512f83c2421a403d12f100d45ae43f88179082205a81ec4f70ae240f28b4c82f10fd40de81b8810a07b1bec0ba903ca07340e423050c18a8215c486051678ae244a28b2d06b038143de0cc90f6a2c7121c25a51618d6a1b5c2b8868f10ee1bea8afc8650d9545762bb81990405456e2b5816f20d9406e0b2907a8803406c20051598dca1b8c2d251578ac61c228aac869100d1dfe3bf84630ff220323c5c7f90f15454e2b5816f038241a483650bd8aea1b7c85e51518da2218c441c8850aea220c38747c790c21f1a8a7d0890381453636f857507ce1aec387514b8a2a3c3a8a4c6df07ce426a8a3c6b90da14516078802a8a0f13dc283514381a607e2286c50d20f210cc31c514182da44fe8858408a27b05b42b5913b8d2640c289cc16f206142ee2bb90baa26f149436851358f061fba899c7ed080944c62238468a1ab15bc86a512f90d2215a814c56b205144b61178356a2571c1c25e512982ea40a2893c33303ed1cde006883f0e6d43ee1f890faa24b1a8484c5123879607bc31fc2330c7d44862dc85a4a23f06640e2511d8d3a1692811c5772045446e0f7911989161592811c6b10a4a408c1c35117818e054288ac16503ed3bbe2bb83eb1ddd444e27b81650a1144463c18764a1fb43f4435482f908220ba3b6c7f90ed920664428818a21f175432650578dce415a7bdc04101ed072e1198f7a8383072c28b81c0a21b15542a281f6a2170714884d0890fe1441e27b853902ea1a4c2b58508a0f313e483c510581a6139409d500f89f2403a881c04d01ed44063fb8408a1ff0f8420150fd8ce2216642d8858a1f70c3487950f988661432288c4f90d42144284fc53b213d43de36c86b521cd43d60b781f6a10b15dc84250f38756406284cc4f9213143c632c865f1d9d21de3678385870a21da80ec3db0332100c80e903ea1df3c0c86390eda0821fba846c57102da4234875d069038943a636f90e787d23c3e2ba8f0ea19b0e840b6868f1e571504866477b8ade034c3bd8f2b03e943962a0857109ee05bc346850921c742d436750498aea4122860c4f702de4302870c18702fe00aa86fc1b321bb07ac10a50db8be211a286cc1e32119435e298852f070d435606981f4a1a7121c2b250d18d2e1692867c569105143360e290010d9d432e0ba856b0d2640a21c2c87910c90e0e1c18533070943263c4884110fd20a636b86b509ee14e43468828a18f1b64862c68f0df5423e84786ca9e1f3c3c10150c389ee43063468508a17f15c42a0868d20bd42f635a83dd209142ee10190b9a03a101a85bd01b080941461f8905090531424414882f10f22104432888710fe1b2c38686590ded42d679a8864a167187450950358d6a40d23eac36b07721f543f1c8790fc542c627b84250a091f4e44287d2a15f219436750ada0a6218a419c8851066149a83ac6bd0d82169280fc3df203e41d2855c555209542a634286cea14f198436847f78ff21fda852c88b103f216c40f50a382de1a3481850a180fa072284fc16f0389421e2bb83eb210d3be635c83951df142761ec8402a1370c047845099830a144284bc53d0be21b4284ac30d0711424e27e8564a1233bb4015508f8a4211a2846c16d03ed)) (q (ReplayFast.packedGroup 6 0x1f444374b8d8d261a3c5524b8b9dee42b48a64b879efa1efa58ec5390d7245cc8a64b1b83c615c40fc4a5187060d1c1474a4fa57a11d2525c16d2585064e83581c2831b064c009818c938f176c13249c58d1a1bea414c8291701245e8a08915a0821e3a41dc011014520a65bc872b14922de455e821d044605bc4e385751052433c58d48298aea05bc41d856b044607840cc88290d6a245448b89c5238e43a451a8b8717161a141d3830d07da0e0c1ab8359009e062c27f8159035e178c1e7824b0de128d60cc81e10a7605bc2b5902f0a12209c4188f610f16413c10049c796f2271c3948b1c938f2de43948b8d21fe271a41dc72b043a20ec5258a3503c2293c843872914a12c5e82086fa907705bc10e82231076466458b4f15a4523c547774b1796364b1c58b5199970643fe0cc81e1233a430487f8125233120ee4e2883b215d190e39b8642801b034c064842710060032965c04b01ed4b2605e802a9383024c015483b8736270203bc84900ee003241cc16f258d190e32188388ff720ec3fd4fa58c163e92963c39b215d4b168f884caa5870e4c0e252c1906e3bda95fc0b705614af60238f96a57710842b252b98b921a9295bc423096d4ad67868712a56701f42f89000a56317542dd85a4a55f185415852ad8c2a030c15852ab8fb21f5c81290ab911242aa954c1eb20ad4a9e0258250a54b1ad436752a38126026401552a18be617d42d2529f8b824a7630285a4a53717d42178474a5330c3494bc6ed079d4a5636b86b50dee1b2c949c6590e1948e6082923909914a462a984a6a51f0414100521f83ca487a946c61d15814a2e40187a0a513192c32485a4a50f170c21f4eef83c23bba942c1e104054a0e2308f510d954a0622a8534a317068c8c5527f902e223293ec50524f742d436552798db2209293bc6a924eb1a540ba8dcaa4e71e047b08819247f48fc1005271a20a19742534d65884a3592937c5bb1e0a49b62ca86a68fd30ee43f48880a4d7122c25d52698cf61a9a933c0b301ed49961ca86cea4c71bb439152618a5e11ea92fc5d91e09497622484d6a3271e0c8209192a4b741ec287868508461dba92cc551094d495e41b91550edd483e30e920f094149562408824a4a7158425c5251809a493e2e38440a49b043c015524b8882170c25c524980d60992923c3190d05491629881dca32b1aec8ca52438b963e5a920c3551eaa0d7a91fc523098d48f61f281e522f948ee32384cb0992148c91cc553040148de3028638a46b01941485233884648c63429070a45f48ac3bc522d8f0607d2915c0d323bd48a60ce839b213d489e2af8708a44b108c25152238baa194281dc4250ace40ec2835221820a211a871d0e30a11487e1f4915ca43b013421f521b88a63d2290cd1690ded485e26290a50e1948567a08298a05f40bc2845213a2aa11a2908c4a7241f154437b520d83661b0c1fa8386a417108c8dac1650a1d11ae29f86850a26108c23591b508c5482629181c8a40f097c36285e6a40b011c0515203818e12ea900c6c307ea1c8a8ffc101042942a6854907aa3fb129c8fdc8150f0d462e0f2918aa3f3018405151f78dae47a635a91e8a3eb028c8f9c01b031147c640f8792a0c301a483051efa2b21592889c685222547b61d081c523d7149436751e98c8e1c328f3c5e908f1479602380410979478e21184b4a3c312d40268440a20712d40599102a3bf15bc3c1881103ea47762a984a2a3b7012407b51d9891216928ebd1070d26438a8eacf0123a7122425a51d18d7e0c4434151cf8aa21c328e6c5550e1d472e04c843508ed47267b09053215742ac77751c787421a4c0b88f2aa2c315041d09160a38b207c26451c38dae470635a870ca003469c8009146a37f010c05151bd804206228ddc041096d46e62ca86a4a31f06bc8c751b7817a18fa43cc791103a21e28cfd1a720023bda825c3eb233e412a8dac5230d9207228d9c5030d9546c636f91af8d6a1c3a8d6c423097946ae342901a89a7183c2698492a28f0e6c8a351a9891612da8d3c19d073607228d2c0470879423e2f8908ea347170431b51a189121592788c1b51e21467e4469025040d46668cc8826a25741e4216912aa33b15c40b78f2f2181466e0cc81e1040146667b08200a073159c21290390a0d2086262866d1042217281bc461206e12820d6c1ad0055465e35a91958dae1c3a8c9d10d0df5464630e866ea31f0c3c0b1518d8b8e10fa357c48709ad1aa6357858d0d5142be29d868d0ad214248188f350a4a42ba8c5c6df07ca3c3a8c4c5ad19e5461e0d68162a30b178413251838c1e19427c1c56f02de427c2128f82a2ef1cdc41c5137a11220dc2a09137213d45062b8905aa1ff15040b790c1205f40bc0e14f8584ba3e123b7d0ff0d951cbe397876ea253014c2e58250a1ff148423050f789021312833c30d0705417e838907b030e10fa7f6c051087d3f6630c84b89f0740bc2834f71889211d27a0c043008e143a798c0670a693c460d7802a910b12842628819101d21e62b991768a1b13e42864873873a4502438c56b22511e362b8878c90d315dc83348678ad6417a0e3c53f038d218627b8f3090b7079487b4851873243fa425c2351e81211e1f48f10847b16dc11e48458ae2405a421c2331fd921061148fd8907f08cc7b847f980463e0a3e4c22d0f91) (q (ReplayFast.packedGroup 6 0x107c9845443883a16842c7850f20e2061435354418de6159290cc68d24313b7e76f8e690cba3b8226fc64f09bd50fe2f888cc929b191c4a6537da6fa38caa1ec1e528770fa438794398a4a080a1e1c3c30ac950de9c782e4a86b13ec20f94318d8650c2a19c6e70ac950c60d58534a85f06cc1c5542d85a618e2a15c24305f20a6273fce7f1d1e0ca46fb542987464ccaa13c38304ba097c7d886f1079d50961218356900f139c89888070ce5508e085848f09b148662b492190a114646278919090cf142c22047018a76219a37cc6f90a8a1c02a10d42116fd41961f2839b20c9508608289bea83f0d7c2e0941d86aa19f4352541b86860f3a221c04d0b86110aa0cca0107ca27daa0bc00f002204824a2c945128e1692a0ac347079d504e11a823307a54af605b92bca823185c2d24f5984523d627fecffd0615503e00a80fca81b02dc1564fd19fa24eeaa05c1470239502633a830aa80f1d243d947738ee61ecaa02c1e522b9500e18683fc8ee31dc43a3540181064ffe3a6879ea7fb164c31c53dda7ba2d929fdc3e9182d4fe62be8308a7ef3f4412053f58bf60a829f9c41107f94fc61828ffd04814fbe3238acea7db2c945e18105139d1bfe1f183eb17451806300860322fa1bfa3e0c7c127d71e749dd53e98f4e4f2a8c5c6bb23154f9e1d48386a7cb0f8c1f083dd1689037697880dca7c71e643e1830684c7098c1c453e187d60f9c5a953df97622c941f48bc8a78f016c9e353dd87ca30f29edc36704ad4f6602d825aa7af048c08e53d580c204829e9cfcf04754f462ff82a0a79f3f4411c53cd824603e29e5c05d278d4f2602e8258a78f174412c53c58c5616929e1c05d0b9e09629e0c0bd0ca94efe1a78388a77b018408c4b87970e0bda9ddc03704714ee605e806b02414ede19a8df8a76b073c97353b386ae142c1aa53b1806233ca9d7c07100d613629d6c03719e52e1e5c382a0a757020c9d4c8030e9d4e9e05482a0a74b19f41905349808204fc9a453a382be0dec19053a18c0a18d29cfc43709694e760898f32a73711cc2de804708814e662848f2d21a94e5e0ac80bb00554e560359338a72714f42f89256a72335046f082cb1cb54e3e15782b5016e0baa9c6c0470b7a11cc21f538b9d3239243338e96a713182c2e282d70c7123ae2f888eaa15b1ad4856538788ae17da9c2c5c9069e1aaa9c1c01301f14e0671a8df3057239629bfcdf31ab60b1472c537d9be20afc6ac537b86be4de60ad8324a6c74de49b18d3d058234ca9b1c2c326c54de66ae8df5057e38da9bbc2c31d714dd60a184d8a6e70044010818a9713003c00d818a957f082c05d81169387270c55f80d317114dc67558e2f058635529b7c24b0d3e0d5a9b6c01d003e41d29b5c00305454da6069813c95df2bbc06d80d113f51f4634987d095df269406a8aeea6cf37c46ac82c51cad4d9606d80d113e54d8e1658ddaa6c33bb48ed47d1a20e05d441887d1067d4d7e30882aea6bb023c015535b804206429acceed262603da9abd35707360e54529535794aa0e845c750cb8a72432a9aac049032149262b780db03f507f62f0924883e707cc2a381fca6a7175c36353518e162a029a7c475051a11da9a6c7030ac94d2e08a811300554d2605980f8a68f02dc07c5345809e144a9a1c6b916654d0602780530a1d4cfe2cb859d0ca14cf62c880150b460624353907aa677162c328533984ca1b042f08722a65b20dc844932ca66f41e4807868502ca43fa2a5c793103e1e442bb8105088e1cec2a584c6a66b48b43c753338a820712959c54125654cb62a0932d1ded4cc62a884c4a65f20dc84b532da3560712995c4810c8e129c93f870ca64f4c9433e8d35264d43fe35c90fea653170435350a9a0e242a483d53278d4e171c2875325a0f64c8e838815b215301440c450658d72150491e81e50f22419441b816521514ad61f592b51ddd42b636790ad0e194c868ac9268a63f178c132531d9e0e4c7410a8f390ac2114426c531d8a6206c426c931b891e00aa98cc4f101a6350a98bd28b047d4c562c985f6a6270124026850ea6230254045802aa5b3012c96c530f8166046a986c55f09694c2e228810f09b14c2604f8476a60f166c3555305a516109a8c3c1e7230d4c0e36783850e010036067800ca1d743ac86c5301808203e28ebc6851e553be629c91d68fb33be43ec923ca5ff191c38952fd8d020c820d6c1b1035945268a487e3110e453297dc19d03322aba874c6b90d6a2baa19ed0e906794be604f847aa27315ac0ce9138a5ef07848ae52f58c3a1b6437e4ef983463be23ecd0250fb13be61f28ef8a2fb155c43f5065834641948be51998d724662979c6eb0e454bc63ce87548c47188c37e52ef85c63d4c17552e9a5d24bc49778e22a5e30ae41628d3ca5df0afc6a052e99bc24ba46ed52ed85720b1c71b52eb8582396a974c2bb1a654b9e0ab81b6a5cb165435552e3809e4b862e48250a5bf0664832915ca5bb01447cb52db8bb2175c29a52d98b8a0b8412852d7833a071296acc3116de0fac63052d38d26159c87152d1884a141a80bd169202d4b3e34989e8a59b1a3c8b9c6d722e61c3a540c6b50d722a02963c541106e4224368852503894b0e056829ca57b0b640e551c785f20baa8cec2a90b491f6e3ed888ea33314e4346856921c543fe0ce8f2aa1d3) (ReplayFast.packedGroup 6 0x11da7dfc41f1f7d55a682086f8aacf170c17255658c321be2908c81120824842ab1c3a107362f9a968c5670be24b4481c8f350a42219484b556187523e128dad1b50385557e9899500949f11245279042aabb170c2dc8474aab73c44a84916eaab31d4c3a346d3906e4554369923308c1555e3f88406aaab17a482151cd8746150435a83e323993d8e7b1813a8a33146441a5553906a1e3aaa8c1011e39553e5f89181180d553635c83990d9d552e2dc85f6aa9312044704f738fe20dae1d1883721121f5c8a38ef7285240341b5836d0cea05547b955479eb2016c8034f7386163dcc7ac553daa7a00aaa01c3d328060f42aa2c7370f55550e34e862f0e1152267b090532911550635c85410fda1fc43e9883721120dac77b8333038954fe2f884ed0ce154f6788825d0116043c2288072aa770a6c17155398b22168c353526d8b1249b2a9bc3a3203954d66f48e75065e36ea3f4c7e920b554ce2c785a10d4d538e2c494e2aa63165c2d086c728ed51062d0859d08425102a97c5910b3217daa96c58f0b2e17daa95d2db0bed137e2cb841f0b3a108426f55298b221664118822f0bee0a42871c53921c5549e0599520aa4b06ac1c5552385a618eaa90c061022d490e0299242aa3f10f421d8f77008e16f414c551d89022384443551b87420e6c5f655198d6a1b7c1f49150aa2f18843395515a5560fac1b551cd8d9e218c7b09053239a4572a89c04f298554460b2950f84860d7a9bdd37b06ad54362c5858d0de5542e0ad8322aa131b1435f8efaaa0f16442cf8638aa0b48d40498298aa0719e435385890d8d540683d918d0a1d53fe31082f301aa351aa7ecf110a6953ee32e8e9aa9f3030c15a54f7889a3d22a7ac22f04660b8aa79c299254253ba255c235062e3e1a252c4a50a8612aaa78d053235d53be14c828f0bb63c12a28d45110f90ef617f83bca38f090c8e354ed82b60f3a861c539218553ae0ad8386a4331b6490c54e99c9a3a8c3318e98a9cf170c3048634a9cb182c31a54e38b2618d2a70c60b0569537e33d86f2a9bb162c2cd86a6a9b7531c99454d983320e8435a8f2aa9af19ec379858b24d15066a0c83e907d627b2a6ac5f11509534e170863aa9a3162c2cd86a4a99f0b7431d40658522019414c54cda98e52f21bdc37d06f614d2a65c2df0c75532633e94aca98f16342cd8634a4f315dc93c54c5889a11ea966c3952599530e2e28250a49b042c92654c1854e0f42a5fc47f1e394b3635a92cca5834b0443d54bd8b821a92043c36b06da0c2c2e98086a1571e4485554bb87361ae441b87d71dee0dac34282ff06b152e635a90e6a96f11247a45235a46a0a62a5ac24d05d552cea158243246b48d405154b187d246c287fc39b21fd4b762e192dca95f1124a1152658d724992a56c5c90d4d52ae2e093a125e618d2a54c6ed1eae0f4289dc3a1227501960328264a94f49a43538319079d4c1e2c59306a94b08bc1aa54a38a82072436880750bd20a5aa50c2f513b1527e1c286cca93b0bc45245495a92a19ca873c19921cd4f961ef83db183d392e9f28e4b16b14b4e20190850fde155482090c4a2774b4c292913aa93743b42025499801e004408b549187c6524428b8808a9171a141af504587c641147b090532915525e1f190850aaa412292cd2590df95256429885520a6204438792598a8a4962822c3a3208944ee2b3913aa9271b142278f48a9231ad41f1840721761fb42aa88829383112423a847b008e2702a47c68f291b187437c548b87c652268d7855522b9521e1ee84018802516aa42cf6120a608142aa91aea90715041d186d0a9030f6ca29547f8ce6205c42e4c578d721ad46144c05980a1a3c3468c02980b30143498c56a8fb0ea4121828ea8f73aac71b83b71cf951e6159858b04a151de20f84fb0a6951d607480ef005551ce1899471834a058aa37c1a900e551b611a8231071151ae72a8e5f0a0636daa34c44d00e5519e1f183dd1669392e1ed8e4aa8cb11ec23b88ef8b7a3e5a471c8870fc60ee2470c4f70ace20d22c3c8ef11e200aa044c8e311c200aa043c7350b0d0006043800101111b3636685150da540ee27685f1207549e60f29278a43314e490c546386be0d5433e8324a8c30f6c1ef89eca8bf1ad436f8647242d208630e85f109da12042238820a5a715040b892d2a71745a42824f518da63d442304e4b87b20f745a84aef9c964e2a4e1caef13854bd62b692f4a28715bc8a14a4b833a292a8cfc541233d40062a09000a097068c825503b8a6e40ea81cc537207150b6305942ca8570ebca1553e187c24f829d3c2bb274d4ede19c93b6a5d70ae4975529987e24a628a3c541228d469e2a091a6a05b078481648678b8e219aa2ec6d720994ed603193b4a73b123c9ce52a987de4aa211ec2270479433e2ba90cea5c70d4c971545b8dbe0f748d75459862a4152a2bc2ff077a0a6c17350a38ae2428aa2ac39920413e8629c8fa0a87b191c99887108fcf0ee43f387e3204a221ca1e54538f2a081298dc4dd09b6114498d545190b219caa13c30d04960924a1344cf899e1942a27cf610aee1b6481f81e50a362092a26c56509a702fc26950518d864142a25c06708de1152442c48111095076a0e835e9f43459c2aa8fa0a89307aca1954479d1a3b1c19b8df4a657138c9955445883a108425a5309883a)))) (q (q (ReplayFast.packedGroup 6 0x18dab6fd2e32a261c22b02d2e12c0a0942255c31909555b7636b86fcadb71b5437d56d99a5a04c46c356d789fe13f419056d58dda4aec25c84b70b86424aa1ec7130a4250f2b69c60f0c9d5b4635d8f0ead9f01d40a856cd803e009420f811709b1558eab18a6b072a29d2b65c5c5048618e2b50c3b12d415b262ee86c6ad8f06540ee56c584860d52b61c24317095b0624580c4ad7f597c34c85a50d3e597a95dc4fb25754ae695c8354ad7b177c32856bbad6a00aab5ccec71c760af472f56b78b1e168435556b5811e5602b59c4fd0d555ac618b9470a94b08d4a5256af81220772b56c48709b55aae3198708ad5312f425c850b244d5a9e0cc94288a8f0f6c2a3565187b65942b52c4ff09fa0c92b51c6d92c8f187c37e4a6794ce591c2a356a181420772b4fc4390a1d48ee082923aa3af05948eb569d882e0a62b4dc4b109ad5a66211920ead2f3c8c2fb5239820a48e2a8bc2f32a2d423e03e908ea47348e429184caad2b0bcc33956938d1a1b2ab48c48724b95a3e243864b21255a3603a9580a12716943789092ad17120491fc105247d42d63499107216a1b32b44c31702c549ee93d8508a12314b40d49090ad0f113c29a466d8bd219b2b42c16f0a115a0e06381f2a27b06641d0913cad0300540138188acff0e6c99690aaacfb036c5e0567b9dda03f2470c6852549126624c88e0acf31e0c86c51d5813e41e4216869708fa17cc8ea92a0acef54bc79456758b863e5ab39d0492cab5954201567182b6013c0c8566f8b6208eab36c3a314a9219e0288866acd70974039566985e21012891c6c32245599e1d18a20accb059483651518d6a4542b31c0f32cc318cc8ba565fa3a23c04384565da8aa3062a39c17b28e5596e0c195dcacb3445483d5657846a08c41c656558fde594e3c1910caca30f7c5d053e587c64f92b27c68520f559361d481fcac971a5c9235649849a0b8ab23c3df14a959161cf8a52ac870974a345641846a08cc1e5563f8d421c22b1ec3a3203a2eca3eec7dd074958ee9858fb0ac731b0c1f89263071a45ec1ea56378b86170483856358092062a411c8230f2e080294cd069223d448e1f89299061a448c93156338b8618dab18c48d09ad58be807835120f158b686486fcac57209c282522589024892b14c5930c6d589e44488370d95589683a8534a067465c81990c2ac47167c31b5621887212da78bc1991e2e0802b0fc42d096d3f760368fdcac3b1a6c8e852d189da4b42b0dc061005558663469590a41f15b490743858a7215a4346954d070a416ab0bc405226a07e2b0ac199034629fab09c0d3084a218250dca1b141e109450a547383da51ca925d24b096d4cbe3f88525265d58462f486cca1770f7c0d190baac1f15bc06d81f8ac1b2f6c08289d89ec73d8c10247e783ca1f9ab05c5692c131a3482d5607906e1a148f5473982aa1ce2b02c4370a25580e34d8682ac0316b412055ff8fee1012afec2a707a557ee185857d04811ce639c87caabf30bbc20255f78e16569aafac5b7048141461d49050abe7442420455f181a207e2a40c2f5020a5202af7c3db2b9957b67768492abd70bc420455e98c3e1be2af3c3df158957961b58790abc701ac08b55e1a62603e2aefc4a124661bdaaeec4351e824c4c9a080548f2b1e5410155db8c3a15c406984f103f249663c3878b102a220492c51fb8902128e8fd84a2a18715a486155d981e612f2aebc42d2bab3efc0468476aba71d0436655d18ad2416aae7c3a325bd407e1cc901eab9b1b64a4d86faab970bd40829452ab930f6c5c851199f624462ae3c3a314a5571621b9070ab87059481455c18d52157c93484370b8212d2adfc7f1106e1b32adec3df17594406880886e953b05c485749998fee20c24cac99509d613cc54e4995932a139c4cc52d38df2102433386cc8a8f1a3c1cf84030fe220dc8f592d30a8e42128f5c51723d555b636982f52ad956ee36987f0ab730e8c88f4fe78a1e3f9c83d55b78aa21282adad0c903f156ce42c887ca4e70414240927303f156c617a89caab5f0bd44c755ada4da56aea6e8650ab533e4c29a55a58ade5692ad3c3ff0e591b4e2f8853d106e1b4c2909096ab4b034c0fc87830fde55e2ac8c4ed2b2121c629c869310e147f606991fd2285568e8359428ab432b0c0b78a52ab3f1b5c824487183c221c2acec399073e0e8c533559b87320e8c53f55998d262e72acbc3db1e0556561ed83df17c91db63b6885ea7f70fac9fd559393c20e544f755918ace10942f8876eab1f0ec4a87558d84860baaac5c243053153de0d494f6aafb55f42b251798d8a45e2ac4cf4103b9561e36183f124c556160d586c307563d2423781dc8edf14f43b7558183565602ac1c1ab014256061d681dc8c4715b431155738d3e1a642d2555d873e07941ed955d0a2e4212aaec3db03ca0e7c78190852ae61fc2a8cc449149e11d42e3955d0e1149f629c927ca35f1ad40f283e90dbe54648d7888711121f8c41b86cb065a0ee2ab3c39f217942e60f283db2172081242ecf772ace10fa405c85d101611823b7c505105a3cd47a788650edd55fe3a086ceaafb1bb4a5483d12af71854249557985ea1022abbc11d1b2d55d61869424aae720dc8f555698ce655a442a538ba7161be2ab8d23309510dce1b98534aadf1a3c3468b9aaadb1fc4204556b8892) (ReplayFast.packedGroup 6 0x60402a4d87937e0bd485b8b770d6a2c540f08205290a1e5c3b1888f1dfe1c4c5be8641090e1abcb7f852903de434a5bfcb79162a26fc5bf811d28420bf417a84eb1b0d24460f0891099bf2de458a83e307be0f6c5c28b7516ee5c241cf8b7292230bd4a2946438c862e143928abd04322c540f0822116f2087c4df8b830ae20bf417a84090fde1e0c0fc8e451cae076c0998d02921b0f8c0f086d720921494842464384422af45bc8219162a0f8c0f0821f137e0bf417a9491080e42ec3f68b7528720eb432f8e48836324444868541157a5d3458a821d04362de44df83a303622e1435a8cdf02da0bd443984090336065c3f687ef0fe2414c3c18837258e44340f997070bd617b438680c9019e1a2432141b1ae9a2c5410e8b790746086c4df8abd0e4a2e0c17a84090fde3cd48608b812e0a2ddc0f586ed07e64abc0d84cdf96e65d3458a821d16f20e8c10d89bf0d6a42f466f8b75033a0f841b587f121cb0bd42034cdfae9a2c5410e8b7907462af485e8b7703d61ad410d89bf0372244c48792a907de2e0c8728b81255e0ea4833825f04ba1bc4351907b20e257140c3843316fa03ec5bd80a301a601f42778cdeae9b2af40dc8913121e06640f0974d170a46045bb904516f220a420a872b170645848438b7305562dd2ba6cabd03c206642a087290e4a2de45c183a32a6e51548468b7716ea448c5b952eda5da5d2e7798eb70cb23ae2976cebb1d82199476252ebae964bb49758e22ae9737846fa82bd1bb545a6346914122d2430a81ed03d1b7539d673a832d066e379273acde9066239d281ed03d1d2153060158fb129815d261c89020a47313ac91c540b8422502a9f8c1d30a693fde7fb87b30546000c00593f09fef1e743e38ff69f9f00c49ec8fcf19e55bce32396f323ed4a462b880d32dba21fc3c48817252207e2ba3c64709d61b5c8c888532e8b206482990f70a421c32b23c5712c8d5d0e1cd9096aa77031ca9d4f098db23c228d0d1a10b495d0635d83e12ce55cfe27e85348fd31b643f441c5833a0e6c0e2418f839a055c0c750eb82da0e7487547378e6e1eda899c3e3287244ca778c52d1de15cf605b92caae773d04a80573981da03d40155737ac821bb436183d11f0a3ec27d6cfad10813ff62bd85831ffa0902b9ac7210ca55cce24886170ac60312a08c4fb09fa15642ad9410ae63126c22d8426ae5f0adc31c55fb8f661e743e395fa9d033a046d88df906663792740ce811b720cc46e54e8186760cbc740417982aa05e2b96c67506115c6e019971b01055cae084875f0f6d5ca62d6823eae2f0d94b8b572784b2001c15052d7872e4b5a850c53f214102467df802b012211dab92c061261d5a2e40c8f6103c25a2a8fdc56f20f641c40b2842323f607ca04ec09d085a403cb2d847702fa3efc07591a8aa2b1aeca8a4fc385823f0a0bbc15502ed5c8e1a58d34ae4316ec353571f8036008408d571d82b207c2b8dd3ff04795c6617287091e361b9415a57178f4e1f0c9ec858106114ea69d48426ae2b1ad435c8beeae2713fc27c8190ae2319f418f56f3a14a132ab71c059005a0494041557d817a0ad2a0dd0e120f55056883817510621e2c0f953958022046a9c8d3912dc54ce61f981eb0dda55f2866c5170a4611a20d8cb75033a2de41d181b1106e422477b933324521a140b2907b170106c65ba8b7928aa2c540f583a30fe21e1443d8403081221441eb82ed170a1bb40d890cd02ca05bc0b68b8116e641ec28886851706467c2b886fb0aaa07e4098821b137d43365ba86b9033a2de41d194291e561de43a186851e6a21bc8a385e926722dcc86696f2a6731bb499c907b17024304b795339a82a506c14841b1a6724e540d88214ae1f14fc29181bd08d10aae1f69427061a0f2c1c1835506ae097c12e90e10d461a6c15585a4a84f0fb4a13570d8c260acab85ce811bf20ca474848838dae0f8c0f08795080a14944415709a1f60892b83c54107461b3ab82c5710f0641048b691ab20b55c0e3c088752e0345b48d59140adff135c26d8451022d4e46b7f9391058a3572b7fc2cb058e3502b71cdf52dc64e42940c5e325015bf635d836ca4e3184c157523f90323d8491f50b7a16e516a8e7c15903111c560509042899b1b0c39144c98996132429091ce840f081c10285230a4a154c2aa84cd214a1c52411c48109ca04142b780d303c20804411878f0f2620443b49270adf7117421356f985ae530ab7bc1751a615bd61ef81a303c21e52b79c72517054abe86f84f90aca02fc95783d09fab182c7ea56f182de4b7a95cd2b906b15bbe0f283db0409310e62183e907b63152621cc3907c6310a91cc8191ec248e2b76c41507654f961ce901c9c974f9472544d38ac2134ab58c1ed2d61491e35f9246a9cf12b4a7354f98c2a53e292dc53d24b54cb61cd932ca84f08bca1346018bf618029ccc56b27314d6627c9358a67b009c99e51ed8a8247b299bc39b266d152e274854a94a30ea452852578a7a495a7c1c53b1f0540be29d902eac6758cc25b56eb8912185aa1dc1e520a63d8436f943a9d9f3b4476786591d995ba62f09004ada3068cb6856e7817a578a411c1051046132258bcb170fdd5b3e17696ce9107220c3f654399ec2414c38887130aaa50e2b72c5c90d59411e36b8391208d5b8e1648d328d2b1a54af456e18c16)) (q (ReplayFast.packedGroup 6 0x1e124a0d32b128123c647588b111e623c41d1868d293e5742bdec41d002e00a428790712f771a840c457b98b42163c39294430d4a5ee2bcac6d90ae61204bca57b9883e13eca1887252f7226044ab838512fd5ee627385f12f725edc4a057b98e4a251abdbc68d1dc55ec62ce85970c9a54b449789392f72242c32397b7043e5e6ca1f8ec092175ec448583db2a6e572c46a821f11595ee6497859d0b2e1934a9689392f72086cbdb57b9930617c449c84e72a5a3adabdbc6472f6e139c2f88ee0af6f0f7445382f5216d5ed60b79168af67143c9719070a2bf1bec820915eae17107400b8421004a1cb425b84b50c6603da73ace752e155ec60f281e311b15ebe36c8571163645b437e8035015203847bc93f48e231b7c3238710a2131504bae910925ad5eb63429428af570784835911eaf5307ac95d533fa67e561aa3bc1b328ed44162ad85348ec704143b19104a11b15041d0908ca5334a640f9403d8b52117401e57a784225482bd2c5fb274d5a4e29b85f12d255e8e8a18bd2a72b003c9ca42298452174442449c7851e271c14c543da0a61e0c886904c8fb70f9c35d87db229943363f883992199420e17a83e1287a420a7b9c39b033a1ae41f094871ee6101ababc16d2ead5e8623d847d08623efa998c44709ce191c99891c0a14301f42f884f3212e21ac4368f4f0efa4282967c16d0ad64b3abcfc16d2f3920d628f9181108e1e0c3f18835033e068483683bb015e05cc3018736a3a31a648e847e78dbe1f9abcec6b5073e59cabcdc3a3217940ae2b084b48fb71f6c180c19d060240aa901c619240559fe0cc967eadfb068c95596fcaf2f13acbcb543da0a6206432384eb28795e660f09084af2f0f8c10345198dae1ad4271848123ee191c28c9216af2b45f497a5793a8be146628c8886af230f7485b42078c8e13240828206a52318742789290af1f5134931574787ba1012995c3a3215d47168fb84810c8e4cacba3888b024e4712962c16f219d153e2238647020a4b14947454b8a961cec2a7928eac3f0784b0f90d4af1b04047b150138a7e404abc5d34125c12c662f88b18a0d305b42b781f720d25a9ab78c231045e0a42940c3a32de143d62b590f49f2b3e54940470183c21c02bc4c0152d025402bbfceef2efe1e3a1e6c3cd07a91cde39b82a0ae4719f4b915787a0d2070a8fac04323e95e16834909eaf071af418f45ab806616aabc0c01f005206dca3b577f8f06450ab78c1e10a765bc28b3c1e122cd49ce2b79272a0b30f6482c508d83c20664846577da0d24b5abbdc1e125bd5de6196972caeef01747b281070ebe1eaa109c21301765caeb7f811ca43b16f490e42a5815a130cb9582a4aeeb1d1403f5773837e00bc04257718f4e3d62040c059006616bc22d9731025a0202bb7c3b506493ef61b28256807b00f47de571782aa5c5abb6c05b22fd5dae00c80f6aed30d84192540982aa50227fac0b31fe9265e023928681ab265c06a80db1319265e4cb80d114555d9e15b863aaecb0adc07d554188ae028a7b9d5411ee5433635c954106d5428686690a0aa830674aa050af82de42ba996c19d26594a2e1f1943889931e5c4478793103e041432384c88a3f221c3c786df0a3e40fa214c5b7085201e6945823c80ef01e403b57638746521ab41c1652d054d160299344aec315ac0b783db10d15d7e0d685348997111c27484caaebb0e6484e51738a721a3435a9172aeb707843ca84050a4a1fb43f790530f061c3e886870ea3a31b8c8e8450782de141a8b5d16b0df955c63c3878b102a220437e86f90aa255c2311d60f0aaa188ab42c56b2d0950a61d191eb28515d660b6839d2eb207cc3c2878321121fbc0e0813708115d6609a81332eaf102488481c0abaf2194436886f0f061df43fb816d073a07ccaeb81c0aeab061caee57538d2e1b9c69a83ceaea30104051974f803203e2ba6c56b02de07d2235c46b02ca07040e186c92e1d5c9e04b81dcadf70f2c1e881ed27495af630c962c8aaf1b6427b868d0aae21fcae8527383c2034c2729272ac3f5a2c3c055d7826210228ffc19523fd555e8449556813b5a342b0900f2c3e02740ac91cf01d6575c870568d8ac210c407884b6ac531c948218652abdb08d411883828b5716acb7d559983d61bb41f983d0aadf17442ff972690831e9c3d78f650afe2102a8fc6b50e2533760198cdca92316e431a5421885a12d2967c6930742438a159cf690c1603fc15952af8d1e47b285dc1e12175424605a80f89ccb08d411983d49cc72ce42128b3e9b0f13f41914cdf817e046a5c2c68f0d262dba5bfd65116420f645914b7d9cc6399c32c8e648103200c3a7808096f757b42b24b778b1258a25b9d4d12345220e44189d6957b55bcacc8bde92272ec459283e517450da61db83691741244629a860f2d79069e0d581a707ed243e0d2909091071a34967464381a6435409c81652d1906c60d88a49043e08641108b150c86337c5bf890f170626fc55e8b79122204042b881e105fa0bd44418b7d2c2e2e14b5681290e423982487c21f0432088455e864319be2dfc1c78b79137e244c4878725170a0bf41cc839f05ea2dd45b990b7224a2ddc3739473061a4dbc6c38101255e2df47908f230bbe2dec2fb931b89e617c47344b7d957a26fc5be80fb26314abeb568f1f263603eca8f80970492) (q (ReplayFast.packedGroup 6 0x137c01444d38ab2134a4adc0c32af5021e291808692b31924b4749578a7a423a4aac19d2975253617c94b2928b57b47c3400d8832003249cc5412b9d24be275923a924f14e493d49178dda58e2486c53925a123ee007950491ef13c4a8b48f383465452478c1852b0923a60f794a891cf5b3401448d58d7e592a469c0932c8523461f193fa885700fc21544cb8e1a429426548c38522076c14948ad922e48f243ec56f10fa154c2a8962d228521f62b780d3094e47f440a855510fa1bf2455c1e12be122a60209266914f1bbc923489f8b6e4c1411e489988220fe2449c04d096611ec94348778b624ec2410ccf30af24f220ddc45708a9022612183b1051d00a6014859d0b42165c2c789450112229c4974089811200a446f88a7037624e447981ff28aa226443b88211dba243481683a3112521de98b88c3215e2562410c5a10b1e1a94112958710ee228432088a9265625fc41089849133022446f94550ae206ec0f088f3083a143c83881650d0a07dc8168785106e4224a1488c3267e23520ddc939011200a446f88a711e607fc2d080250b1e007ca2186a5043e04640dd897912ee2294346810509d636ba0ddc21f288606ec4eb88ab10e21a34a2a8899205a227c87d88ac83772344a2a85a10b1e510c35284eb05ea42dca9681bb286a1cb20ddc95912ae1a340dd48d189f6107cbcb82f513165bd4a18895a919b090c92048a7844602240ff89390b3a00942cb801f02321ca43268897020a13ac49344c9820a5bcc2648523251d22862ce858f11a106ee2f88ee280531c9449c808911e61cac450859d0b2e19340dd864711ee07fc00b802910ee54b44c184e70be2229c10f97bd11aa062c4c4816f1b99229e04481ff1272009400f811911e222b20ddc1ff114e06ec43b8982914f1ad41f1979725fe223481281ff130e06ec0ef915d10ee233410f88a691431cac04481ff127216742cb872512fa193432381bb12e221de9848587044906ee22b84e70be254b47704089a40606ec04488c711ce21dcbde896702de005c014818b127223ec469896d0b3a165c32686470436373c27588a090ef02240dd893911f6480c469896d11ce231c4b48877258a259a43bc1bb011224e447d920311a625b447388c70a821074838868510ee06ec0449203118e23ec1d1821d12c1234e47388c7083a1ca44b083a3043622843928969215e259c2879071219e0d442758e88811323ec012801f011250cc86f4089927206ec47d9203011250fa465c50f06a241c2044c19503d6261c10d821d1196022437697a88113022446988c311aa2a041cc83e12b3d022620e83a311d2022476e895d0a1e41c435c91d681130e8c2a0841d002e00a4012801f129a02249958877246225624a6c6b5208e0f84a2e836b111123a6455894d1315232e10e81eb130e1074465897912aa23a435c839b214625dc28791d720e150fe47d8025003e54c41f990dd2867086c08d531787460e644615203843223ea40ec81d11124cc28f3c6b9033a20ca8add07106a6143a8a9c3470692144a867c41d002e00a40c495330a253b764be8989131623dc99588d491b31a3437c48778d6a21dc42248d1a88a234446c4987884213eca19420789d6081a102c1e10409260627584c8929b256c46983972105249e4a68dac91e706ec49348eb82de4b5a46cc41d084212da467c5031b8d22461798d408b0f107420f80a108ed146636f91e8837722441da80170052009400f81bb044214642c397bd0e5213ec014802511b1146644881bb0a32233c3958986919f233c4488221076a13ec01480252f7a2366a20821d03e1146649c81bb0a32233e39488908a331b640f1841d0a32143c83888b182ca1a1448145198ae215cc4c491f70a32221c46789848377224449c88eb11e61b6434681bb1162450443a905323d21ca446a41bb91e61a3436c8539112224e4bda89810e5223dc32390ad0376460410e88d89303433c39488f691e7005c280802911d6062c448893911e63b74469816f22a64c24a9689810be2139c6e65153927222ac2758729127216742cb864d1316191c6e74edd8e562242479c72b11e5242e2ce85a10b2e163c4a248eb844222420dec1bd0e7523460798636919f15c420e84210f0641040fc92030df922a620e88cf119a234c46884e10d1a109476e489391a21a34469489191d64c24475892f1272107420f890b1126078c98b88a9287e22441d1915b02de454c3c292c700ea479a454c573115a5c2c36f945b2a3a22a2a1fd4350e4a227c1c288aa921723ac49789391216224e98b8892921723ac49789391216275c98bc2f509d642de20e841f08ea11dc65bc28b1cad242e4978939121610742d0858f0a1e41c4a2181650d0a1a9c1a88cb7120622aa65bc90311a613ac1d18e88921724bc49c8017083a143c01490710d42062465b87250432242a65bc3dd2ace42dc17a889892830e8cabc49038ae245b43c5888120b523c60828da891d754b44978939083a005c01497b12f721c9447885010a1e41c40c4835306a20c9c48188eb11620e8c745490392820e8ca9b8e8909d6139c453821b120525060f1841d287e234c6f98eb3196e15c401f85b72f2a4c5c21548f18e4a54b42d0858f0d4a23c44a088cd287e234446984e72f6d25064a085f113024cac4bf4941874625044c3915b226e) (ReplayFast.packedGroup 6 0x156427c924b08791f3602e82548f2f1c843964793808213ec27f80b32c351cf627c84ff2c69190e63f81bf18d5159e63281bf18f9096e2618213a7961eac3af8108834f396c6a082c31c45002e1088147081a069c1fe83610016081615b82fc8017084420681a707f60ed412d84f9042210340d383fd07f6051ca05800b044a1c5417e8205090e1cb4373863321a63c6c25a8abf10ce5ad2102c211081a069c1fe8147044a0eb4005940b0e2a5264a8081d51e5206140b282fd0356524c27c83fb003e0bb41eb81010e5a1b9c46a8efb1e361a1434e85a5091a084c4c185650c821ac40ef85670c862b0c5cf8713110e22343c19025040a2cec86a89ac8c87190c20294530fda1fbc82987830e2607cc5eb80d31379190e321871316060e7c29e957e8c87223c3fb839f080d159e5df8ac907ae2f24389888b111a216481282052a7e2d7212dc211081a069c0a3940b001608942b3825b0e59093e127835684b70fec1fe8715060e526417683d702021b9c0d883ad130a3c6c05e80bb017e18bc31982dd280615941098f97032219042c08b9704b62b0c0f082050f1e1e4c3cb87830ed2223c321951f13d5159e108840d034e0ff41fd8147044a002c2b386e70e0e06c41d68985016602f405d87cd18b60f4a2b3c211028e502c005840d044a1c540d383fd07ae25fca4c924f0d0a0bb408082fd130a02cc05d873d130e2b44569856713162134565498b8dae20ac43d861d0ded261e24a89a916062c4458984f1084a18746648ed90b823e3a39ec56f130e2f2439e8b6916e210144cc884c930f15bc4c38bbf131621345e2498b904e3d841028b24930f261c4c5949b1089262e4c5820513762d9c41ec0d31079262e2b784950f1e1e4c79a87691dfe283c50d85370a09261e4eb929117bd25fe10881472932502c005840d044a1c5434281a707fa0bb4080898705fa261405980bf2496262c1eb89f10e7a2daa0d3c1470422502c38f897f034d27c66118c3707e231424c5cbc117aa40b45944987a81608440a39499081a002c1128715130e3fd45608989890e492a4c3c40d028e0844112800b2816261c08b898500da0ff457187210d5d261e10881472816002c20682250e2a526405980bf24962b324c2c3ad060e5264a9095e32b020a541218190930714d42b2806d157d25fe2ac8fe08427135c10984d0834f051c390821328161c6c2688721028e084426b8559034d251e2c4858b0c9d24c605995e2803f007c0128116909b14dc85847cd881a051c17e821105d25b9c3e6483d89de35923e6c40d028e0bf400582e912fa0a5239ec1e128a5134629484d10ac9160681e93b71b620cdc6e5457989e213b44f843078036008408b41a7834e123c08b41a780d201b40d3429f8c9e40147f2425b89f2398c4d68b3909de33220d3c71f0a69002e206814704fe0a2414582fd28160844112800b03ba14b40348abf022e02cc05e80bf05d216e44a3897e8017069c2068147042209fc17e94992816002c05980bd017602fc17485b9128e25fc2ad898328065c4a005c40d028e084411281cd034e0a24139940b130e0614005852b130642541fe400b8422051c08b806d034e103411281b9281614d496d8327022e01b402b801f003a0ed413f828905160bf415b827329321c7c3968fe907fa1bd4a84936f23a20d844c285f70b4a0f0c22b94650bf2125414f800b107a0c1c0428ddf1ba224c43d2825a810b00c411c93ff01090c1e7138dd91c0616c47e7400b860e15e400583050b021ecc1518003010a1d143a387a70f364f6411c8dd28b031ccc3a493d9010a00c46e9400b800a002c0429407054515e63e587350e9a1ed49b58084860f15e42c08cf519f63fdc12d857d0f4a1f14183458192621e9412d8ced0b623fda2bccd0919f233bc2d8862504b61ccc426429f8af2160414f883d0e7a342467786251ed608ea39ecff7060e33d43e6873d0c4920f667b8d0119fa24c43d28254853f16042bc829f107a374470193e304750a7e14f85810af21ecc3dc879d0f8e1cf49d88307131120f612a87a50f3620f49d886251bbd26263128de6930f045c036801f003a006c14582fd29320644b898f4925b6261c38f872d1e3654241fe49879e0a3ed4ab54985803e00742af848d0b4a16ec38449838ab214a44c2940a834f10340a38211044a09fc17e940b07ee0fec0d389830a5215644c2c72109ad260e361943122de4b6c036954b022e02cc05e82e892ff25fc31588e709ae5bfc2b2871b089e008c84983fa92ff15947c786e70dc20fea4a3c6051f2115ee2bd82a2926b3c4c1fb49318f8a20f4183857d0c490f162ff83c491bf17fc05483c5a78e3dfc15043c3878a0f0a44bc6bf1f8116760ad818a8b1f07ac94b40178052005c49a841d084212dc20f84d71e42163c27d801f02822afc38c8564802f163c39289470c3a125400b458f8052107c210859d0b2e193c26b40178052107c21084d70b2e163c9d08935002e4c242fb8a131261005e49a88df002e009444b80f909e2034c6b4491396fe244a44fc03f113d07162a081c492fb02f4bd34429807e10a2283c53b0a0d25e62d7973092ef16c47e1442b8b6e10aa4b8c2d71f490cce199940892db1814839496980ea33724b3c13f2a4d258629d968492bb19e4b9048e78842239a46ac6ef11a9234e0da88d289bf))))) (q (q (q (ReplayFast.packedGroup 6 0xcce27e84ff077e0dbc192429d882a1cb2115c4fd09f21a92083c4fb0b7213f427c85850456325427d81070bb60c9c199829d0ace15f411c87990f4e00f41af828d197a31ac9e38c908c870ed47a9457d866632222b3c643066715f419985668ba70b2465d457d84960ccc01e822b192a13f427c85290a5608b42f382690afa161638386a48afb0ccc65c87b519510cce19984fb807a131665d835b8cba32f2199c22b192a4e2424a8971045a176c142803d09f21c1c6488c6b18fe32f46608131005a4f1c02d87a50f561ff43a68f9f0b09041e11984fd09f6041a185c55909f212e4921422d846613f427d860b0b8a1692083c60b224100f663f83330456325411982ed018e00f48db82eb12fe32e43358cb4807b0ccc14e835b007a322415b8641064e08e43cc879f0f361e9c3ac87570f7e31e4053812700ba4f247dc80e11f52095408381090ba63bf424084e323e2131201ec35b06660a74116822b192a0bb406382b70c2208cc19384fd09f632a46448c9105d617844bf85a50afa32e418585c319821e7c6588801007a09d4635435b845a08ac64a835b195232441d4883e86b70ccc14e822d19520c9c6448c7900ba049c05382c504721e643cf84150f4e1d643ab8b7904aa041c8108fb8866708ac64a861104661f241ad8341069e09a46528cc118fe32e464885cf0e6a31e49e487a50f8a0ccc1da87328e6b00d411986110f9232e427d84f909fe02f48db93c1049a0ed4015833300ae01843e58c6b10021d34098803d0b0b020c4c28cb086b732a4116c22b192a1844119852b0a5a0e3c2c282370e6a0adc16491b70f921d4c9af82b1077e029463f8cbb18f232e4652835b006a08b40aa8c91071201749e18365124255123a9c22b192a161439a82b70aba156c3a98349079e4d7a3a9c22b192a1cd416487528f9313f427d85d50b7e16923a9ccbb0ea61ed63648cc08ea708cc4bf8cb88e6b16141158c950c2208cc27e84fb0e6a17843a947358b0a08ac64a8611046613f427d87350ea7092c2d24735992217542e68585045632543088735236e31fc01a8c790ace029c09393c90f4a5b2c3a98fd28e6b08ac64a82d70acd1cce121935e8b0b0e3c1158c9504660bb40638585056e0d7c175857d0b9a1784399838f06aa08ac64a8327077e1cd49dd8c888e6b1e643d38c9127b632ba399c2ed071e08ac64a823306be161406382eb0afa17842e682b7064e4f0464493bb0f321e9c63c93c9192116161c7822b192a184411982ed06aa0d7c9af830d107e16141484643858a32222c2c4fd09f64ac22bfc6050b821c1c31b45679976199c65c430bac0209042da8cd0853b00dc01a8c7a845708ac65a8669197508ae65a822b046a0a744bf866b197108ae1158ca4853b08ac652829d0b0a0d241a082bb01520a6c27c8c91197a330418583c5197231ac2b3939b19610a766448585064e08ac2bf8327053915fe15d80a9194e1ccc643429d857600dc14e879904710a7615d80a909fa13fc3d387af27a2324c9d3829d0afe0ed4bb482568b0b31fc11582bb01520c9c01a8ca50b0a0d041a28cbd191233049e885b527ed16161158ca5064e161432182bb015232f464487339fa24f42321c34919811616185948b04da32e2185c6c919510a8e108864284570c2c01b82bb01520c9c11593cf27a108ae2c282a30455190e0a2822485470edc1da8ca907520a8a2c2c30b046e0bfc1c783548afb13f427d929e86170c2c644435b8c3218141ad430b8afa0e3c17f82bb05360bb406384fd09f614b4117858506160d6465e85c90bc21694135860503ba190c1738a488e6308441fd430b8afa0e3c17f852b0a5a0e242c28c9106160d9415d829b05da031c1738b7486170d94117832709fa13ec2e28cbd0c0a16942e68fbd0f4a1f147be93a70b060c2c18445858afa0aec05493d10f661ccc2c28c910ceb0d942d9c5d104ad1616136898a8afb15f46448269195115f6644822b076e0ed465483a919220aec05482a327a21ecc39993c7050231aa151ccbd195e1c8444c422b857602a411582a3191232a41a78c7f0cea3302151c2bb01520c9c01b82a30617055463f42a39ffa57ec151422b857602a411583270afa31fc01a81550b660c2c3e485850b060d841b282a30f661cc402b918519210d6e27e84fb046217842d2824b06b61704646457d8afa32f233ac3330b671cd43da829c8afb0aec05493d10f661ebc3de8675131631fc3e3879d05760c9c01a81550f920c2c1b083650afa09047d485b318ee3ebc642498b8cc232e23dcc6c9190119d663f80a905764f443d987c7064e0e643e445b384da32422b3c567192a0aec1428039015231ac09885b31956127cbd28f7901c116ce64a8285048631ac15d84f90a5a16cc0b28503037e077452645b3992a16fc1368c6b0b6600e420c822f09fa13ec33a85d50b4a17e46488131057602a402d93a7170e1ecc399874904aa0e5c03f4567992a0aec14285b3083202a411784f90a5a25fc1368243131619d40b2850303ba29340df856718de17449e888290f660e5c39982568ceb09b464a82bb015232f42ff93d10f7227c46318c65068e08a433a8c6693e30aec05483c51921262e6348cad078a323a4c3c52908f5261622b87749307011cb3a497f8baa13f427d85b92539223e3028650911b01640958082909b) (ReplayFast.packedGroup 6 0x6407e4f7d8dce0f4a7bcce330572395a7acce451a9a0b247464f5386263e9a702c6e724e117fe70282b91c0d0a962ff82a49e5f00848544f19802a009c0c594a49e2707840cc97852e993b76011940e9db315ccaa44ead9cbe358415d8e3a9cc717241368283045e5adc9838c5b1e22225c1c44e279c8a36dc1958e42834f069c7138e6305763572731ce371c4f0b2415e8d3c9c07008400980fc9bcf13e42b24ddf8b461afc015831b0d05376600a80270321374e0ba91071e5a49226e8cf2f220d37362768425094936f6ad08b9a9b5f44a4bc590709b0f05840f84d65802605847e64d098042004c07b4d01a8761e0267ec01126b533ee0ea8043031133e62e492a699ef0344a0a4cf5874205b42a0929899df0bb409b812b2db133b62c491b899bb01d49b44cc98ca6251c5274cc380424e0a65fc5951f5532f61e592fd07a132be9618f7f0f9932b637396aa995715840f68fb50975329e7428ded194e0cdc19a8eaf1fb636fa653ce851bda0ca473b47e983c61fa2649c1a92d5d324618a8682991f173c8bb4b8589e218745c2477b82de1dec84f4c8da0f2403c34281650eb5321e0b296c6990b086c4e64c818a464cca63ec5712b4531ee37683d492ab034c3c4881723ba450a3ffd08912aa05940e246258ae213c4069861d170a450a2d7c5f109e619c201cc5af00721ffc3124c79831a16741ab42af85624ab415781ef0ac931de1d897268eb715c48c9458fabe60722231c53f22aa42249048462884f0fcc2c740398b5e00e42134583817a046a184c75d0eb61f1c7be83090b060a82637cbd107c62c9a633c27d18cd31a63d193c698cf1dd413f847a98cb0afc6444c638b124ff261dc0a9057e0f12607c02d2a8d2fe60a1930e970f016c7ac845f005e401a5c2c5530aaa45ac2534b7583c6576a5b5c6a320f52d9e854818c962f157c9cf4b13874236ea560c1e30ae256d48a04a4d8b02542c73a4a4ba4ce003c9874a1b801e47ca4c5c1e321952546a4f914081c34bc407043018e520c024a7d2f52f5d24e612f838a8f6b05d40b68a948ea758dc31a4717802246f2260cf9507190c0637086ed12721ed44c581e30ae20c0437486eb0ab61c5c38d8a4b149a25444a784c11fce1d4c0b2950b0f1e07dc3c5821911022cdc8a092f5247a1a145ff8be72b8a06ac50d44c1949a1c640f185710dc2157c36a8c050d52416c7648cc3197e21d410f88251d7a278426084f3180249745fe4a4d8ae21ba437090c71f4221fc3c4916d02ca3f9c5e24a4b949624e43da898b06021ba43708571218e3e8443f878921b245b454a81651fcd292e38d871712721ed44c581e30ae20c0437486eb0dc21bb42ad8a6b12a2253c85f8c031fce1d4c0b2950b0ef207dc0e2878b17ce22048a092f50d0a2ffc85495c5035e286e2d28a138bc60e324c2c9851ce927c622593f093171ed449c857106021ba437086ed0daa1ca45f8868f0df621fc43d87890efa20bc41b91071876262c5a986ed17e21ba43708fe702ca08648f68a82931715c40f091151fcd26160eb8e8092731ca41808ac882e305c457d4921874205c43498dbc907f16f42dd90708f6b1ca43da480182da5dec5c28dbc8f6b0c043708bc68e730e8499945e5980a372a180c6e106022e743da82190dda0c042f2873907fe0fdc37683010e323ab42f286d51d4e200456c8ad7203e2ab2400c5710cb6198ca4d86fc8f6b1794376830107fe56741d987b510020f645c84801860217945c747399f76565459a45e58e72086439c821b06021c644e483012b8e156c3618739036614d4a3b88010ae20fd437683010dc21ba42af86d52af21d5c2f287ef0d1a3f9c3c1904117f22c6c97a86fd018e3f6460747398e7220061808ac28e7320fc2b8880106c20c0436a89210f061f8c8208f092c121bec49c81b920da2c6c0aac155006a1ce4b9649398ae24104b0489392e0a2cfa49cc57120825824a9b970514dd248641f88010602248458f953714a524863f7821f0ffa101241fc6ed06022e42400c6ed0602572458f47fd85ea27223f2c68f218a21fc43d877d106e47b22f2c6c32cae1ba4376950b031a0e341c385e504ee4204b1b92ec8f931a3c37c43018dc21ba438c83010d4e5704a6d85bb25d90c0638c83010d1e1f2475e8ec90fca198c72f47e59d923af4144865f1d851f261cf8e908eaf2c5cabc47538ae21b543c1904103ee46ac37d43018f920c043a986ed0dc21ba45978bbb03c20f6c4388bdf0eae298c3e5c16d12711f2618086e1165e1bb45dd83db0e360e7c74247b58e363a123abc1d71fcd0c0618087530f6a1d5a3dfd6330c751ed61fa85630366085437486eb0dc21bb4abe8bbb0432086c53189d9073a05b43da8f192a165c7c6dd94a11b6e0a1c675828900fa410c5e747b58d861b841c3838d04de1ed41db94a11c451ed6a508e428f3f1fbc202475786020fd40d986c30ea61bb437086e90432086c531839d02da3a146df950b071a09bca508e5286031d4c37686e10daa1d5c1eb87b51776426c10c87e514c642243eb8a4b0a2a0c023abc6ed0dd20c7c3ab86e10f3d1ed63708bac8f3f41645d647578dc21bb45dd47538dc22b4a39ac4ff1b0d1cce24391e122e9161630e945125e915f61d581dc820f14ac29693e6807b041c01e898b1979159e27e84f90b0913ee1af8707283d)) (q (ReplayFast.packedGroup 6 0x51844d74bab996a32e43328cba92ef3dac4bb4b9ba1921be24a7c3db0db2078c20287ed0fde1f843c1904107765a8c4a74b8da02613ccb874b2d8b361942537c1751b791f9608a802a82f30e74bab41558ae205b43f24077978a01dc0aa8179043e275c17a96f51755055603b8bc502aa05e610c8b2c82ab087c4eb815505ea2f841f1979714de2f620aac2f5035606e4361943502aa0fc4392958721f6595c32086a9114e2f7c5cd8abd073e40940bc836d0fda2f345e9923912b22f620aac3610e4a05541cf86c305ea07845c68bb917be2e6c1ed857116ea5734a298a6117a61b24080812502525ab43908c60971b07845dc948117b10556abc8bb917be1fb43f783db02a929be0f09133080a514c32087ef02021e0cb5697a294c307841ed9616821b0434039477383c607e2067c3992af21fbc3c19041171a1fb43f0857103c60f6436c916d218e2c6c78480cf077505e62f884f321fa1b32067c6fd019e02a49fa877302f124ee89a81f280ef298449d8bc500ee29bc3928be11ee60bd410d89d694df2cb40f086b9072e0674ba48ef507be3f0249dca61178a01dc49d8a6f175607ac37383a30e4a086c95490df13ae0bd42688c090d6a42845cd8bcd02da575c812975729061fb43f780750bd2414c3c19043221a47a45ec4c0985ea15041d18c152bae21ccbab852500ea01f4a418c5f0bd211ea537cbc514de01da5f5d5eb226a583a537c72517c24114596493b978a01dc392893b17c120a60f195a48fab17a41d4958a8fa71ddc3bc90530f0644348f446258dbe15d466f407780ee29821b6d579226a1892181c6b9033a15c41d181e30db242741ec91090faa1fb43f787f102d6059c18187d30fc21e0c820883721120db41dd8b1b22821bf48a391a700b602a434585fb191d01de5ef8bc5074620a414e8a6f13ae55e43f787f10f0620dc844862517a62fac03b8bab228e469c2f480750e5a275c95981eb0dda0fccbd48e65179a11f423d84310a6211342688f38971b15c47e9407794de275c03b8bb894df0e8c5d5902118612566b48844925364a22414c29d1f1620a249dd79b177120a614e893b178a20a4396895917bd290e268853492b30a7436186ed1702256452181b303d6437c82884d10d5229bc29a8b8d198125664eb95870d860fc437683a32af21fbc3c1862517a62fac0d981eb21be5ea4828965709a214d465a84f309d65d646048c11253625625f5c29d04492e060ff822490532f1449d882917c124f6b468fb090532f7c10d8b2d127a20a41869051075206545308bd30c3a07841d18c7d02ca2facb628b8097d70bc47fa493d914229848468b9b127a2faa7fac2b701b618ec6a8814d1c992fae186958707e21bb482883a9020e14c40d781b50706097c49f848728463c84869953d2622051c0a0968d049212e4aa58298927f45ec3288c7b091218147fa493b97722f7c5f58c31178a275c03bca61127624fc03b4c6187520e2c689827904e239a25e2c29d178930c610d8b2c982715c4b5190ed2bd52fae14e8bc52a6e29825b8c48d0c2d2dbe2909212967f1afc1c34aa78486471c552d34705c907ee92c81fa81b303648bb4a7d8d6a13c430e86d70ada471214ec29d15a121f6007974e853b1cac5ef822313ae0a743118bd2900316642cf86508c471874278887c8993157c2b083ce874f41043c18622853b1cac11189d704420e9c14e8a2f212a2c3c573839b082a1ca4208841716221b5c1f5904b1d2604bc723429d84420a740c683a7043a13243948b3e89930884b7686a9043a1ca42648aa52a364b546098541100113260f084c9210e29f48468bea853b087459683a70e5208741108aa718c22a9496a8c31053a2dba553c1e117c2421c5d543a795a22dc4394821d04420e9c59f8bdf044220a6530908d173513268518aa6874f2f7c10e8b2d07fe088410e822313ae1ca41d383ed20ce417418690d717c21b5c0f08a61213620a415390af179a13245ec84871e3a4ebc08b44c989d61322857c19909e6153c5ec825f200a1aba5b8cb711771429632f8e5896df1ffc8554b3f96de2cfa851d08d1829427e0f99111027940f6208903c8997191c265509b8ae2591c86495f096e30884394821d17c22984a5c8b2c96df2adc5218b7122c22dba84ac21d156d423e06882ef2c2d41662af84b682ab1f843c1904102a9411e4698f38a07b105c729472f8e5e05e2816c0f5296940961cf8408a03f01ac55f500d81ea59227fec3a920cd2c4e0b68b129feb3ec407884b89fcb105c6db4fe181d645127ecc19d0d720e6ca514fd3abe21554b234fd1882a39127e6c0d103e53f0e431926481930fcc37681eb0a6214bc294978f21b901de1d195790fe2422441b87ef20821e0c2b886d90eae1a1c8368b1b0dfa05ac0b380c90c363f0c34594830a4a1adc03b900c9f8717b42f5917700ee066c8064fc1a03a57920aac1e31e1215c48a0916d1636449c0aa4fbd9d7e37cc1658d5a9f770bac171963729c93ee6a0693909f5f4d0490a4fab8c8e1b5c2b6861d09025d1440788752bbd1c461f4871099bf1464240979289a301b4294856509a2337a03cc07908551ed611a822f1d0105c63da817114513ea66988dc7058636d27bfd30b090e3dfa7d2ce5f057238ea7d0c1d92e753e7e27c93132cf53de67bc8df09f0f19e43634f7f801e) (q (ReplayFast.packedGroup 6 0x7ac1f9856508fe242c5f08a4301923e3c4ad848f2bc215e44ec898f07324cb43f8840905da274c1d3958d137d15e64c989f513e656c41d185710c3a10243f792091d1a396c2bc8289050e11ea521c3f303d61bb427c90dd21a6475a485c3ff0392205a450c1eb0dda437ca269586902f089440b8833a64e109a40bc6ed03d613e486f86c30366290a0e4c21b0392205c10d883328aa28dca2a8571265a1e1443d8b29291a18745334817902e298a419c8a128aa28dca2a86b90dda06742a0933711f22c9c92397431656218c2b984e7088e32cc4194817a65a1e4477e8b2e8393086c0e4881712162eb440b821b14aa15c41d18541164207840cc8c7d210a05945d383d720f61874342948d260621ec44086b1106e1fdca5586cd08122c663358eb894cf1bf448bc68520364432485c6ed11422eb452a83a30a822c840f0819918fa247c0b292470a1e41ec8078ba908461a145d285f109ce111c7a848bb89ce1b4a40bc21b07e2590440b9051036a06bc48b88bb1216298c1d181e117aa2fac58c8b829177245c40b9051036a06541f896410dda0c3436196032b0e299c0f0881720a206bc0da83f12c8222ec52e861d24f6292458cd47523e5299e0f086ed074631f40b2907b16d6005c342928912b607bc7d881211e824c4caee815105da10243f787f1208220dc366948d0be22f2a48bc81720a206d4298819507e25904376830d0d86580cac38b2f146e1bb41d1891702ca31f40ef92bb12b6508c87049178dda143c83d8b6b083a1a14944895b03de3ec40908f41262657740a882ed08121fbc3f89041106e1be436682fb0c3e2c6240bc3f12c82228492441c9a586078448b81c914ce30bc53f906917d907260e48a63039206640f08b9d17aa05b439c856f20d50726ac381c914a615c40f0839f0d1e2974a46861d19f621d443f887b110205947b08817106e1fdc287907b23d61b34204842324da537410085f10cd612843288101297e296a67dc68f073e15c40fb875b0f161fbc432888125a507262b881e107461504846819918fa059483d8685172e523443a887f11023d843c4877d0fee466c0fc81c90812040406396ce922f4b0c96a89172b3a5854ade9798922f4cf486786ed248e4b440b2891714c60664b5387770ef23d843c1919b020215041d1913f03e60bb488b49178e2e3d0467d91cf1e220c5c48b52d5a5aa299e533908d171d4b562b8933d219e0784968816503ee1e143c1878b106e42243f788812d4e294c1cf868f204a1b3433386f8a5a3561c37692472b5a41ea961c21b165e086c51b8b1f02ab0e8c347815502da15543ad8c7d10ca47aa95ad77d20d9256e27c856512b60f42958c6e709f21a84b1f8f9d20e1437627c81eb0dda1594244848b07e63994bd49299035a00ac86e806d1e924db494fc6a32b894a761899186a4ff138c24092ff24fe128294dc83f0bed4a660c3969ea41713e4216965b22563bb40484f0da01e5a0c89549559fc20542388cf0d0e211fd606984f10ade55e43f787f50f06255490581f2a52f05f4b58529181b624ee49d95eaa4f715c406d95712c1d1e7e1ed97050f3d49667b09702a4ab434c2288fb0a4931bb49239051036a24fe186958707e20ea4833825f127d491e27c848721a64c2c0f68fe12c423ec2845c6e71dea422a263c543098d49067b090fd0a3640fa91dc6c52d0d3c2e26884890d3a3c2a919d69f1f6148c627c84d116d6589290ac1ab075a0e1a909cefb2c7d482630e881120821284919948ca4070bd44ed51fd957e434a3f4c5710fd10f3637883cd0b4947ce17d82431f7547c6a1296ab046a45628f0c1832d3d4776278922a872f1aec1f083972ce5475eb8f8f06a38b113c79050278f0641048139142a34f0f848d38404a37b190430b51a18de246828dcc0d3170a576a8d3c7ed287a1fba885c1df2cb11456b2a90490806149428a910aa32705b41c84f8f89f258dc7c743a7874e1fbcaf5517789b200a28b5d00f116241e28a2cf9517b144867c686369fa706c41778fd284c706ac18683ab28e6090c60a8263280641747d8808f04ba0a3c1c4800b0a5e51ba166c2370599445665686332d221a7c39947e5890e434c31984b90a5203d407687e509b1444e80b928b104d44461d49574a21317a438a50fd8ae64952809d01306ad098e15482a70b4a00ac3628262849f1a7c12750ed82ca2182864c181049a0d52863d12f14a93f061f08fc097f72fec1ec8beea18b0f844e550b78aba0852858c94b215f005c015509d963e42745c8943b0fd9428e15482e6a13b1ff4ba38b90a12b0ffc1f086ff1641423e35d92b4a11745e477d4be997d25bd459d504b83c20f8c8104c8f87c65d6a630ccb518c214d41eb8445191e1012765c4251d95408684781b0a02f090ca129013a2260d527fad6f5175d3f4e1f081b1080a423c3f68555211523ae1f088eb072e555a7e6cfcd03613f061ee8be49f1708c4117828e9ed70f8452a4ef5836a3c447d895fc9ddf405c2844dbd8d7615d477781a3023d23ae29d88ea87230e44ba04cdf9ec25bba65cc5372c25323e90987f098ef18c49e24c5f8a0612a2618c44709c240e260ac18118ed304623f84b6981306cc1fa86c317b20d0c1c64be1836641425efc28904e62f6636183f5285d2f3683e83f30a664372537c50114dd2cb62ca8b2c9773) (ReplayFast.packedGroup 6 0xbd434283090be213cc92b87f116fe1012241c9b128aa27b2232c07905420614287909901c2087c27c943111e2497c4e68bb3074f17c41b6c4f31d6d0a86070857100f2087c4e682a123722ed2150c079043e03844e68301288613e48f082a106da403c216907902fa54e4048848b1dda12da1b6c079043213e418485f109e63adc41f926f0bee41ec0e692da861359745aa42a180f2087c10c80e1139a0bd42b884f90d8650c45c8868f204a1fbc3ad8165201e111417a850f20f63f9c21186850cfa48541eb84050fde1fc482091550df61554150838f073e49145f980750be213cc23242a1880a1fc441b95d323d617c43ca8b5481c315c403c821928860ffc06480e123720a841848ba728aa2ca2184c1850a1e108c84c86a30d0a0bd43768571201e0c241cc8ba50be213cc92b87f10f0a215c43d84050ce619c437d83d70c3219042aa926303f2031c25c85610912399483a430985ea10243f787f1208220dc37c86cd0cca0ec474442a18ae203848dc82f507fe01e406486ed0432510c27c82a117d20e7c34790250eae1fbc3f885550eb620dc0b291eb20f63f9ca9c86bd0cfa0c24b2d94f71f6251c42b2802b018631ec1eb879516510c262b891b905ea2fa41cf868f06110a863768079288613e48f082a1201e10b483c817d03aa11dca9c844d22323efa150c0e105ea0ffc03c80c904320db4150816520f61a14184436d87320e7c5c7430985ea10243f888370d9a17c45d29455164d0a862b884090fde1fc43c1875b106e07dc34781e12686425c59c415593ca27ccba489b681c301e41ff80c90432087c4e594551355033e1cc839f13b903263768219043e510c27c97092b0e0fc436194310356177cb2b921506323f9c0c181d7071601c47d885650c1e133a058c83f2a5501e61ff872d00f2298c0648079016215c48dc815514ba0bd41ff8123044a14041509705019e1fbcabc8405071e0f5c52a9299253e1b0c0d995ed28ee0382150c3ff024608941508a730d720e64abc87ef0fe220dc84b8c8d15090a8646288c725324a7c09186c307ea06cc070c0e11e9105562b891b905ea0a840aa8a8685430bd4b8287ef204a294a0aaca69073e1a3c81287ef0fe21d6c41b81650d9a403ca6a407987fe02c40918225074601e40aa88292af21fc441b9089265a05ac2f882a117aa0c24615900f20f20594bd64309a5324a7c36183f5036651dc7a4965701c10a861d195790fe205ac2f8932d211220dc41482f502462f5418084f905421a14838907b20f242a421c91cf1856434c1fa91d6854315041d191eb285221cc0b2900f181505560648079177503860d986c307522f647c2825f1e72420455f84d080f30e8c05882f501920db420487ef2e0a2ed41d180b105ea10243f8816b0be24cb43f7970502aa0ffc0918225019213e4070929f253201e44b18c1912ca0ea436183f503662f647c2825f1f2a3ce484091fc81c313e41808be517e6480436181b320f245e48b795aa81630384058821b131d02c607080b114c50726acb955d0fde1a143c1966520f502c607080b103920a8419397050fde5d74b8187e11ec21b640f18571146e29741ed9241289e40fcb77861d24f63c241dd8483033e06841848108854315c415090ef14a50a861ed8a368393032452b40e18162038410d89d9019202c4070821b07460a844e697050fde1024bae95b107465c143f7840905da304c10d86c303663d240d889d30752090c97a887f10f61e240b5916d0bd217c40b2829913a211bc28740e1819207240704303a65a1fc4bae41c987fe08941d180c903920c0ca9b8c132e0a1fbc204975d16420bb4a9b83a3162a2ca41d4824325ea21ec0b585e90be20a6404f8b2686070e8c18183a703c20664b289084874f15c42a08b57168a187435c932d26061e1443d8a6686070e8c3618b2303c206648428c7d176a0f5c0b2861d074e0ea483d81b10d0a52ac17d948d1d32393443d866b02d502c6058821b131e02c410d89d9019202c410d82a100f227441d185f102d61e146428951235645b2150c1550746277cb8287ef0ffa1022058c0b114c60324070cbbb2a6e2cba058c0c90a8e038405882a12e0a1fbcbae8a54854329cca2a8a3c816302c452b916b14b502c61b083270ae217c429e8a5703c61b64b818f610fc228dc3cf83db289e40fc1788f090776180c0588525033e0a848af87b30f8e5cb2070c07901c215e418194552a6e3062181cb55120223fc1818b488af30e8c2f8816b0fe22dfc20140e180f21254070857880f30e8c24a8501201e10b483c816506a6232c342875b1d0e37a43f795eb00f115e6b1e8b2681c30e8c2b885f101c205ac3f8878510f6102433486fd122e1be20b5c837258e46ac36640e187460c9c2b886d30f221fc43c285792bd606c4591824303c2466c1d48deb03ee07e4053816b01c24eea2bcc87b0f0a5c022a3c1c92c8a07242bc85470be2294c347895114ad15e6807916b02ca29a451e81e119f5151e5428a410a8e29b20e4c155163e54dc5c840c9ab4e0ffc0648123044a07ac27c86ed07e61594bd48e65039215e4246848f102e20cc007818728362dac34d9075251241f2419c4f90aca123c246931d035a04548709230902f13e445088328af307ac37683f312b507261128a43102d03261ff872d09f20ffc37681c9044a)))) (q (q (ReplayFast.packedGroup 6 0x275491d81b10e1a3bec32e8eb891fb0e8c5eb87f5142217c40b587f1240640923e5c72500690c265298309098f26540578a368613294c10d830888c7207c87b430982f2263c1cf8a130fea2a6a0bcc0352f7a13e40bc90f9201e41e4216912b0e2e286cb4086970e0e12d4989802b0912055c2634179861200d44c8872502f25ef44f187cb08c6279c5cf979b09062cd47a688fd0dce05ac923881d1679279e4d6848313d51f2e4f1803513221c943e5979f18de1ad40b68541006a17c484b816b10d621b43f8878511123d3c3be95eb204a07cc88687390362031c38685230c66198c8d684608f97279c4f1803513221c944f98b6903c231bc3e549f382da00d439285f102d61fc43c295eb03e606c406396630c662f74b5484e71b85279e1ff89910449278e4c889950c0628da4cac0350e4a29924c8c179043626541cf83a31321265601a8725006a05e410d898f09f226544f189eb0be25e6c0b589df103a07ac37390d313cd26560bc821b13a200d40bc821b131e05b42f892c70fe21e14af581f30362031c3199175132a20744ea499582da17c496387f110e7480c2044179806a5ef427c83ff024605e487c900f20f210b4112912b0e2e5a0434b8707096a4c4c24481ad098f169422592db08e905e609183ff02f20892231cb39090630320bcc995006a1c944ff83a313e605e45098bf3217a30320bcc9ff02da26544f98541074606cc01a87252f7a13e4bac887320e241ecae290a908465a040f38a1508c60bd4abc8179227e1fb43f785231032414c3c181f3221a049426390bd23d230fa263cc4118ba131c86c4a15890e48ec8f74463824601f423187f108060f5c8eb4873abae15041d1868523d60bd443949ffac8a00d439289ff141e284e279956c941f2a1485e8aa093ff26544f9c1b3024600d4bde84f903d61b9c86f83ef11aa51247328f0b035d265609183ff044a567401a8725132a27fc507863313e645d40638a170d6a42f450990a117e527ce01a8725132a27fcace8a1513e6031c50bca170fe21e1420181f302da2fea50bd32d02d617c461649f3932a00d439289f313fd285685e8a1317ee420c5f24a138d6a575c8c994830be230624f9c541006a1c941ff83b32b3a048c1fc91d721521a144f986b5254a0bd4aeb8fc12afd27ce4f98d4c93ff567454095790fda1fc48298837212e29dc542914d1541265601a83ff07665674bde84f903d61b9ca2490d3091626545078cad0c661a5c34e89ff2826468498984af035a143c96d97231efa0b445774a0f8a8200d439281b105de1e7c29288732e2927fe01a87250246194c4ff8d531a9e5d64b8a87fd0f3e18cc32d8d5093ff1504392812301a206c4656868513e64a9443795d70fee1ff420383e1171d27ce74497590266467c5f74995824626541ff83b32b3a3a224f6ca17217a27ea4f2d31301f21c5caaf49bf89ca587a4ddc3eb2df926de1d49426819f033cac949938282499a4bec32b2e2d25e6272968a92cb00c48c449638dde3242454c13f1151159e2e08566845716ec115495b869253224abc14512f9141e2b58506806700cc4bc494d853a2bea043c521010d0dae0ce836a88d714f423549179f1653ca2a7c4eb0a9d242e350975292030fc4b9b42ab87520aaa47fc4f312ad0ebe1d7894c91e315048f348c7815a5dda28fc3e90a3d22ae2b888aa918b0e64b3648a185d60b9405b95e0913b0e8c51b489b87322952419c399074628ea254c0d30951205e7df847a8f8f19f47f347b39dda57823cfc3a308121fbc3f88783106e3f348d597068e5f4cb43c88efc8c070f8c35a94972ce6100c0b287f12c0e41ea2bec3e107321ad47e98545209115e6bcd8b228a8f078459844cf861a0ea41c1825f04ba3ec48d044c18d8a486a241c54103c247341f1868520364b7a184c39f2b8d06be27c93252152229cae281ed035e0c22233c53d153d067e287907b033e10dc93694dd05410c261e686c514250a860f7848b2125067e27c907b1fce5a7c35f867d1e221302070c1ab0af902be1f1839f2f3a3c0cbcc81650fe2145c83d883711c100d61ff80350e5901e61cc839f166500d603c8219043e00d405780e105ea032459740e1937627d4a5096f481935bd45d640af806a01e410c821f09f20ffca1880c9088a02bc0c283ab0a1e491421188f100ea52845978bbb07b610145e787f122aa1192057c3ff00f2032401a8219043e02bc17a80e103c6067c1ed84052b96514c3f781010f06450c5ce8bd517b60e7c1d696ad0e423a120cfc079043200d459740e180f200d41ff80c9177502be4ff89bb13d20f6c1cf95972aba0724bcc87f10d0a15bc292883720e2285484b842d141d00d603c8219043e06e4280857101c20a84b8197050fde2194402975d0612119c1939099030a1a1401a82f523721e7c5a5916b169217c4279925a806b240c56080351ec215c44d7889b113a2ee481f944f2dde1fa40cf81a1015e1cba233d7050fde5d7423382f50f3e4094599446793ba565c4d74309ae0a201410c821f09f250c42228309030a0eac2879245084623c403a846513a22c9c17a879e88cb17c429e846686135c143f7821906120bd43cf9025163d0c26b8287ef0432087c4e4959713550a86070857100f2086410f82a121320614287842308ca120c8dc8309201e2d5ca2a8c1a8613) (q (ReplayFast.packedGroup 6 0x13e406c81eb2552159410d847f0702274c4e590c50ade3dcc996888910261c4c33184a087030e8c17a8f73174e13c491587ef0ef21d9487293331dfe0f5c8ff4303867a15041d18035019a14440b283030e4a0e045eb856f09de0f340f192b5203a41b48b28beb16a21e1403a81b102d60bec3ea43cd806a0f343928bbc89df0ffc1124381806a03341818725079a0cf41d1851102ca1a8483c88fd0fe257ac0d886330d120e8c1c089bd203a28021c0c7f112810c0e10d8035019a1c941818bd70ade0f3419e83a30d4241c42118511030e0594bde838109de280483687830fde21ca277c3a301a613c441491df12d61fbc3bc876521ca4ccc0e28eff07ae065460f8101208d0e0601a80cd0e4a0c0c5eb856f079a0cf41d186a120e2108c288816507022804508906d0be212a60b5878487030e8c414838118810c0e01a80cd0e4a0cf42a083a30a220594350907904360c0c0d882f12bd644fc3f88525106e1e7c84b8a10860700d4392821b13b6033401a86330e4a1a8483c821b06060cf41d182f508121fc41d4816b1d1a1994744430386060cf41d189f7142630b2181c3cd067a0e8c35c83031402428462043cd867a0e8c06680350a22061c350907109f23c6c39284a917ae4a1c1e681b10a1a2fac0ef8f8c879b0f3406680350a22061c3508f1b20e212a494387252f7a13e45d791d1061a252c84543cd806a0f34392833d0e5e2cc2254c3cd006a0334392833d074614440b286a120f232b447e81b10fe257aa1e6c035019a1a8478d86190e4a1b9c19e9071084613e406c81eb25522f5c2b2821b08fe2ebc2b7932d102612a44ed438180fa13bc91781c0867b0cf44ca80cd006a14440b286a120e213e43e585790c0617b436a83cd071e0e641c081e30dbe516c1ee88870fc60ee417f9424870329cc121809f05f65094147829907020dfc7a246d5830e1a84838905f250e58fc36a881b071e093c17f8a5703c6516c1ee88e290371c2c85e8a0f147a14f42f883e322a11f2e19e8995006a033428881650af2180c31985ed0d1303ccb54460383620bc46479791147917b64ca833d08c115e619e899504361186ad7979114ad0f3685e8a56867b00d406686a120e23c6c4ca8511030e0594bde84f9079a4a1c23091d1061a15e41c793b3045e422ca4e8c8f067915e64ca8603067b0cf451b4461819a00d428881870d423c6c83883cd250e0cf430c89950d6a1c2c211817f2f7a0ffc23083991066230453c83e30ade49fc53d8225013e49347934461819a00d43508f1b20e20f3419e89950846295430c83e114ba15bc51b81e1211e42ec8e496d10cc6203cadb43cd867a265401a80cd0a22059435097bd195a06c417891a7191e28ec4598178867b00d406686a1132a41c4211851102ca4aa406c821b2b5e3dac52a8399080e29744c791dd0fdd05e68e88511030e1a8427c8f1b25623c040f78fb10d8a114ca7e40d983d64ac2066c0cd02f203641d18991006a1c940668b9e82f303340bc80d90746086c5cb87f513910c268ce83d081b3294c066c035061205e419e8725079a118406680d9208a15e2263c6b5103503660b68541073e2f5c2b797ab0ade05b42a0839f16b241b4875809f0f021e143c18523103205ac3f785e9204a410c335866121ee2db2066c461079a05b401a8309067a1c940bc97bd019a411406c84c70d1217b40d84689873e4a422f6c09f11f2235427c82fb0bda1124a5790431e4e472c95081412ab6428a2f6cb2b0a8f194c32384e31d75131e19e83cd019a4254bcf40d9a08a2ca2066c309079a05b42a08035067a1c941cf90f902f25ef427c854717ae20dc844816b265a50a488f81c1266617a42f585ed16a21a143448907120a242403a8195032e066c46a904322f22db42d284e323f617e406680d888c30cf41e6839f02f211848228b290fea26aa230c3cd02da150401a833d0e4a0e7c0bc854717ae42243fa911f13790f36263833d82f2086c1e6833d08c25e6c3e589cc9037120432384e30fa64ccc29190f7242e594c40d47cbaf360e7c3fa8bb488c30cf41e68309043600d42308725073e1fd42b7816d0a8228040f1906d21d645943c087850f06148c03a881902d61fbc2f49025208619ac33090f7143111860bc80350e4a2f5a19ec3cd02da1504184821b073e00d487c81792f7a13e40f586e708c25e7c8c983d71cca1f2c19e89ca8f970f3401a817908c25e7c1eb86b509f21b9c0f585652bae5c1c34293250991118601a872504360e7c5eb87f513b50f3610d8179073e29743fa898e867b06cc8bc88d5079a0bfc9928685067a4a92184c86d08c20c241d187cb1323120c58f486d88c221b418447cb88c21f2a436c7cb0d6a086c5ca83a310d742844e447cb806a1df63928b9e88c30c244c8979f0e161f2c63789910d6a0c240b68541074600d42f8909702d621ac43687f10f0a22247a7877d204a443439c870d0a46198c32e84611d72108c4f1c70720e1264601a87250f960c240b683a30a8e23f62a0908902d6447c2f88b688a8f05e45eb856f02da1e142a381f68f97086c18483a302f21f2c47e86b52f3626444eac9cd21422eca4c8c30902f21f2c47e9789006a5ef41d1899113a21fd45e54991a3260e8c35a816d006a13e42f88a1302d6272c4e987f10f0a222440e81b311aa13b4af59025221a) (ReplayFast.packedGroup 6 0x187c5cd88aa867b0ffc0918b8128aa07fc2b5891f002e46e45d3833d023a2ea41eac4eb020a365a0e4c0af039205521cbc5390d1a40a40b2856b204e450c3f787650f0a1e2c204882b11020e3c28288d903ba126c66e4391ab7e10220e4c38503922ef21c2c68d0ad6582caf78ac110ea049c66f41c980f22e7c1ff812317020784a2a8baf075614e4346902902ca0c340e482ef2d860d520e4c3ff02462e0403c8b9f28e60784a2a8baf061a14e4346902902ca03840d58017129615acb5096b5012e2f448588fb1039200d41c28bd7234a20f21c2c48b2495072606380b72c2e07e41eb878b07aa2204b6d4155815e055459782f50432298c4a1800c83834a8495197a0832f05bc1d1819682ab569c05781c905ea070410c856b02aa46e4594415582aa1b0c0e081ab00f215ac3468219163e0eaca3694351646078c36c960b22d22b04ae6909b10ea059406383d7162a1f8407090f307160c4412f827118ee515a0aac2f503820864346856b0a7205545a28b7f2b99072605795a70382086403c81c921f62c7a0e4c2f503910cf629c868d02aa048c2b5848703b22e9438a89591e3a17cc2fa84fd0b361af4a4c909320c23ec20ecc68d0be213cc3b78423096a1864ab441c98d1a14e40aa8b2083834cac51b932b0ad607048dc8a5c838307040e4807903b20fd40d986c32cae4cac346856b0a72078c36c960b15821d5c84d887f018e0e3c524882f14a6005c5ec83870a0a097c188842318ee12f20ecd32b0382295a0e4d32b14aa0e1452b41c18d1a048c01a86ed03d607045f081b30d86437c35484d1198214d20e0c2f50a721a340aa819ba65629520aac6b9073205520cbd0310a4a438a0aad1010d9d00361d1816f0ad614e489f84090a4a065c0cd87ef0fe2438c3c18f35211244dc34881f30a0e070422e800c81b34cac5324079806a01e4066c87100ed01e61cf8035019a01e403b8175220e3be441885250e86036439c81550432087c1cb415582aa1c94523415584361c944ce40d9806a01dc883882b10f60e7c77c86b9216a17c40ba87d10b5a033406c83270d52087c0dc8693073e3a446e581d91a3600c400087470f3633cc34a83ad13e9036619380350d5201dc3498175031a372a03cc39f006a01e2066c39f006a01dcabc8999220d02be01a807680f31ad477c8076806b00d40669125015e15e41c880af00f200d4066912505ea5e445c840af81b202bc06c848300f20334ab3821f043226c206cc0350e4a033406c821f073e01e40aa833d14020724aae856f0d0a41e44f6433d82aa0e7c01a95790fea1fbc19e8bd682ab033406c821f073e01e40aa8a1114020f6cacb932f2f310e5e39289bc81b300d406c83968bdb1c944ed450d835613e491d88d50dce478486984871e023ec425a84b92d6a219c656935880f3143401a80cd224a01e42bcc21f139114361c880af019a036403c821f135501e61c880cd00f24a5c01a8725224a0bd4241850d07c65e5c2bc85ed0c0707845cb8b9901a613c4050978d1e4d17b63739125083a246c90545798af20e4435a850d2f2e120c0668079035600d446a86e7224a13e45cb891b172a005c5cc856f0a7a17c491d904b1df63c6c342869d0d961694431848d055246f49454579872214340f08483019a01e40d5803511aa449427c91e10af1107620e89e3288915e65ca979707c60bd437384f31236005c5cc923b090e4954780917509b2031cbc6450d806a033489280d909062c7a277c6470ce2214c40c90532661120e1c880d9073e02bc3fa8b2905ea40943f78783006a3c341c8839f142602bc06c8b2687230e4401a8725019a0f3610f89da872f1c945984391806a0334892877d05ea00d4392839f204a1fd43f78bd70f063c3401a872502ab0e7c5098bd080f3033403c821f006a44940aa839113ba1ff4b7a4391819a01e410f81552e92272a0aac079006a033489282f52dea2e3c0aa807905ea5bd41cf87f5174d055603c82f52dea00d40669125171e01e417a96f5006a0e7c8128a130fde1e0c7868ba480f3036401a80cd224a0f3403c821f135901e624186b5079a00d4066912501b201e40aa821f135e0f841c8885102ca1fb43f8907b20a620dc34292ff0d9a44244dc415589060f341cb8035019a449406c821f00f205544d789b510a213b4add4483806a1c941e680cd01b2087c4de43cd806a0e5c066912501b201e43fa8b28872f033406c821f1356033401a912501b22c7c01a80cd224a036403c82f5204a284c3f787831e1a2c9a19ec7831e190c0e912850e82f350842b0941281b30864066c33d07460c0cbcd848301b22c8c06c8035019a14440b2833d06060e5cbcd83a30d425ef427c817921f241e410d8ba1036645e41e681b1138624ea1e6d1d1124a0e068ac921282f3036419e83032f361ad41d1821b13a9036619e83030746120c06680350a22061c0b286a12f7a13e478d80d902f20f341c0850d0a2a182c1eb905c879b00d406680d90a22059419e8303072e0e8c2418b20872f1ad42a08f7307c24cb496b88890e861c4c437866129050e0618691d111f2422a0bcc0d9006a033435090711e36170c19e83a30606120c35a851102ca5ef482f8cad036257ac28a83970fe20f5c41b9641212e05e45a440d9806a03343508f1b0c321b9c19e83030d6a41c4211851102ca))) (q (ReplayFast.packedGroup 6 0x180c06984f1172a17c4ac886851e361864a4a41978a720f8c3198cad0d0a2e642439175096a03d4211924f0a0a5a4441386412871017e27b83e303c20e6484788f32da217f433b805e82ab15ac2b78bd2819302ac3928155006a01dc064800d00f227ac50083db2ec22674901819683931a14a884197a8aa27dc2b581e1080a1e543f787f10a4614943c1883722aa07dc0b280e12b0601d40578a1082ab02ac39280c9001a00d403b856b05ea05545eb80d3039105560cb82f5006a01dc2b580c9001a07840ec8155204107662b5800d015618cc8ba80c7039329845de419781922f7400681e12b9605561ed8bbc819302ac2f6803500ee15ac29c800d03c20bd40aa80c90362408406895f1032e0f5c3c28787071e20ac3dd8259061a4174809829b0599032605587250dce00340ff83ff04b20c348e880c9071e0e8c127894b14ca005c13140c984b202ac8e8830d0e4a00d403b86e7001a07fc1ff80c91296299400b819b8756066a0aac0ab0e4a05520cbc1e12bd644d4af84155801a0bd47fa40c9801a02ac7898a3501a61a146568bd6801b032410f800c81230bfc809400d870a00344d58385001a0764048821f019102460488399071e032401a80770ad60e1400680ab07fe05540cb81b105fa0bc472b8c9711ce26ac47c8b210af213c40d5830d23a20f5c5948c1526de133a0cbc0ab012205541cc838f0dce03241c2800d0e160ffc00b88f916420c341e640918192087c0aa80c907fe02440d882f105fa0ec47224091832e03240aa947301560e14373803500ee15ac006870b07fe26ac17a8017164e23e40488b2903922c8418683ab079b47440cdc24f04c5065e0aa80c9006a01dc2b58385001a1ad484b855110ca21bc0d88f350fee14e44d590e5212a0c341d59016819301e41c2800d006a01dc0cb80c90ad6066c1d18a3d03c61b7ca2d83dd2f22221c17682f10f061f8c0d887730776090ca9d419b870a00340cb90bd1645065e1c2800d113a065c05581b102aa00d403b856b070a003403c95eb0fda1fbc82987831e6a28dc0b7819b0a2a141c0fb910d03e60f5c21181df23d2031c06d9057169a41dc5944197870a00340aa8a37006a01dc1c281970d0a003403c819b22222c820ecc2f52f222c8a064d467019228e20aac385001a0f32048c5392d5618cc34292a510ca3cd42828423096a12f424580f50121003610c821b03b200d403b81552f36248c4e682f500190766055803500ee055403c81d925521ff44e489190019076603c81d90336272a0ecc2f511d62474006415584361184055807902aa4aa45294155913656bc05586e703b200d403b853900f2296c529898f255229547b5857d210605544048a5f0d0a17a465695188937139c27741d9843600d403b86b5015607640b783a32f36065c342849b0aae154484b890d036221944fd8f350c665aac283855f23c5155e24d81d9074600d403b80ab0aae065c34283a302de32b448689d28937126c0ec44ef8be213ba2bcc1b1204257e42aa94f10fd9154635a855083b311840ec80ab255200d403b85392b5e3dac2f88a55073220220ecc1d907461ad403c886a8aaf1ad40d88551a12e1cfcaf5449b8746119635a90a087c31a14ac84385870a1c9405543859662086c055872507090f3603c8b1e870b0e1410c8b30870b0e144ed43978ab6157c37291790c9e49721c2d203006a01dc53289490019065e2b5819686d713c46ac433d879e13441ba853484b302ac03c877c84531a14ae1835480bf423c4dd85d1215620dc35a85390d9e36f4348841b00be08a43d682588393034c1f0856b0a721ad4abf8809080e1fb43f790530f062044826951f0aaa154432c8c5f21a9066e1d1979b0a721ad41f088eb24520dac3a1888910de429ca8f40d98a721a3477740c982de0e8c28a40ababee02aa057c5390be246cc23240ab8156087c06c40ab8192078405580af0ad6298c0b4c16f20d614e40b795b8819302ac06489d90156086c59740d981922764055c0af0a7207240f0868d20520594a2a80c900f202ac10f80d9139627244e681ab07560f6cb0587e910ea21ec17f95831ec220dc4e890232d2503660e483ff0156087c05780c901b251540ff807913965c244e440ab815e03240e4853903c21a34814816902e615dc995856b09ee066c45a88b914ae253c36c83db2c16155c56082f110ea02ac7b087e1250a0eec0d086010e6d066e1ff81c9170202bc06480d90a720784346902902ca4cac0cd86c307e207641868017116e0ea47c290512d8a435c0ca8a490c3e1be443a887f1ec21e24100960f02022974790893e83b301e4529419ba8aa066a06cc3cd01b1072605780c92656072410f932b039208644d541c9931e086c51b415587321d04aa640c985ea07240aa80af03b2032403c8b9d03c2048c2b5803512862eec00683db14c2298ca2980c701a606ac080960d17aa3054791898883b307240aa80af03b201e40648943173a003487d8a6283b32f8c0e4c155015e072417a81d9067a07841ff8123170206ac36183850a721a34814816500f22e4407080752b062ecc2f884f318c10cf60ec838528aa2e820ecc53903c21a34814816507fe048c5c08079067a1b0c87d81ab286a5ac41f8965703560e5c29c868d205205942b58b972b02560cb5a8097172a00ac24581d88907) (q (ReplayFast.packedGroup 6 0x18922abc1e30d6a00342bc84a32142313483c8c46872700341c989f88a37003461e81e308fe41c4211907b09f206e40068a090946314483c8557189647d496d85f109e601f4690416b80f2098c0dc816b031a2c4a254c4f300fa15f20b5c00d16f206e40b683bb080a0e846dd8717043605aa24bc647178505ae1d0857502da00345bc816b13f21b7c00683a102da3a242548a052bc215bc6a684970a3512a67448dbb0c665aa474680c70cca12a40f9416b8d6a00345bc8e890d7a1b7c0b595e11a9a034c5e0416b9b761ad431996a91d1a031c0f987810f0a414c949816a8d7b428427884eb186a30dc61c86330d2b121ca104405af7a06cc37381eb11aa086c1f790df28261012348c56f0a35128e2b780d3228613c4251468982da003403e8c35188e14642bc88870a8659e228dc1e302da43643c08785104a422428d93328af313ac3e98c8128bd155eae291d8872713e400686b5214230d487c917920f2169461b848d098e30e203cc16d0372003403c8b65168e0e4c1d981b91b76063474481c5265a1d0c3c2888910de44348e083ff8cbe451a03cc1b907660e8410d816d0af200342ab81eb037200346dd83ff07ae1a244f78c5700f11a2600686bb139e01e603c8e8887ff063437383cf12164c9203cc07907fe04b48a7457982da06e40068c29072636ec0c68c570af2086c5044579801a42847448c4b09e24cdc62845578aae1f6c5d14557801a2ec206cc38501b2155a184c6f10611036610e868916822d0c2b880d90d6a1b5c2b88541044626b42bc91b9167641e4216900f0d0a05943ad915f110e17a48fb8f71167915e611189ad0d6a1b5c2b8854103722ce403e8f4d22be13cc342857920f51a2610e8523165d036614e816f01b119de35a92ce8ce3432c14e4603853a063493b460182ae42a22fec00d178d17b62718faa8afb370c2bcd1f51a25155e1c284030aa3133c0068c0718b2148e347816d0eb621943bc91ec89df45349968888899f00348b08bc687ff1e14444870e870b0e141ff84ce899717c429e84f30d6a132c40e844709de455409584688a3f13e422b84f3016317c40588eb68a2b1ecc6ac43ff8e560ffa267c72b04b1118629e90970be20cb4365440589a20f441e78f4905524c94362911c83f713c45c281fa880700345c943ff8432098a1e6c68f0ae240d21ddc00d17910e1639682ff843a088451b42cd94c62974311898e84c700345924259801a2962114c6c51271076602684b483930c348e8963f2eaa422a0d0cf11296d066e0ce83a3219a100a0cbc6b907321b420b9c6850d1a426403b4169890e4c2c4aa40cb861a405a064c6590da102be865807681571b2472c4091a50e0baa03fc243118501e674282111b1d017e38382e8806b016c042400d82d200d400680c9043e01dc2b581e101560f8c03f805f03620bc40ec913328a6585c32086470202036c54496ad150d017e15b807900fe003405580350192087c03b856b0a72017c1f18a570a3e1f9c12183a90121017e15b807900fe003405580350192087c03b805f07c615ac29c8a730a3e1f9c85e82431e6a0bfc1c7901280f301fc00680ab07c61ad401a80c9043e01dc2b584f703c215dc03c8a69117a22fc36f883480ff003405583e30d6a032401a80770ad6048c0f0819703620bc4b349133191e514c3ca96170fe2191c0b985230342032c06d883722aa04243ae87610e921fac03f80af09ea344c0a78e56832f003401a80c9043e01dc29c81e100f2065c529830d048644441d48228832f02ac00680350192087c03b805f14a902ae05587250192087c5324169806a003403b856b03c205a2064c00d03c200d406483e3032e275c2b5819b039206c417881d928a644ccb0b81010c82191c4e196ad13f90726064800d0336072401a819713ae017c1f192810ad614e44e589cd131e147c3f383ab0486024679a809083b30f8c0f086df0a3e5e443c187e30ee60aec1dd419b801a032401a819713ae0f8c940856b0d6a07841ff819b03620bc4b3494530f2a44cc64796170fe2148c0d0864702e6032c06d883722aa04243ae87610e921fac03f80af09ea0bf472b419b819200340e480ab0dce00d40cb89d700be0f8c940870b03fe0ffc4e591d1061a225400b819b131d07260cb80791391065e00680c907c61ad438581e1015600d41ff979700ee0bd42b592812f22412c0cb81c903b2098c5db81e103fe0fec52b8bb50356034c2788c151ec6040412c8bb3087a3b2a131c56b0a7218cca228bb7090e45d425a80c701da03d4211886102ca0ea4121950f294a0d54342924f061e49f42f489c083b3003401a807705ea5e4402f8ba08393065c064800d03fe01e484e419781560324006803500ee15ac82583e3250214e40f082f52f2e1c2c0ff83ff0dce065c0e491d1061a005c0ec83a922224dbcb62868502ca4e64499826314b9076618691d10dce14e41f186b50e1607fc1ff8cad0d0a1a7cabf838f03b24454320911283b3005c49b826314bd07260cb80ab0192003401a80770ad6412c02f83e3250214e417a97970e1607645d481e1174e295406984f107623d8c0808259174a56440e48cb884b3028479341d98c6632b43428ba9090e445425a864108464a2cb15419781560324006803500ee15ac82582f507c64a04bcb8079032e1ad43858a53172e) (ReplayFast.packedGroup 6 0x10120b5c72b044606e499e90cf02da05ac0cc81b903c20e84a6c8739072e1a143bc83d70f0627645d69143035e2f52202d4b917750e4e5cf807900be0dac846839287ff44f414e43938e56088c50e83a10726105c7e843b992b64c921c9c1e10a8233d409381311e2d0dae03c805f07760e4c1b5439783320784434977b0a8a452a1c9c00d17260e4c89e8076872705b40cc81b9001a133c1c983d707421ad49998f2b0fa61a145e1839707d22ec21cbd0a90026008483897bd09f21b9cb2081af0e12556c94343938332078443485450d6a3c3a1b5c07900be0eec0dc800d07660dac5f3839b2392423c43183ff1d110dae0b683a10a821bfcbbd4207882a081a166c7c720f5081e2088e8482d7078405791c90f02443202fc079059a1cac02f40af87d65b4202fc1b1040e0eec006825900be02bc19e816b10e20daa19ec21f13c105ae0b581e1001a087c4fc8a0529621b7c1f4856f110e1f8c1dc94b1111220dc443878303c24604893839720d905ae27c81ab03c2003410f8633288a228c4fc86b529621b7c1f4888711121f8c41b83b908c205ac50140af83c2003405780cd17e2300c35a943b0ad648843c081f91802450c063966117fd02be0d581e1001a02bc5f8943b0f02450c5ff83399e1a147c5fe40af86721ad40578393080902be0d580af067a524c0f0800d21f252dc2c386bf08ca450c3c0943b176111964b98c370b4a211c2469550880b07840068c45095230d21c9c00d0a7a17c48d78bb0867318cca2284f90356003419c8393090e45d4a1084b5018e10dc28f8c3512de0fa48c0943b0fce2854431878122ae07cc3428397865647aa1c9c6b5001a30e4621943b0fce218c3c084611e1a311a19cc6b503c200344c0864724424a3c49792390a2e207c431878111163c348f48c35221a17c484b83390d950cf60f0800d187212a462640af801a49cc9108c3680bf100c0d881e100be02bc19e88d50dce06ac006821f1146229450281790726524c77d87090d3a169415482e905ce09fc38a8a0309da02c21c9c21f0a8e281a058c4f908ae02c219ec6e7001a087c3199445195a228c34286b50726280c29e85f10d9620dc40e850d140d017e0f080af00be06c20bcc4f90f65017e0d5851f02f2048c0d581ff067a0e5ca4984652cb652dc2c38405046a008c11782332bc2017c4c24405a1f2235437385a52a120aa42468de71e3a07bc848952105ce0ba413f9042872f00345e1433d89d60cf20bcc63302f10cf609181ff097e0414abb417982f206ac006851f177d081e1dd81e1001a0e5c19e8be707d6087c4f0977f23925b445ff87810a8a18cc0fc8207018e45d4600433d872e0eec202833d0199101610f81e1001a036406783eb0d76472484796d111e6218c3c08545224e1b3432390970bd2281c38a8a02867b0784006840511a2081c19e84a308ce308c60b84a99a02450a233c1e1001a119a251c00d0c66128c61086951849128e0069149239230d43c08f0c867b13cc29e85f1235e305c19e90aa88cf4524bbf8c36880b13e410f800d0dce10142338c2301a613c428a446783c20034bbf8bc0880b1b9c3198cad0d0a05e423281e1001a10120bcd4450dce05e41c94465801a2efa202d1e1288a14f420289530a3e0654487854f22ea3092202d1c91f850e5e1dd81ff001a29ac53a83b3072a0fac1fe8e8482d743e40b58393a41605f480742cd80f21cb41c9822105990cf61ca86d2859b294c3968a49059a088c4c742cd94c60784865829d04c6295c0f090cb053a0e5c1f681e1033e048c166419f8ae24cf486784f9035e1a14422887f0f1207dc0b28fe7201e5a7c33d86790632067c77a833c872f4d440f090c714fe58541f583952efe42ac8e488f31e1e2a8c41b87810a8a07dc893816524ca403c23343938e5a08845324385818e108c430436b843e275a19ed2550a69098ea1d970281b329d410f89ee80f30364395807882d745e48ac407988060e1406c826302d601e40b681b903660dac0c68c7f0a361b9c0f5821b07de0cf486f436b843605ac0068b79037201e420297bd09f206cc1c7800d06d643e48bc8465072e281450488a313f215bc2a0915907261a14952967910c90e5e1c784a9036613e48bc90f9071e05b400684a303c61b7c2638449269e0e5c1c9850b1b8613c45e044c78a8206e4bde816d001a131a251c38f21f206cc27c917903725ef40b6800d12be128c61b9159089213c41c9934f0a16370a232d0f92f7a18cc807907908ca5a0486844a9836613e48bc90f903725ef40b6800d12f630f48ac81e307261a1434b87070b4a11945eb91430f0a20dc84491ec88cb10b48e9436b801a273c0b684a908ca06e420297bd001a25bc2ab857913ca3114069836a8af313e40d98633090e45d425a9313086e2854105820d2639155e006816d0372311c34484eb0af912a60dc800d0952312a28dc0770cee00344c58c3c898f146c263914312ea1e148ac883711c20e4a28dc54103725ef40068973189a456432383930d0a42b2251c00d1872131c61b4393837242a40f38de708fe5ef400d802120f641c40288ddf004e108c27c81b302da003428d85750d6a0e4c0f186df0aae434c91d848d0b4a43e425186911409128e00684a3214231122abc1e320e2108c0068557140e146444488bb140641e4502856f09c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x384c2818db28a3f336409a8d128a373304658850318fd145e3d7956e8a2b255c755450d88ae10fa267c45708b6487475a412b826e04ac6cb44c78246045a0bbc1bf02ed039615f80e4895317ec1618fac88cf184423344a380b204b4084448381ca4bc49d640e5806e0392233c2d1257d037e01680a72dc6556406f4465806203744b2446186ce45fa20ecac9158e0f6456243ff95920f7e56383dd15a90eee9f78ad486d7184cabe419b87be066a19ec9a10673041456742ff94420e6c56242cd8c1653e407f82b484b3400c2b242178d1a25320ffc68d293d07ee97a891520c507e60fc81b10c422c1a0fcc61f251907ce0f29552833f53e47d1416d8b1a166c31b40fb801a15bc2b88c4e81af15c430e80d303f5017e066805f0e56100a03cc2b71e361c24b8692ea80bf017c03c80cd01ae03ea06cc189239e53b206bc1b9056e1cac06b818d0e2e07e406c819f018e41fc10d816d03e61e148448837001a0e8467a92c723da17c4342825881b3053415b81b9031a36bc38b80d9056e4d8c31f8d5f1aba0e846a682890cb23ef206cc1b9031a0adc6d780db056e4d8c0c68717001a0ab49568f3f1e36379c6558bc081af05b406b8db701b201dc10b82b71b8e0b1c16482bd1b625bdc6da804b19f202dc78d947881b30adc6d7907b1b621c1c1638dc681af048c0b680d900ee053410b82b72dee0bfc06b80db225209fc13e82671b8237146758db308ba16ac02d93aa81b30adc6d7814d01b103ee03c80cd01f6017a0cfc2b7034e4e44b6f86e72e1903ee0b681b9033e063403b80fb1b6e07fc6e382178e0e1a4c6e541ff856e0b1c16482bd1b625bdcb9e8db4833f05b40dc82b71b5e067c06c81f901f64e420fcc4f90e0a1c1cb1b9071215205647ce821681f71cac10240d9a0f61c1c17f40cf808248d2066c05f00f2036411180d9019e06e4066818d053a14ec2b5816f01f60b32066c0d903720adc6d781f90e2e476c066841703fd033615b81b901b207e438b91db056e36bc20b80cd27224ba4ae296e083f30adc6d784f920f63f9ca6e867b23464d64157936281b300345c980cf837205b4067818d01b21aa46e580fb0446220a07dc2f31fc903660dc8339019f06e415b8daf0aa2088c06c863b01f64e4420980cf037205b415b8daf0c76088c07d82ff0e2e07e49b140d9837203642a84339831a05b400686a90bc90bfe6d88dc7059634c2166c88313d63bbc4f442b1ac6e448212cd07916b507fe15b82cc83f353741584175890e58ec869407980be01e439582ff0442294c0ba82b7044603ec06a863b016235720bac1e10ce2036615b8daf0446105420b80cd019f4c9473a40cd856e5374ae091a326b24e42058c61f0c422a8a03cc07900be096439681e1016203340aa8077019e087c0f0800d0776036419e8bff05e61884939914309e230043c38769102a21649b48dcd11ee01d4aaa8bfc81b30eec0f081751ba1033e0068a6b1ba62a42066c0cd043e0adc27c81e1001a2a44310856f01b607e43c0943b15061b9c7cf8d5d0e0e58dc31c8f8d03da42a2066c3bb056e03ec0068d59019a281431084ed09c635745018a072c6e48dc31c860924b903361dd82b701f60ffa058c0b1001a03345c940b18e5a0adc0068daf019e087c53580d901e203ac0ff8a830dce02c20ffc6b5001a0fa4a1d87e710c61e042308f0d151d02c6006821f1192107427c92471526191c8478a7511aa3c440588a8f21f202748bc91a08163139c05840d9843e232420e912b151e14f42f891af15061b9c9238a930936139c6ac82c51be1033e15b81ff0e5a003411280cf067a034400680d926b21b9c5f8954f287606543c0833881b344ac6ac84f317f9033e0ff872d044a11940ff8225056e0dac0ff800d044a0adc6d780cf0356107427c912b0906280c383862d0be241eca9581d71d8637cc19b8e8a819f003435a80d9019e4724479886322561184501446588ca034415b8daf08ce0dac20e8d3309061c1c83d8d6103ae0cdc6a64483a3c20adc9b184b92d5208cc2458f692d625aea233c00d06d644ac6ac84f3184111960f091c9015e1e042a295f0880b37d41948e7c879b056c9aa42638c3e1884627425980f2017c12c826307990eee00683ba87ff0bcc17e8d40879b003410c821f166e26cc67b8b608777034406d8a04872737dc6af82bf1c710b369c892e92c6e3dd2131c2b7001a086410f89b301a2098c10c800d043e26cc59b836b1ab20b342788b5c86d736bc68493590dc61b9c381832313090b366ac912b09e62d6a131c00d166e2d8c2b886d7079a1a3c56086fb07ae2d4c43f878903e607e40b281df059a3f9c83d867b079d085e7c68638833f34249ac816b8e0642a203cc05f00f20eec11083bb0e5629c41dd8aa90d1e088c241899c80f30eec53282171661017e0d8836b00f2017c1c9816b033e1cac5ce419f833e098c3c68b9084c706640f0816502de0a74111826320f6277c342884510ea21fc7b090530f12466c94791c3228604045fb86412d5a2fd20cfc1e1210e1b5c2b881b907fe07dc434878b07ae220442286fd0dea2e3c55e819f0c3a2e5a1ffc1e1210e15c437a81b902ca05bc14e822320f61a14422887510fe3d843c492f703f20f5c5c789c9033e034c5cb416b80f2017c1b5816b07250e5e80a919a82d742341ff816b0e56) (ReplayFast.packedGroup 6 0x2b0458d86850f020d5c3f083bc8faf4654444883721121f5c43b4a03848610541af816523320a740c38a0184860be420a937b20f2531c55349ff86be056c1ab49a9861a417483390d72dce5ba426e49a595522a2c8c58a44931b26944c689a893c7278c56a49cb8dda3ec41e8499f87d6272a43ccab3157221e44cf49fd8dae3c3a4fdc6b50d1a589c8cb49f98ab645642ef975e93ef307c9628c1c93eb1ca439580cc93e71ca4066498d931a52e44cf424d849a00444f949b5936a28f24f9d29909bd27be1f483e7155d27b6578917315e527ae5628ac707ce2b524f4c561096e0b8425a49e789b2136c227900493cb0144048494b869a41ea2a5c1050a9500860f780211295142629d850893c70fac56249df80860362012c0250032004401089c893bb37b41978e7690a728cc5128853146127669928fa72151137eaf08fba803f007c26f49d7a1223e3a4ead641048e09144ad877324d23bd41c3491792b619f448b49d39e2208a24e8c6650cd239624e4d6412981271603990ae93870b8c17582a90c6927061a3907a93771a6ca2c49b9896a4af425b49b78a5e1c8a4daca8d225e29ca4d9c2c91cad26b635c9692933b0114021835e9333005c4db49958b3a0d7a4c8cf25182a4d724c5c34b068a324a124c1810491262611a912c93032a94175497380563efc086496f8cb239b24acc9591f0e1b1c33f835692d708d42c8822f0b461a941ab49598b2a33b49bd4957802e4e5a4aac4152d3921de7ec825310ed253e00b8308929b3c1c191494b854e32f24a4c4f921a502467bb80909287078c5d84941802e438249fc311167d0926124835e927746fc4e348258ae2209249cc3a115391fa605a87e881bf049406f442188424c7249bc00d2bcd21de1cd8876854b04b41524933ab3a558a497c1b52cd5248e7bf875c91770a7445d441ba24a36ba043c41b010d0a8601182a0883f107c92a45ff804235922d0c5a11bbd127e2ff8dd48073127c01c491f849a0d7c02482e2923b121c791910322e9246655d800d16c924562fe8ad2921b08cc9648f389217005c8404909a0d60712483d2c1228124162b6979491ff1814266446b89e601f441b9155211211ac47f48fd8b124b921cbc1e1072d209636c81e3104905de017817682e31404006816f02e121e655a8a7d1575068e0ea973a823f15dc0d186b9023e48f20f2c1e515d9152e223853d0aee068c35c854b10f123e6585800d18a523de03b8b0e91d701f429f83a311d5220e7258882917f07840cc88be91e74acc57048eb89e655e485085f116de1fc2473d2052375019e0338f2090a315a4428476b90fe1dac09e48e39e822362470cf41201e2366051806380c6019c7a448d5a1fa209a468c53b02de070a460c00d158d22fe29d90f502de5e1a45ec00d1585115696d847108a922ee5b0800d156d22e629e90da916f13c42798c44916b30745a794b9186522ce95b850691571c945e348a583c22d4a451c05f14420e8456141ff83fe20ea44ec58b2629125e24b8bc8913715747ee488391064f7461442b189f20ac2441c8d11105071e27985f100fa071c84b41a1a95e068244ac28f04be4a6a445d25928091c46388921e91074f845a348778d7245c2439c00d2ccd21c650f918b144d1bce2c985950de50f7e00683de90db0034566419b874640740cd486b90ae19ca24dcacb09362b3a434c9211585218602f8ac890a70fac96648518ada2f4a423c12f026a3352422c1331a4920f652c807d177d0f8e1f18aaa907715a44e24835801a28822c7c541074606642c74833801a2b2a414c68d24f90a9602c82a4903f206c69781331b592076018845f2802259240dc12d024a35aa3f1c5b9246e1754b4b888e8c7318e43f148158c0a3fba404c17f0a211ff66be82bf1ae51f563ea8cd88feb0cd4744413f827e5c923f4cd0903e11f9e7188db50a0638ea3f1ceb71a26117475847dba2b21a0c77d47d599fe0afc67847d18faa1f443ed47dd85763562210c41f084245da3eac7d51a511f6e6c181291cad1f1e30587c710851f566a0812f1ab11f4e00c883a8fa304d40938d968f97322464b82c518e51f1e37382ae807b00f464b47bb9a62355c2818d608f67147c6818d410266395a3cfc52d03b91e5664a8c6518e51e1e6f98d5b057e38d23becded1c5e0afc6aa47738cf252b23b4c2d52819161e03789c6825704ac2c38d028ebb003cbb5470b85821c2a3adcd9b057a35f23abc14926011d262168f5c8e8302dc16a92ca8b0f161c72b473985b64a9a39bce3326ee3562397c00b1d551c4e4e7870f801a2682385c8410f3221da37dc0631e611b561b2897d0fb91b4e15b80f68d97016c2a34691a55a194c80291b70d2105c60b88a6a8d7b12bc2b2469599fe345c1618cd88c1b183432746939c523a341608de88d23177c26c4689aebe3f7a19bc3371d7919de9bd831e8ce3121c9d7463b80d62fe231cc6391d66117c688463988b2116c68a46258c4a37941958db08c4b0ca419a8db88c27583459745e59d7237c41658d588b5718449114587825a360a2bec1d10a6915468ba8f768a3f154428f45799cf237c41978dc28aaf06b410a4551826e04c46ac412b8256344c0978ce2819f033c14c454f9e220e22073c33d1555038e02580530975000e071800301cd151e0168082807b00f463945459c36)) (q (ReplayFast.packedGroup 6 0x276a00fc72b003d01969a0931305d500a68448837255d00863c8915c803f00a41108021043a036439484110132007c03240998822008406c824305f20264126819e80cb1054af6824305f20ce2014c4150042087406c872907da0c34888905d2bda419c00f96c5054e097c12e8029023d008610e806504420364121802105f21ca40da80cd09f20c7404c824d0d460a6c0d78320819b00840da88b5053a033406c8243082a0e6c91491390e861a14437835f228e2e242f4859d285506d64d28a7e835f4cdc45a40658442019406cc9f3019b2b4c010c0cd04860be401080d9049a0264208819fa53e090c27c82f9082a08840cf81af246a4a6ca95825f036a028ca3e41afa0f210b41a5838321ae11dc13c8474805357b415589a90051067e27c835f201e53bc91a80a3036a54aa066c21d08220332067c19f0569033606c8729003e088499e81af00420be420a81f30e2e033c12281891e22056c1c386b1019a288456a8ac721ce2aaa067c099019e47d444a829883e70be420a80d90e52007c110933d035e13e40108fe720f61afc65f867d0cf60e0c86b838703e60914135826d1e2211ec77695010d5e033408e87d1131907ce83d8099019e2384a7741af81b2008417c841507da590411081f30e2e286c0d78099048e09144e98308835f59040d794dd0a16570437789df122d07ceb208fe720f6163435f89d5294e3e14919809881b3087420a80d912d61ca412181f300420be400f822108220ce619c8ced29a2537ca1b941f299a159c63b9373059a24fc8068f108673090c17c841506be27fc9b98c792c6a247ca7091c683e7008420a872907da0874b2080d9061a419c888905d003e5b1412f825d054e047e08f91c7299a170437780510611047eb2080491dd60c242e386ee81b3105411087290d520a74066818d10d22882010c21d0042036408f831d0d0a090c11082f9049a026494f829b02ca1ca40f9432184860be420a83af2a564ed4a7741f383e6240c4da90ff174107ce0f990e925f63cac190839b15d6216c557431d85f2093420a8243044241c49bd8a010b2a3d741d7429b89f2090c20a835528c6403c0af952b075d07ce51288711465047e10e829d0ad203640f98165023e0a6c010829d0e5208840f98165023e0c7441c89f6863b45a44da411f83e6008406c822126e65c745c492e702ca1054121872912b20a742b484f705f2047c34294d129be0c7497d8509205e40c4413807520a650aca77822b22de159423f83210db249e455a91e915750c861cd8ade863b28cc18e9032823f008406c822103e62e249738165082a090c3948959053a0d5c4ff859d26f65a94b1a942b0b1a14d48e3952b088a186408f921901b2008456f839b140507ce01080d904421054121872912b25e0414e856905f20d541af9463283a507cb52868529a2245c00d801302c2057ca8691c70a6a01d40518565018e1114224847f03e62b044da816f205e06640ce8b4483e715a427b898d0642047c19c86d903e62ad455d84eb28bd07ce2bb81f328090ce656f839b13d9047e27b8a1f144e289429c811e86430c748cf8aeb155e216c56f431d943e289c1f28a24840f36c46f785031bf1026604c801109bd036601082f9082a088410e872900be036451083a113d6081a06cc31d15b9033e27c900f20f21c5ca6e94d72e3a0ad47f8943680430884010806584860be420a8065019e09341d7929b0bae176c46c828e819f090c17c841501b250ac47d80cf237e507c8e340d9848623345c4893a80cb090c17c8065049a026483c900f085a1044b9186ee813322844eb8fba80cb090c17c841501b250ac04c80650b1233b463c941c81b3090c20a82f90e5223345c489c70be611c404c8c79031608ac7c381570a6900862088339082a0be4394821d003e0084a9482210642091c1228853264e1f8426483cb24da4c8416a82d701b212e4a80432180ca0a6447d9235019e16242ca92050642270a19cc02124de087411084150e520ce4414829c8ddf13244dc83ca867313e4854907b107e54ac00d92e68643004c0208321099212da18ecad714461f5c56b83eb1559008620882f9082a214c18e8faf04424c9c27c96f10e52087400f802109920f2c3018fb1022e0f3c78e86ef1fce0594973931f05220a5c16b8075284203344d08a2110f21e042a092fb03860ce456a94850eed214e14e84150e5208741108829819a214a301c09329890c7620882210c0617d42f98729043a007c99e86f1063a0914993892113b213241e583cf01b21134a81900503be403c7a4925d032a20a4066887921d227f456a4829819a1e064f18878863b105417c8729043a007c2088021063a137c50d900e8c0721dc1428245045e088414e85f50be617a420a8729043a214c30188290f012486010830890531ca410e801f07ae008441483098de23ec4184802a90a706343548ac30a7224844298a1e90ef10543948221053a063435485810bd221dc049882890ef105417c8729043a007c208831c9053113423b84230ad25c54414431d8bea17ccb2086f1138e02644e48fb106130f3c18e83088fc313e4854907b0036055c8fa931f052d1e0614e853913f62e7a2cec243082a0d7c1ab899d237e28042ce429b8db20a6cb5e916c877b267c4d5429b8db2078c12182f9082a471c17280c70536) (q (ReplayFast.packedGroup 6 0x27b615b912293d70adca6149e5856e544a421c2b71085278e15b95069237246c0d84917922e06c24ebc2b726bd275615b91b68c7f0adc31f49d3856e499a4e5c2b725c5272615b9008919f0adc7b448b3856e3d9a43bc877036118ae31581b08c5318a40d842e185c206c216ec2dd0361091612281b084a30adc12842d585aa06c216dc2db03610b7e16f81b085b30b640d840f581ea06c216bc2d703610b3e16781b085a70b4c0d842d185a206c2154c2a9036103b607681b08487090c0d842ad856e0ab231ec2b70c7903f615b80fc85d70bac0d846318c6206c2317c62f0361091e12381b085c70b8c0d84637856e18da17dc2fb036103a607481b081df03bc0d842a7854e06c23ddd6ab036118ce31981b08e7706cc8bc46cf9e6a22ca079c0f30361144e00f81b10a261b3a07bc75d01ee23b405b83d08dbb325464b82b919111036a3587e7057a233c75a40ab81565ae420686db9d1a1b2475f46d19d5a51ac3dd82bb1b6a140c71846cf87d60a72055d6b90156391228bc7a70a2d16a612183a906a90faea3587bb0592371c75a85031d8d059e75c8df1058e395a06cd401047d02be30885a4810f52e40f081990a821ad42ba839b07d602bc8e490ab25565dec2a686dd0db6218c0b3873b0d9e1b442d48086802f005c06c40c5802e0312184c0170611271e00b89f89387005cb9c49c1802e4d2a4c8c017132125ce00b8972936b005c4e4490d802e24320d0c01703411f6e00b87da8d13005c3444175802e05d22a7c0170a9d26a600b975e8aaf005c2ab4169802e05a20e4c0170391269600b91a08543005c1504381802e0e024d0c01723e1070600b81c0933f005c63b499d802e3bd23f2c0170fc924f600b893c931b005c7f04897802e225a4bac017262125be00b924c813b005c04e4959802e55ca0d6c0170359243e00b890e9203005c4804945802e506a49dc0172d7d249600b90929243005cb2f491f802e4752255c0170955246e00b9508922f005ca3a48ff802e3c4247dc01723dd23b600b8fb091cb005c99048e1802e4a8246dc0172511236600b915891af005c83a48b5802e2512378c0170de1228600b8f38912b005c79d4879802e3c0243bc0171df5169600b85a490e3344c32f8d1490d31644b11485d802e272a42dc721128d0c7600f831d0361214e193805e905318fc1744337866e37c23fccb5d001a2aca3f0c1a503564e923ebc5b7007e116498297288f934ca428942598e6a09623dac6210c3e30ba205c233046a102a3c0c00d11ad1ac63618231046a0fd40d9838c85830b04209c00d11b50b06160892a881707ac7be4401873e10021dbc233045e53d497481b085cb0b9497581b08583007c0d88413046608d4205859f045e164435886e90f020edc6f282c10c6e51ea358c233045e007c0d892e925d616442cf84130c7a12cc48d85a326521ac2205c4131236007c0d885a3046608bc11a840f25d6102c9948e748827104c48d840f003e06c4119822f25d608bc11a840b0f69104e20986e9846608d41e589248827246c00f81b1046608bc11a86e90f020edc6f282c128f6104c3dac7071ce90ede3c0891b046608d41e5822f076e104c6534781923608cc11782351c4a376c19484131c511ba600f81b1046608bc97595070466007c0d8822f25d24bac259891b0e0e1ac63da90711bb11a0665681b08cf7162499d4597802e08cc964440388062b0a26fcfdb2a161a0438442e7882e4baa0d7c1af0f1d069e0d382e70361134638386a885d30ba49b181b0893312247c684b4877b0bb41de83e4881b0af471a8e3b0d9238a21e2cd8f1b321b246cf43af89a202ec036811685fb0034495429b801a2394a4388f48347068c00688ed0c8e23d20d1c97b0c8e25d2062c233233900ae01584f9035645e2015c3af03560eb4114840d075e0bf415b83ad0d8a06ac12f83890452087c27c923b0b32165c2ca829b224a3d242ef845303460b3c16d827d04324914005817d2a1600ac1e080a5018a122c5058d13078a4fb400680e6878b35fc6bc83c51b59068e14d858909f206ac17e84990d8a3d2422992db075a097c11482950346137c10c859d8e4a0fea26fc3ad0d8a06ac12f8389045216642cb9297077e5ce417442fd843e0bf41d744998e0e18cc21f9070883703ac7b743af835613e41d7841b075a097c96d8290875f1b142ca81ab224a13e41d784991e3641eca8585e3075a0e2224cc4f903561b1429a84530bc64b6c2cc85970b2a44941d68389052e026c24c84df02fa542cb9c86e702f1137e0d584f90d8a14d422991790b32165c14d850f2a0212bcb9c8161269912660d584f90bc60eb4362838904520ebc2ca8593224a0b9c1df87f905690fb61f68e691cde196c73843ed87da199432f8e7287db25bc73543e59dbe198c3348ee8877b19843358ee4824f0ef4093812f1a9d0ef66c881351a4d0ebe319829b035613e41d782d90e0e41c48bc885c875f1c1c31981ab09f241ec838917913c90a6e0d583ad05350ce69c88fff25d50ac615896370ac623fc31b43218692270218ecfb925d50be630c87c8855716fc7af429b83065622126c70706ad07ce0f782a71ef906d64f78aeb07ca2aea0d7cf350f065d3424c8506833f078499a92f6803f088c00f411f8dd2587206cc55b25b64562066c023002a03e4a7a4099877a) (ReplayFast.packedGroup 6 0x174cb6b834709fe13f4192852d122a5a8439387b91951266e29492f891ef4be41124727845e2cc427c924300a65b5c1a3852d2d4213fc27e83250aba156c294852b0e1221e46338443166611ec3018c9504d6027c1df85970bce0854348872704491ee627c8a3111ee08bc59880530ab6566c5a387b902de105c1118411133603dc17980d118e11ee63dc8c82968f309c1cd8a96922b174c12196d68ba713e459892430ab6174c3dd801f1229174e5a385d3098a19a465a45d3966228141ac8b4705da014c27c84ff0a52110c5998c95045a17cc23d80a10315131659882ed00a6172c11784fd09fe2acc2e98c75016e42bc30180af09892d1e5988c97168b13e42948c66968709f423d4b418cb63282583c00d160d2cfe63985d38ba6325a59ec5e728212cee45e839f19512ce62f9822c86b732ec1ad8c96966b3254599cc730576325a598c52908ee0a1423a4a95853a2a540068a2e965f13e4b594a6b917a29aa574ce3505763962518cae9073628c2595ce7508051f7671987dd1cad2ca6566801f268a014c0278b278da20a72591c16102b20d6254fc8ed0176255c54f81f0962b007c395976694bf27ac52f457f830a143a103cb15040e17043838417003e1b7456688692ece29245908b270afe3c1404e8a028aff105c58a8207003e3de42bf8b22964f105c00f8acd162a081c38397671ef227bc3038a490afe1b7450f8a03201e3c14591cb1b27012c867c68a372e5e1c147e54207962a088c00f8417159a1cacbb38221096641c450a9635040d2c7e1af8b0a8d8f0df43634b1b8cbe19ac72e4207959a007c14e844328d61f9c15c8206962b105c1724b1380a225ba579cf2315e63c7a587c4d909b6113c3274b0b8b02100a580c35708052bee8e888b495e7251c5044af19d1a0b0c6a64aeb89fe05647ce4a659d5e29947424adf868e542a4e2c52d0a5213fc4e247fd8ffa34a2369c6d3016a3bb4156c705146d03fe4fc89fd01fe0ab256eca492a952b6e45e8ada95b3048c3694ac383960044b7c41af83c206bc97b49f58c165cba201c40313ea2b0a532c6c91d5129362c58a6489070afc2414797864e2932073c12301cd152e1f18ac889d313a42a5440fa71e0b92200c40f0f2d0f761ee840082ef0cac0bb48e58582239201fc03f2be92a6e1188a9a815f08cc05742498762092256bcf1905812b3697482e2931326241604acba94a0b024fdc2350cfa16920e4c4f90391032e1d480ca80f301e44fd47db8c5e1f6a4a7d641129d107e294841e8bff13fc2ff42eba7220baa55ed2db1f912aee1d48e8895730e6c8714ab7801a28c2559cc95192e0af465d4aaf83160d7253bc0f514ed2ab6189831707652aa6091939491cf121c4734aa78a7a4a0a552cb01001a3122542c34713c925ae2c08e7526460632422c96b05810b1e6448cbb058e325a093c1271a7e36040948e48822b04544a24409908a344c2048a8519c10f8e00683e315a929de12282ea908b29dc4224aa39a2e340c1638cf095431a6c84c4a9f82c20d6254ec63309792a6e059806b215d2a3e02d9007278d220647683d2881310246778d12908f27e42b247f7993a1592204ccef108d02be2ea80ae8723102437c86650cd20e42204c87b110220dc3fb86cd0cd610224f6c9ed151b0c340d84a8b93f212e2507ca0f02a1239e03388e70145019e03080669513010c47f4a8792161c8a542c12f0252335a53bc12d14ed2116b6c81371089037606e8cf2950319c41324a7f8d860e3231ecf8d0b8618f253ec17d215d29ee018823894f32b640068bf094ef33bcb6c81251a8529ce2df827f1402069a538c5c50c6d29b67558e2f057a394a086c1ad021a42ba534c141028e069a533c5c514b50fbe7be83d107de4e9252ac4bd096e1714244863687db4a748c783f887cb18cc52a43bd87da0ef433383e494cb164c24488fa94c70ea41fc4a618bce169252fca05096916a67298d55057638ba15bd6370c7903de15b80f6836316a40d84829856e20a252ec2b71c09296e15b8fb290d30adc43441f383e606c252bd5430361019603281b0818b03140d842b1856e0ac219cc2b70671033606681b086130c240d84a55abb206c24f4c9e90361294e97781b09387270c0d84a4ba05a06c24c0c9810361009601281b0936b26d40d8401f803e06c2048c0910361247615b891c94930adc5bb47e3856e1f8a523c2b71ef51a4615b86908fb71f6c0d8475d856e1d723e3c2b70f8d1fa615b87e8948b0adc837416d856e05b20fcc2b703f1290e15b8f9e94830adc9ac4a3d856e36ba03fc07f0361253e4a781b0839307240d84a3ba19206c2065c0cb036128e6ac781b087030e040d849a1934206c24cfc99f036126764ce81b0946f0adc890424f849e06c251ad42503611f963f281b083970adc0e54a33856e380a513c2b71db9248e15b892294470adc6314a1f856e4d8250ec2b72f65286615b8cf8942f0adc96542af856e0aba454c2b71151285615b8d088bff0adc2ff42b3856e0aca509c2b720e50a7e14f81b093270adc4c9457f856e15fa3dfc2b70f7d284615b8a4a919b23340d84089811206c2507c2b71fa9282e15b8ff892db0adc4b64a09856e48da502c2b72251280e15b8b7294030adc95349fd856e49c24fdd719036127e615b92ac93ef0adcb0249f3856e4b824f7c2b72345)))) (q (q (ReplayFast.packedGroup 6 0x2d6636e8a1e96af02dc05a86dd1f9527be38389cb257a5d9c43489ef0dba12cc3038499143e05644e5821f1f8a58d41a8809d029253ba530c4fd0dba08cc30585a48a5714ac5304b55840a1b723adc75b1b052d4e0c592b8960339d45804b29ae56121c08e4b27912a0f2c0f583fc962b4c4c4874307860e04740f890d28c9319245b84af39f3a59d2262c0410166131206ec03701b92ba646d917a958716542c688d90f7528f672b90a51cb925562c8859f0c6a2bc2103d44904490766395801f040e28f44aa81d887d70ce498982ea83b3088c00f841708220762103c221031a0a744aa8223003e105c39584110d520fac0ecc207058e233c0ec8a018c1618da1f5c01f04a228041f5897116512556111801f12aa28f42e285c9082e088414e818d07d525565618b150b72170c4aa49b993f226e24aac223003e0b1c20882070676233c25b8a4712a92b0e111801f082e0b1c20882e5119e07624fec9fd2c6e13e452f937d146e21a4bb38a5b013a0e4c56e865f0f0d297eb1b87250e0e41ec838805114be2b340a38a7d15e610fc2568627161d29f63298393092e00341dd4a5f8966290a4feca4113d7081456640e38912038a4e8ce5f059235824bec6970d3a1692467c4c9119d1b5613682850da900be7468dc71cfa386468b897d005e016cbba46d59c8639147038db70daa340a333c9d11d6e199c72b49e58e0a1c1c1ac8a9f14fa25024edcae91ab51f261ae82c08c7b012c2e286d287d728141f5804b142e5d9405c8a5e8a370d1cb3844cd8a36058416384cd009608d405a90af003e088c3ae451b899a007c1638b150f922a1483d84b30b8a0a7428d8b208a0736346c285031add13363958411082e007c163897114e22cd47c6863d099a2794187830d044608740f880bb07d316a43e883e913b5133600f8a7114ce181c266463d858e105c00f89fd162a12b45388a6702da25c43038b350c7a058419281ef03d61ca400f841704465cac4f585a893fb27941638347003e1f248a98417003e0a744b886d093d71f4404c49e5858e007c3e489eb268a27945028417164e2b0c00f47c9939619f41a487072dca28143e443c98c161c1c4f743c78cca19ac72d42c7882e007c1e38acd058e0f244fe42c7858e0f1c20b8acd0c16007c423c7cb055d0f1e16392bd040d0ace2b1855d078e0aca19dc0b723510c7619d8db6858f105c172831d078e0f2400f82c7108d0c7620b831c96a341c467e48a596fa2294333865d1da922964528ed2969f01144f54655856a19549794b4d96963a8432d8e969697199432c8e9a94c314a427e8a608c7b3e7431e4ab18e3a56a253ec48b1bcd22963308ed683cb07940f188a483cb07945584183830629f25a4c04b0b7e09423eccae115da1f645584b4791ae1c8a1d0c39f074228a25a2c723099a5e0a573c39f072a2b824a6d0df12992b4603b8ad089cb01dc573430389ca0c0a53fc8ff14fd2d0e0608f5680571a7434b802b0b490e3647f838c967b1a1451c4aaf846a00540138aae92c32584796974c96770f5c266891285c70b8c16682ea967333c468383311a352cce17982f1139d0cb6722832d1c852cc678d84de95e308bc11982e495bf37e471d8e1b1a3630ec6b04aa595ee138c57c4a319526138c54841f984c600340fc41d985d60ce40ec9764939b23e42738aa4935713ac2798c469337474443b43038ade034c4df897902ca203c18149879b3e36542818d70922b18941aa84028f733a8c74f865f1d310b0e74687b9058638a23dccaf11a751e5e9bd879708051da620186258c4a54d2356c40f0c07184430282e4865f3294644832f18fd0cf69f6800d0679174e992867d1fb63f9a262c061215d0fa64e683e913550d6e0a6820486a7051c393422d845a14a41418914861714a42958b3c845b14a4116827f168508b61858b3100a613e4921822f0ab213fc262822d0f720d4c14b8093097202dc8574353966208b43dc84c50b9613f41ad422d898a0d4c11686f5166213e42e584fd04861ab459d8c051946334c3348cce898b0d4c11686f5166213e492185cb045e13f426282430c561ab44708b3b180a328c668866b199d1316598822d0dea25c43dc4353882e007c598830b045a1bd402984f9248608bc2ac84ff0f720d4c14b8093215e02dc4b884b886a708b43b4861f098a327a185c52904da09ac23d422d86160d4c2e9822d1661174e59884f90b9613f412186aa86a70c2c59884f9248608bc2ac84ff06a6174c31984b90c06270a2e9c52908f62cc427c92430ab209f44cd87b90e821c1c25c4353966213e41a9844317550d4e1858b310b9613f427c86ad06a6261a185c30b0506174a4c3cb4500792456140847a8ba70c2c140898686170c2c2e98baa8e4f105c10245d38e4e174c27c8b310a52319c48a8a050f720c344214915966213e492187270ba608bc2ad84fd0a5a007c3dd899f048608a439a83f10e590c2e39385d309f22cc427e84ff0a52245456f83230616319c221803c8ed314a427c8b3118ce2ce43dc430b8ba61c9c48a8b3106161da413f8ab309fe174c27e8727122a090c1914915966213e402992430ab60c34502801f0f762454480872c8e4f174cb6b87270485245616a82d706151c9e5988727045b13f42e585f304fe1ee4116835b815e0d6a3dcc4f9192a2acc2218b328e4f) (ReplayFast.packedGroup 6 0xde376836a806323fc1c3402f856a235c83e402d855200bc213400581c600140d04009809603d44ea82e4800b002472d8eb9026a35740978d9b026e345c57884c50082001450a9349092a0f1c2798ebf12ce08648fc8473050a3ad444f8df48013105c0168d170516002475f402d82a635740998eb8801301746cd8061006238640168ec504a6054c6ae8eb900163aac13e8df505d200dc8c493c10f320ed43d387c3050e3a341b382ab08c200ec0048eb5060a011c73e85970626100a02ec25302a635740188e1900ba049468b827d005a3b146ae8df505d200dc14582871d7e3a3406c87990f4e11848bf8eab06c20d9473e83bf1f35054e0a98d170472094c0188e191d1a016c16d8df5047e366c0058eab06ce09543d2879b14f608f41939447066a101475a8dc70a160f3211fc12d1d7108e614481531a2e09ec6fa80311c323afc12989652ee21e620a9c02d1d8a119c71b80311c32094c16d8df505160a1c75f8e8d0b9e16b40a98eab0016366c3d88327066a10146e381d51f8d054e7468df502a60d9c6cd825705564f4a0a9cdf51d1a0d9c3d88caf288e0cd420283b51fb6371a01dc4f10fad00c60168ec504e2345c2f0800519763ae4099812d1aba366c31d893100d609cc0fe8abf0366410c55896d2805b154475c802d04fe3bca016c0311a2e00b41438550805b00b40188d171d1a0aac6fa800502a6371c01d82392e96145406c823f0b6e3ad49cd828b07d514560188d17005a09e470c8df50f321e9c7eb8514847300c468b86410db64bb20a9ce8d0062345c2e88ebf04721e6436d80311a2e010c01682ab00c209e42cb8e1902a6056c73e83650b661e942da87c527f108e62e88ebf0062345c0168e8d05561e9c13c8e190806010c746802d04720d2c33a8e7c8db70a2c172423980c226244ff82388ba3197c75c45b59bea08ec11f803711523572155c0611bea0c9c20283350582371c021815b0473165c26282e881b33a346fa823d231208e475a8ebf288e0cd423980d8806300b46fa80310556396c36d974b04e61d1c70c8e8d0ba21d642db85b51d6a3b1c3978239064e101419a8fb71b8d1cbe6fa802d0f321e9c7eb872e8eb33f3c1b3872e8e8f0aac1448e5a8db70aac72d841704a5161e02689d2805b1544320802d1a2e133e14592ec805b00b46cd8005082e133cbb28d9b0c82001475c96ad025a130c503800d134d133e1688e37015a3f8c3db875f1d72128e26184a284a70014102402d805a0baa0d0c0050e25042622b886681b3219c6e3402d9b363ae46ae8129014e197c75f8eb91b36096c2c34005800a3afc0168d9b04a6345c02c81231d7206846ae845f2dc61d143ac80a70212094c68b802d1b3606846ae80051d7e3ae422f96e30e8a1e9c02c84cf1bea00dc09185ad01b20c9c07182e9197612fc2618ec522f63d0c70c82950bba177cbb693f106c20eca2c3c2731c3100160168d9b034235742678df5006e161c2d385bd1d6a001468b8eb90bef116c24e93a92dc5001614580048b0f068426782e9000a09cc70c82fb0b0e3b142ea88291e8652bc2fb4587805a366c0d08d5d014e048c12d8eb88427017410944cf800a0bec2678dc7000a272c13d827f0db63b1a12dc05d04b5133e00282671d7238641298d17000a048c13f8b871d7d094e0a7800483430534002ce5b0f46001470c891d1bea0b9417589c903423afc0168d9b0246052468b8eb900b220720d0c0051c320b9417589c901de03cc8bd96e90c0637d4578802d1b36048c13c8d1700b23ae4267971b1d6a16f47cb921d11ae52dc0d082770b0d00164f7802d000a054414282ea800b3ae44f7802d1b36396c09181491a2e001407984cf04a637d416a8e3710821d143de800105ee0a0c746839d048622f2129c05d0062020c3a287470f4e1e6c4104005800a2724172402f8b7627ea002ce5b0292345c07189ef0baa00b46cd825315e2048c5a482830b7e3a3417887a9000a371c0df802f06921cb43a6c8d90e1100162df802d1b3601744e583471d8e39f41b282550f4a1eac3e2874d2ef200149c3888c8f530c9c68b82530e423aac1b387cd0f521f7c1d281bf1b8e29445d149ef9d7e2c6472d45519d72198c72d402d828e05040d381451a2e0bac75c8e5b1976086c01689ef0aa22a3c3318ec4951f02f4090865300d22ac24f7cd5d1d723ad425e845b093a27bc57f402d8436051468b81411aba00b40a381a70246115c5ad84772ad6112c9dc8f431c322a3c7624b5b828e05040d380bd05d63ae472d8af100a6172c33183c71d8a3afc2ea89d50c224f047a18f91021e0c222b4c68d0ad24e2a4f7c00d01c631124c7c14905d5038e39480e2923b3ae41e3826d1d7d1e8e76282ab8cc63ae2071c4171cb6007c65d8223043a3ae433183c71d8a3afc2ea82ab0f46038c8b1891d1eb9038e3ae8af11e7a19343f488ed01c6180a3d1d17524a63cf2155c4171d720f1c75f8e5b0cc63b1400f82f3044608844c784151d1a5d946ae81a705d62754b7482ab050a0e6c6cd8e1908ae345c3e687a30d95211e39282ed108e069c54589ef03f235724f7c00d2cf9211e17686ed13de0aec4238acd14ce38cc3318e38908f182c4b8884693df0bb44f78acd14ce1f743318d5e93df31cc376860b055d27464e88ec6875f1abc1d796ac8793272c4f783c91599)) (q (ReplayFast.packedGroup 6 0x125437a8152834706843508327020e18cc17287030d0a01bc02e802b05da0ba407a80ed01e6007c24a86f507be068c565835502a708e40fa815312ee59ba0a9ccc702a608920facc8b03e908e664a81f5860e054e10590d3149a475c0a941a3801a0e3c1d484070fe220dc87497072afe14e451741a1820e18cc381806f00ba00ac17480ed01e6007c201886107be068439a8f6d060e5c7c0f390d2820f18cc172806f00560ba407a80ed01e6007c0d181f5020e1da4160826f050e0ecc1c688ff0a5e24bc4508224820f07d40d1863305ca1a14037805d00560ba407a80ed01e6007c35081b106aa0e3c1448287044a3c1c08385571386205c11c4107803e041c4bd895311922e2c4af41f5834618cc037805d00560ba4079801f046a07d43508345044a03d40768f070aae270ca3188d304733d2c81541f58cfa5c444a6822483570f7c9ef41a38c661c0c037805d00560ba407a81a3046a243c0d587352e223db4ac183ad02c208a48698f050ca64bb20d5c63305d203d438182e50056017403781a3046a243c35083452d4249448b18653099e07720d1c1a307620d520d1c01f04321da41d68913080606864ee8dbe82a719f41928f6d0d3e0d1457d406f8e4a054c02e801f14c6068431982e505d200ac02e8153041a002c565835506be1a7c3818633003e0fe41f6837906fa1f944e1973511a601bc92f828b125d068600f805d0b39054e02e801f0b3a1c9431982e500160ba407680f5058206b41eb805d005603cc063801f0432068c0d083b305120a1c137837706de27144d49187138611440a941a184320834160896b0c4a068439a92db0b7629344fd41a395b622f44f08a7914d6078c60391b1110e22243c1974d00ee403c2358bfc83430864106896b0c4a1c0c39a90d302a75cd4976406fadd6007449d830b00dd017631982e900ba054c34086a10dce03d40798633003e3d4c1e589b507a215742b082071316493c81541538d02017434f86e70c660b9417480f501da03cc00f800b02a608d418983c11386068411287e5035a5cd4b7589fb08a6098426780728343086402e81530dce0f0400f87252805054e02e802b0c660ba4079801f06aa3df42ae85610762081a037c4530a6a01bc2f3405d8c660ba402e81ed0dce007c1e882c101ea006c440831702a60864373805d03da0f44160863305d203d400d8881062e1a0433e84ff21a600ac079801f141a081c39284af0ca624cc28786ab0b762d343dc405d8d0218cc17480f3003e0174112863305d20b044e1802b2d6a1a0402e86e72df6007c0a9c72507f904e63fa8df0822f03cc00f822480bb1b9c0f583ee8057045c319802b05d2017410c8fc4822f00ac02e863305d203d407680f3003e1c9408b81ad138604e41a883430f761a04561855b0432062c465929f085a0e0400b84530bc63d2436296c90d5e0fe40a989cf092e26ac7108e411d060da47684153801a0f7c1dd8ed71da2199476a4139938603b407a81ad0432054c0c5868106ae2b0c94f8381098219da097c0770ad6249a08bc6330056017417480f505ca045c4c4821902a5045e205801f0e4a03d41c7810712f6102c4af83b10752062c46484ef12a5041e39282ed053500d61eb83cb122500ae02e863305d203d407982e50e4a041c3408153037200ac7da8867064e0d2c22b81cd03aa3df41e5855d00162af479181170b3e1934118801f034604bc6bb8ce9006a35ea097d3ed067a1e0208bc0ed13865e841399468805718cc17480f500ba041c34081530dce12d481584891efa504cb91834b00560642083c01f0c661c9402e82e901e60fec083811d0ca6045c11281d703aa04bc26f81a10806003424b8e7e825f1b8c0978703146904be11a937913865584297892e822f18cc17480f50f763f6c02e81530e4a041c00f81d7035618cc17480f500ba1eec0a981d503ae3f6c07680f30e4a041c32996eb023a007c1fd824f15f61a64441812f038208c40d18d1f1c7e368c76b8dfd0e16387a083c01f01e618cc39283fb01da5c7407a848722c65bfc1128cbf128e06e40eb81d502721eec8698fb510ce3f6c083832708ae3c74441811718da322c02b808482731b9438188b50f2d017631982e901ea03b407980c705ca007c00d802709fe05640ad8f7d0e4a293402e848721a61c0c09c8117161d04e639282190dc6458c211848702ca0bb45878101039e1abc22785a5162e063463c838f07525a4409c83ff158e07d420387f1106e43a4a439097160507d64e78a2911e62bd209cc00d00ee273c0fa8765107a04e20fac56b001a1e0c79a81f50a0e078c54141cf928e193c2ee89c680bb08e40ac802709fe293400f86330e4a056c17480f305ca194c0e7822500ba017c0d0823d85124bb202ec6330e4a007c17482e501ea03b41d48a3500ba1cec4ac41cf82b6073a11cc01f0c661c940ac815b1efa0ba407983f923ae08940e7c17b03ae06ae02f81a18ca60eec73f8ada82a75eec0c5412f8e4a1a7c38386a10e66194c07a80ed01e61c0c1a8834b01b204bc4ac8153171258d408d888102b20fe410a822482a703b4079817b1386114c047826104322ca4a37412facee075456b40d982ae062c48781cf2ced0176350805d03562b5c47f405d85da01741c486c512b20bf424d88f480bb08c412f89588077018409f8583034d) (q (ReplayFast.packedGroup 6 0x78c0fa853d0be213cc1638a93226220143c1904122821a14b2c42c791ce344a155c01f0536086c41e89ce853b2dd4548417b8e4a05ec14dc219106a086c00f81f511d61c4a12bc2430531094e1ec83991d09065e0cb873f2eb909362f881f484971c94126800d04962b4a127c21b139d0936125801f1155092e00f824b17622304125c21b04961c3c10d824b049a1bd40d986c321be2f84ac38f93117a2ac47a4868f0d523302126c21b0496003410c81f514424acc562424b83ea007c4e7821901aa296429192b308062f845d1423f803e23045d8423d834e2b342e286348447007c3894221921a004432a421d8c3a00120fac83303e9084e8698529198a326c0058f20840b26e41f241f5803e2efa0ecc4450d5d070672b8d0308b639520dbc01f09d62be20dac01f174502066db8e451a0606fc72a850f010251ac54a40819b6e391468181bf0282360c72b80590102116c00292d9064e0d2436a8e43001a041a0bdc01f178d03fe8e28f892d5903de0d2817b03b9037e4fc84ba81ab007c56440b1803e0fda04cce751a6a1602039cf4305d100ae4fc83d2803f088c01582c7003e105420b891516020f241758049067100ae208802a80df08bc5338653197e471443c402b803e00ac025806f0e5607643948221043a092c3a08a170fd202e404c86f300e5026600f8a15082a105c2b28a4109fa2acc2668b5280e7007cbb287410096264c10e87290e56105c2ad86d301be1834b5686130eb501be0378999049601cc015804b045e007c4c987410eba2854bb280f70796156c37884cd082e088410e81b7238a4b6c32983bc80df00ac0258417003e281496c8a190e82285cbb296b916a201ba039c02b009608bc00f86ed01ed00ae3948417003e1cac039802b12e22cfc07f402b80e60764125872b043a105420b801f166a069c2d484cd146e02640158d4d1a960d8c4489419135d02661c1901f07d100ae00f802b01a250644de89af07ce26c2039c41700e6069c26683ca80e707644cc82210e56087420a8417003e25c47ac8073036a02c425c80d5013102c60ec822f003e157c30a88cf01863d4c18a83490a2641ec3ba81c12485026600f8415082e1cac4b88f59044212e404c82f30162351a0dac01f082e1cac4b88073082a3d640ec8999044208741a384c90972035400f84171122026206ac0d507364d944d194ff15c502c63da839b016105de164800482d329c44b886070c122cd42b24153800a36d415e8db6829738a415e8e44828700144d98d58820f05dc3b8977281c7187c00240df803e187c0714073803e038c81e82c91aa901be20689f7053900ae0da8ac6804f009c037802b082a1334126402b81be009e0a98073020e12cc01387050e0e18b4037802b043e1c948388aaf029a05040a486dd1ef24e0458d8b2103ea05a43294073820e054c313802b159a1c9453e8487028e2c3a013c1070e0e054c037802b004e01cc2ea954b0512223c3f189ff13120d7c243844926ea2c4c83b4073804e041c383815300de00ac039954b2d220a244c4821304e618b407880eb0296050c10289c5164101ce2ec85990b2a041c01382730e0a1c1c0a9862700de0a24470828b13fe0d7c11e84b300e6263211ec5d90d5e00ac109c72514f901ce007814300e641c406c4027820e1c14383815300de00ac56686dd16ae03c47e5802703ea263449182052a9625d413085cd0baa17642eb828f093e04341d883a903e2084c52f818a84272b34091835d0782498c0a08213092e38e46ce8239918e2b245e4908f1745084e17883e31ca5081638380f1004e1c140fa898d096657520fac1590bfe0d72013c0272a5e01744c4962f0762062a0d8c4c30347029c1094153805627ac392802b020e1c140d18b330e0e12c4259907103622d547e58eed2892291c1028f791a06082c0fa800d00ee054c4e741f5841a0ffc72941b1943e086439e41a38e4a041c382870700de00ac0d18205159a1b745ac8b57142a3f2c1ae8205159a04740f88a47061a0f045998e53025602620d1c725020e1c14313802b034608143278acd0dba2d5c2cc85dd089e4714a4c86888347041c38283ae820f0b94174835b005501be0378403020e1c94015821f10a60e840d186930e0e25aa0d1c06f043e00ac201810703462b3417286dd01e21c1c3828fcb239e06c41788ac8834700ac083806f043e100c392814d07660ba4383870513fa086c0c6854b1d020dbc3be41a182ae2d9a037c403020e00ac0d087070e0a01bc0d18b330363378418e8fa483472d6456641a185ca01be0378107820e100a0a9c12d0a05041e06f8707082a133473a40df85ce00aa056c7fd0faa037c2618d3d1a7202b4109406f840a00ae392802a80bb08d43e4402b80de1eec371863300ba00ac17480f3003e041c112863305d200ac03787bb05ca1b9407a80ed02a60d7c1ae8289046a073c97641538c661eec37282c10806073c11e8580820f28e420185811d020eb418f406f80ba00ac31982e901da03cc381810700de08645949521060e251c7788b2e80df06843508327020e18cc342805d00560ba4063801f03462f140a9806f03620d541c781f515062a6458e8a7483eb07d45768afd17162b820fac9612272078c60b406f846a01ba0a9c3ff14b2250c4b0406f8e0601bc02e863305d203d407680f3003e) (ReplayFast.packedGroup 6 0x7c00282bb0cce17d432685d501d603c457881b9057a41e44e482e514e6086c141826d02a60cf41a388950cee0d3215ec01f000a199c32689c905ca272c141815285770aec00f4153800a0adc0a981bf02950aee0028af103f2188432686670e4a17542fa8bd70436087c46c846b07821c2452190450d0a2f143808386856f340c15e8cfe855b07d400281c1055a19a468942ad803e07d400281c1057a098c4e4864c84c738c422d8e3282eb2c1c131401f803e069c00286d502a2275432641698d923912027cfdd0241007e36d86d502a205d402782b7003e2b74566828302d2086c5668775140a014c1db832113c905a656685c5166a01a4a95401f82ea1b6c56682b70506013c2568a0500a61b540a885c5166a0edc2f981690c4e23ec46c88790e0e082c49d85a920c20d0433f936d003d05a636a804f056e1b6c0ba8acd085a115c1368283140a014c3ee81510b8a2cd409183b712da05b40b481710d4a0c7405d820b043e2a7c00d805720c207c415686c30cc6145417f8e8e856f1b6c0278acd14aa1b5402786db056e07d482c8175159a17141db86270e0e44ac2f985a5043e086c39284770a5e1a0c54286d111762a545e28077208a2c42027c6db159a1714bb3804f0c0e5cba15bc7dd0382151c22d8cd9057633fa027c175148a1b6c3ee82b7009e07d40e0831d08b6151e6ab82bb1c61013e2a382b702ea291436a86db0fba054456685c5166a0edc141972f0c1249742b2820b0e0e16a402786d120f62f4c03b84e3161116a654f82508a8f0adc36a815100da11da15bc175148a1b6c3ee86d502a22b342e28b3502460edc0298a051eee490c13684570a22202418e972f12de3e344ab8057055a0bc433185370982036c6af42ad9a82381c72e8c690a8d05d636a81510db62b342e28b35076e0c140298a0502ea3ddc92192611f92418415682b70a22255c4a080bf1bcd0ade0ba9766855b181c46c82b682eb1b6c56685c5166a05d414bc563055905d636d8acd13b61f740ba8a670cd628f20bac6d502a20c1436d8acd0622082c5028053076e05d414b806b04d21c1c54f42978daa05441058acd060a281414b83a90683104405885a882eb0c1436d8acd0622281402989db0fba1b540a88b35076e05d4476806b0cd60a5c51e83412e6a0f2a36dca0f0dab1ecc11141079b6e390c0838e448da71b84384445d9a06117472c4693869e252a161c2e904f60b0a344c2eb0b82174233bc0b10816153a33ace891a2606fc6e1465d8b7227d2326c65d0cd2193232ece570cba3aea326c65b1cb9117622e8e548c73395c72c84591ca90d365368347069a0e0c01a462d91664efc4f9432d865a3942311cacd0f961f1a309c2432dd917f623d81f48ba30baca728acc8b9f024c0fa45b585ba12f22d9c3911cad168e15a82e88b3b13fc4d44597889207d22c8c5e90be21c540fa458389da05ea255c2a9054e12aa2a8c63302e10f261e4800d1569152e82e958713762ba47fe43c1945600341e043d9961a00341ec453790da0dda28ec3b5081d007e00f8b268473007c11c41ab803e06aa01ac01f0069145600f8846840f007c1034513803e1f620f2c01f03c90e8600f83a08a17007c4fe4505803e2b9a0fcc01f03f1140e00f8b3a89df007c2fe44df803e26aa267c01f1399133600f88f68983007c552449f803e28c224dc01f14d5125e00f8aac88e7007c56d446b803e1fe2233c01f0a95118600f891888a7007c47c441d803e220a20bc01f092d03ee00f80fa882b007c20e43ff803e0ffa131c01f04c5104600f8912881b007c398440b803e24d2151c01f0545101600f8c0487fb007c62b43fb803e1bfa1fcc01f14190fde00f892c87df007c49443ed803e24aa112c01f04490fae00f88c887d3007c61443e7803e31321f2c01f16b90f7e00f8c2287b3007c62a43cd803e2a4a1e4c01f16bd0f1e00f8c248783007c54843b3803e2a5a1d7c01f14e90e2600f8a98870f007c57b437d803e28a21bcc01f07f50dde00f8bc086df007c52c436b803e2c921b4c01f166d0d9e00f8a3e86c7007c5e440f9828203e21b0cd0319e20ae467f435b862a220209acd4d026a39120bec17d0306270c7b7433d82b258d219ccaf109660eda19ac1a913210c7668186631a310c461838f9c8617007c5e1430789f208b43ba43058c720bf623e81f485cf164411785a30d4a0172164c6c3036645ba163c0a103e90aae3c1816f221a3b620e7c4491e3a3c7c8058559091a193c2ee85d51352472c66441138226121c4e084ff0aca29340e7429d920a138c659429b92f21d8a127c6a120e1092e243817ba4ba07d20b8c01f0e59035e00f829b159205ec125829b0e4a07d406b8219003e01dc29b84f70ae21b648b4868d2f6a20ec0b2817110ea21fc43d96190be220bc41b8a9103fe457c28289ad071e14742118a7517b24834412831108fe12d4a5e941f04da3b0a06bc219003e0a6c127801f01ae0aac125829b03ea01f414e40d7803e0aac14d80d70d86086c4e788e3116e344a06bc01f0556092c36c829b03ea086c4e780d70c460b1c61140d7803e15c45488a7501ae14f42f886b902ca593c8af42c78ae2078c48391ab12110aae00f824b0536086c4e782ab059207d427982c7003e13e414d81f50a464acc2018ba303661b0c1d491448593007c10d89cf0ae2))))) (q (q (q (ReplayFast.packedGroup 6 0x402cc14d0e4d00ce567800d0615006600c8081013a00cc02c80ad018237bc6b980eb060a4df42dc80830726127422d80a7024a130c25187610fd613d2075c0330c1602740608c8900320c143e38a128183006418280c1006627e43058019096e282a060c059010202b404e87fd057e006471885b712d217dc9be40ad86a6000202cc00100b20d4c694405980020164052c1230e4d020e504802714b50166040809d0032355c019896900020c146ac845b00b204041398d3901061f8c3a293e91abd00ce0408019013a25a40008005014a0c142f2803308b6200c3a780ad04e61c9c69c812300b6020a056c0050066200c3a7845b059604cc13986cb1ba902966ab82cb1bdd020604087d5013b0064000827f06090206040860b014a027450940a580320c1204ecc6b0f8d020666c800500320c1400082cb04fe33c2037c12d026634a201acd130296365a00cc01901d5007e00f85f3121623640b8401f9f9223640b88fc912150066000814d003e006401a80010e121b9c03780530b9609fc7cc92ed2c5210fa037c2e913ae01ba01ac019000a187c3108175000245d425c92530ab227e4174873704fe133c9768fc92305007e00c80050b8e020417480a5003e00d433e80af1f7a19942f24035803202041748005006a187c3108175014a007c04e8828814b196c2f240818032001430f8621006a05d40008a0504fe0d2404092ed0c7e027606089d71f321a4439083ce8103272c0008019000a187c01a82c30d2a3ea40df82bc806b171c00c8001010208bc502805304ce09ec13f83490d42493c7cb917509724bb4930841b2e6a27e410d854f006a4dc2040c72500320ba4348806f800a179432d801f9abe0b2c6fb401980de006400f8081013a02944f18a230b86236428540a5803e170c03789e300022824075812300320204502805304ce09ec13f8f770d42115c40480f10246051c40b80a501f901be00f80eb0246027400c80810b8600042168439004e07d4128826704f609fc35085f1028e02b4392806f1d8103661dd800d082d02b62f883c51ab63adc0d88e16803f170c52d809d0102000400f87d51a3209fc438401f80325d9c21681f50b86296ca7380eb013a020400080ad04fe007a056c123000202b413381470be238d47608d5b1d6e385c6cc80a904b502b69be845f0f0d012e216804b03e9027600c85c3140213e43e340198102170c00c8775088210ec00884ad0396007a025c4f31a26052c2798d96803f07d49be80270faa117c3df889d0f0d006600f80190b860364040809d1f3a08cc305804a8033000439380190aba170c00f80d9015a189c1578026815b020400085c3003e00640a38f230246125422b8a0114b64df43fe83930986197c229878704e6280c56f80ad0d1a01da00cc5c3003e036421884ad010200041288019140204340a380ea821b00040868726829704b40928d58821b0004133822f021a3ccc10481e712e50436000812304fe498413d8267045e115c0a597a102ba07b40b08b230c5a19dc086414b88ae0004133827b04fe299c09180f1014a280c07e410d8822343c6aa8e11181e3aa207ec3c501fa3adc760825b1c2d03f63648ebd0cbe3b22078cd0b1a9a382c6078e8a8033000413f926104f6099c117870716463f2443c89210d06258c5428019215e07a4058841114c903ae393800080331c1c5918019089a098c086872681b3156c14b409d86221e547ce404b8a5213f4470847a803f02042e1800114125d9ca1692dd24860e4c9be87070cbe1e1c39282890b020d7c02f84728003007c000804b0103013425985c30886289c07e80b501725d9c51188d91bcd017623c81f48097052c000801f00960c142dc805d2ece280431b886901e203ac10f86dd02a6181c24c81f5013a0cf410d84771f7e17fc501835d1d02126c45e840508e60da43808bc480bb012c000801f00ba288c95e802680bb000418285b90096052c00f8a612a9655ac10f821b08ee1c143838b21028211347769071067a01740408027127a3fca040c01f067a00045198a450cba07c41b08f79076a020472e8d83054a388a040c2f10cc613045e2849f02de3722025c01f000228742e292d9009608bc0a58123060a0a0c13680810b9a292451185f30baa1764075969b03ea07041788bc50e4a1c143838141138a54ac59080d911fe0d642a282b30fce261c20b82388103007c182826d0506287400085c525b2012c117814b0282087c10d816701d62714590833d01020bc41318a5b06de03545e2867502de198c6e442638e0e21e41ac83151b0d059e2e2804b2ece5cbc07e8705113a08b4776415383820d847bc826308b60ae46f7414b803e0c143ae80010b72088c09580b30012070464b81f52ad62c84105811880130bcc11140018002088c00f812b02965d944e980092d2228420a5c01f0002088c09580b303ea052c50b8166829700040a58223003e04ac0598137142e2a8a0a5c2230256007c2c381c0820f13cc72b4001800a000432686670baa3d741568001843e0aec00f80050c3e199c0a982bd15e2247c32685d50bea0bfc32084570246086c39281411e46443c2cd86030c224c1c9c289cb18b60adc3ad814b064e000402c874b0fbe041c1be8367074a423c1c44107801a0bc408342bd843e0af217fc21f0e9a0af655b83b282a7) (ReplayFast.packedGroup 6 0x2cc07c40b988961b042f340ad83a609a483d822f28d202b410f8cc2815b00248578917212202e43818de681431c0c58a40938e0e41ea00fc6c10a69005e004802b045e172c7bb8f37003e0b8400b821f0a3e088a00bc1d7039a490c79b91250b963ddc183822f0012024c13f80170be61c2443b82e11e8a246c33f8403043e0cb41ca839f0a0a088c98c83de8127075c79b8f770e2a087c11180830119007e00f8708811b3a2475b86c91d7900ae015808d01423dda048c1391b8502360158047011a02848c6408d805602340ed81d506bd0236015808d1306075483d408d8056028401591a51f4241ec5988b008057011c004802b011a03340488f97087a171c0c680ad1615024627c80cd05820234015938d008e0024048822313020a1c093846f21f2024c0b486e71e3623b40bc8f370d2e159417480c3018a42bc06f816b062e057c9ab85351d323a5c2ee8b4a82d7461c1124169811a011c0158091024e024c066816905d205e4661816a82d313e41608169037e42bc06781e7044906fe27c81b18e062d0a0b4c4f922ae41ec38b80ce824f02340158047087e4634ba887d30b163c6c2d14091808e002404f82fb02920242066c08d0056011c00480cd087e46348d28a5722ae13e4373812705f6263a093d7510fa6033c17440cd811a00ac0238009019a3e5c056812682c30dd41b941278d3e26541ab40cd811a00ac9c684f921f258fc35086e70dc603344c493b326f6236439d812722f10336046802b008e0024056c09f050e2602046c02b001218a43178983132e11bc0568511011a0d0c1d4809f019a024c143894103e605847a492e703d213e40048629041e402c3828b7b16862b320b0c8d7044a14cc00481e9113208549a48a52819b0a1c066408d9306265c05686a108de011c004802b271a26249d9808d12363d240d9812786fe08940a78290811b002435089891012144427c8705024e023448b89411686053c56641278e0a002431786290d422624404822302f2049c43b832502c21c9411280831382073a0b0c6a11312202428880091d1213e44628093128223b44da8b430aca2b3424782712e6a179c46b8160824f05e411186a11312144419384f90012165433f8f490df64b9c4a081e916864e742b28acd230602fc13887250106049c4628161882e3b843648ee6824f37ac7068e2b0f623642056c99708de011c4c1802b0e0e049c1608009015a5bb2093d325165502b648d8f491e5e23fa015d38d008e0024117830724863ddc237802b015a090c140812726ae246c7a488ff0e0e3cba0a5c60120f5049e111800905ba0b8409381431d2e392438287070cc241ec74d91cf2899050e11180df89e214da056c09f1eed00ae7bb809f04fa00ac92180ad0e0605e2056c27d0056490c0048cc3048642a2015cf77008e172c9218307045e4e34015828115de1c0c3509357034e2d0c47f917912fa02ae30883bc805708bc004870920f6236412181890502055c8bc935715dd00260e08001001200ac175828502c202ac50282811eb202b492186a10d922742056c1c1001200ac54581a6815700240e0802b034e037c00081c1001200ac17582850296088c05580ad143a293c0418142815b0704004802b05d60004142824d02c102ae00481c100560bac2e48009038206fc015c02b016e00040a58a46805700240e082e500020a04000800903820b941428ab3029602ac3818eed148d0026004802b1085002638381c104d62b34000828104c6276c0a58ead001205a2015c0ad00020ab45a780450dce070413583b7029606c411680a10126446c10388ed215e0c4c01541b18296002413181c104d609340d889da815b00041568b4f0b8a011413181c104d60edc9c48a23166a276c056809304990ab60e0826b0c45098e0e0826b04c60002135d2bd0002052c11181c104d605d401384b3096218f4152c2850a5208b43c984d903ea0a9417784df19690a962ae855b1932326c22c87f6852f156418384b484d7052cbb24263850a188a0bbc1531599059e02988ed15e5052e0bb8153029502b64768f8d0159052e0b3814b0382188a0bbc14b02ed096e23e845d03e908166ab8def058a39520bbc1c102ee188c0b3417782ee081211cc2090471081612681670382276c1028053109a1f1a102c1670382276c102938884a335b43318d66834735144038e091b12068c73841b1993a1f1a0b3c1770382052c17581b103ea3ddc0b3825102a605820dfc1bf034d094622c81428363052c0d88f990e1106c60e081a705d62bc425c8615097a06c4502869912b2027c4708fc88473082c10688a0839714b485b41c18002053c39341bf94ba1c220d8c7750d4228120bbc09f000105d61178233004d020e27584f1010600341f341679aae05dc72a41619cb205dc6ad4153850a00020a5c1490001051e9f9830d06f104d65348222821b05bc2b592f7033e1e3c06386ce81fb13bc56940f18ae6118c29340eb843e088a051c0750b1d00ee0308045014608b407880eb007602ec10593bc81e3083c112403b844a018402280a30e4a08b413e826b0502088c5ec803b0b8a28dc12182e126ae04d4744403b80c20114051822d01d609f401d40eba2de1c74b4840c18a0606aa056c5a50de20d6a04ed6410611020e27884eb16090206189835480330fec1b140018032)) (q (ReplayFast.packedGroup 6 0xece17284b315990ebe0f686fb0bf90e96ac3823e873b182c162401980320daa1cac3cb047d0e4e2cb826a87130e74744438783ea00ac2fe43838d1e16ca1c0c6c304d62a2429a437d890e08921bdc00901e60b721bac2bd0009099e1c88ebc830f4c4c0c38f412682099c02a41738c3e05cc0024373a15e23fca75436985f6095a1b3c00901e60b221b0c5c7055d0d6e0f6853486b3074c0fa43578b2e13721a9c0330a6e0acc8ba434d84c6143a1a4c5fd11de09aa112c59709b1048e09195408233048c08c411b8246046a111c1230449027e04f822281e703cc111414d829a088a0a0c1410445053e0a78222812b025411142fb85f6088a045c08b0445043e087822281d303a411140ef81de088a0a4c1490445042e0858222828b051411143478ada48421a1c3bf095500ee0a2803a805f08cc017434182ea23ea016c02d2b310cf629c8568835f15dc0d74335864e25aa196c0090fb50c960048380864700244cd432185661d3218fc23315d107e600481f8863b167c5264317ac822172188c00914690c26375864885ff002456142ef8012280216ec00915390b3e0048a668597002453842c9856612e2162c00914250b0e0048636857f002434042bd80125d9a15dc00910d10ae60048a4882db00240b642b7801225b2159c0090c650ac6004862e855f115c22042ad88ae10f20fac47503e909ae23b81f484cf10d40fa4263885a07d212cc43103e9093623781f4845b11b40fa409f813e07d210fc5f303e9086e21981f4840f10bc0fa42038bea07d20f9c47103e907b622681f483a7112c0fa41cf858216920e4c3df001a2b8a0e2c3af001a28920e0c3cd001a28b20dfc3c7001a2b920d8c3eb001a22ba0cac41307d905e61fb800d11b905ce00482b082d700244d04169801a0daa0afc8db2b0d057637380090a221a848388a5703923fb20a8c00d06d203f429183668297523cad991908287086c11140d78592035a09cc1b30d861ac406b8449208655ac16491050b7a13f446d92008267014c16788ff077a54ac44b8f448137026c1114127819e3bdc8d581c4823b1c9407e411182e603e63478402819f00349148bc480e7223c03940c3801218cc36940bf866a42ba058c0b119b604a467240b1825a04cc69540ab9b42358c0928d1c8127002446c80be802f024c00480170c26490c13d82831eee0c1c11780b1018641ec055844b0e761332055c697001225f443b80aa8187490c02985cb01261a4c00b8f77060e08bc0048f370e2e286c0a5917911b2168405fc8770e1102c6049828304f6002417080a18cce0012049c01724863ddc02985cb060e08bc0158009012602842f4846d017e1a5c35085f304da21dc2d288e5019e0b54058853501f204442b090030c2e1c749a983830186102a088c02b045e014c7bb80a1017e09b42f9800924861a5c43b85cb0b4a1a8447280cf05aa005c04985e908da02c4183853501f23bb479b860f16e2044408e8b45114605e410d80d903563a5208ec3830e4a3e1a088cf7708da0c1c29a8053045e1c7c3638163215e51a4108840a81f303e47be8fe907a103e62b088ed03da185c43e94690e3a25bc32940b1860e172c4728eed05aa08bc2d2868500a606540d688ff26ae02c4b7d83d7274622540ef85610d9a185c43186410e423d8482982032a3e1182058c3071dda014c11788ff26ae06b407c860f016210447238e950cc63a4a07cc053045e06b40ae81f0819f490c05f8f770142172c11780090be61a84472869710ee024c02983070056069c05c8b43018a033c07c806902ba42ba07cd243017e3ddc05085cb045e00242f986a111ca1a5c0498877034e03142d2861504b20c1c01580b904da11b429a872526a610341c140bf8142024c00b80530b963ddc921822f0056002483d80f90be609b446c87090c520b8416b88770172047444b88d70cfe02fc8e78de6817f4d5c00484d3017e344c7068e2b1d36237c6a740bf801218a405f84930ac23df42698143022219dc20e8e470cc63a5208ecf772486005c183814b1e8903e6004824281bf19a432d8e4e81433ddc049802b01421c1cb1483bc815702ac0d340a19eee00ac930802b24863ddc2e5801720f60284004822f1f921f6c1a3932481731024056c1510445028611780a08127002416e801724863ddc02985cb060e08bc015827f01263cdc050c7091f922362049c00905f609fc1338243059e0b6c16e822f20f61c9411190432c52036404980831d3614c49ab920711fe06cc4be811d2e65024eb1490430e06088c04180d901263a6c9ab917912fa404430b8561112a5a241e88fbf06f5024eb1490430e061a5c7e4897d0c2e158424880a106465c7c20180931d463a846a98e2d1c1e364c2f584a88143058c40b409380be0e8200bcf770056005c049827b04fe491423d40938056014c18392431eee005c049907b045e02b40ee8c93034a42bc0d880a1034d02b6015822f00a6172c18392431eee005c83d8093050609a405680b9034e1a5cac080df0c225b2407c40dfa486005c04982830779030e11c820b28d102e60d381d30d2e560489280090dc22d0c06f9469215e049c05c80c5063e461c06141278c221c7407cc9f112f9037e37080df0e3a51349e094f711d9037e3708697001202e44be80c50c2a379c10580c38a0602c445240ad815a) (q (ReplayFast.packedGroup 6 0x143c83888cb02ca250434d828f033e097413080c5082106be12182fb0c3258dc81b842311960a3c1b485db270d067629f80750292025423482eb101a58dc3a1850d236905fe043800d02be0ddc27080eb06de00e41b58199088e05bc7c18425186205fc1c785e900ea0da20afc15d05f6021c0af84e702ba03cc193800d1cae356412182f70f8237c20bfc00d06d60dbc0cc853f0efe070a0afc08701d600e40af817f030f08fc006836b06de1c441b1417f82be021c25f80eb007200340bf842304c60dac1b780d906c62f148478507036a209c186943907ae13241b3817082ff0dec0b8415f813e0574079808701d600e4006872501fa057c376819506de05fc03b8839036a41444f6830d0a5a14c44ce937300a20e020bfc263137609ac25e81d3133d057e39280fd0ae215cc006823f03ca1b640af84bd0972098c23f807709ee45f441d416986de40040da415f856603f42b886190ae608fc36c86fd10fe1e248b68165069a0acc07e86190ae21b6437e887500ee0cf427b8423182220920aec0870012000407e814f0292187c002811f09ce027a08fc00926ce25c43ee40c1890e45d431884b7008e0aba043c0eb001a0dbc01c800d0182021c1b5800d02e20d8c006967f297208fc0da86a1057e06540ae410d8b2e0d22043c0c1007200341b58033178a15ac0b7808702020e5a043c53b0ad6003401c836b06c60fbc193810d01fa0024a5c8087047e06d408f80cb07ae5224413410d82de003401c836b03c20d8c3c686d7210e08fc0da811f07ae06bc1bb84870219047e186905d0992279a060c72501fa044c0f080c1217e01da060c1130332078439280fd01821bb411f97031ec2080408080330abe1c6426d40c18e4a03f401c8113001a00cc09380c1023e26ec0da9065047d03060ca819903c2003406088db036a4cb43c8820125ee04041eb89b709b9049eb1b8126818306540af88db047e03044454127801a1a8cae2883f20e20ddc859821a822700e40b440c9801a0f941e088bf17a500e601c8142816707e41ba403982fe00341bb80b302e20324006803902ca044a01cc039043213c40938423049e032403b412781a6477c4328779019f00341b78127036902ce06480b302fe01dc0c380cf023a034c27886f50c3a06745ba823e833b13e40f583f311d23e3c9e68d68819f05fc29b40c982fe14dc2b585010072003427880d3037e14ec0da819d03d20d8c064839b0ef5032635d85530aaa033c1cd87770ef21d0c829881110de1c3406484a683d31c9441c80fc8367000406882f32bd201d43b5417f816605fc0f181b300ed078e131907082ff05fc07e800d0d0a06cc0f1823f120605941a68bc483c706cc0bf8039001a2f1413181710a1e5c8c21341bf843206f6006836e836705fc07e8219001a0dbc01c800d107206d20bfc2190072003439283fd0166035c03b856b02fe0afc1b781b5037a1a1455c417f843202cc06b80770072003411f836f03c615ac006872507fa0acc2a0816f02e6121c91386850a12438c413839b20a60fa428c81be82e712d41c284b881af098c12740b3843200e4006836f256606d200ac023002a4f341db4039807215c410c800d06de15040598bc52f6a4304346823f104e3cd44158be120a6219443d929506c502ce27c80390dea06540d983230d862f8406b83f51e9205cc0f4907b20e23024028817f04ba178c4508221215e090c0dd80bb0166098c7c782e883d306cc3618f4907ea13e406b81950d460ea4ab08229241a06ec485830f030e480485781e923050c8e01c81c78dea05c201cc3a9043200341b780fd007206f6006816502de044e2888bc4807303f40de8143255208fc0f1800d0e4a0d8c36f821900721ad4006836f038e17c4265803302261e1486a8377056647940338122822745548448b8c807303f40de8143255208fc0f1800d0e4a0d8c36f819506a600e419183410c824704443878321aa0ddc15991e502250d06006872506c61ad48e881950d5e0c941c343238e4a0d4c0de8143255208fc0f1800d06c61ad436f91d1001206540d9803301b2194c8f48dcf199a221c02185350f061b1486a8243064a173c1bb81f50472009c10394f9068100e60f1800d06c61b7c07e8009032a11140e9859728960c8c01980d90ca63b6c8f4945f090a3b944438543007248b20dec143001a1c941b186b5255208fc36f857523a208641b78541032a0fec1a98d13064a17f422285970066036432991e919963a6c0de8888864b17a4101821f064a024c342812e86a7050c0048195001a13c4275837706a600cc07a85970d5e044e1be820b02250fee03e84f31a250d6e0d4835a825313cc1ab84eb006502c666c812919c502ae05880aa87ef016416d814d044607741fb84030c4a1f842c043f7829a088c0ee81a503525604565805905b60b7ca3183f7052a0fac132918509e616241fd87250dda2c54a0e43fba7e6006476743f7829a088cac0805905b607743cf82d104e60fdc51c81a528c60c9c0d48acb07f61c943768b1511990fee0b893f30e063bb426383df00330f8c00c43f7959601640a684f1044607740d481a5138614da1f5c22307cf49142fe43df9b4237ec71e87b11c390d7e143835e879f177c0dd43cd855e0f1e0e985fc878b0ed452942ef8b8a0bbc16b43bb8e321c7418b889b07a1) (ReplayFast.packedGroup 6 0x55c0e690a8819b13e403f801500be0c04059911b01120b0413181e3069a53740668f8111ae109c068835b0305034603f8039002a088c50d80f3013e0e4c17d81210159033603f834d04c602cc00a805f060200e4b1b883f097a0bf407981d513be0fcc11140b380fe022407e823f0166078c458834c8167022407e823f0db215c403f8501092a17c429e80b30b4e58dcae2883f086e172400286851d6637cc30d915f0832089c21586b70d661fea059c015011208fc07e84f901664e1c96d859524da3f9c0b281572152044448140bfa6ae5bb474540b3811217c407e823f002a100c3478ec312a23e0473d832b1205022600a808880bf005402f407f802a01fc044c72500bd01fe03f801501fa03ec29b861d0806523c002887f1f1e536c3c4910a80ff0054201807f001a01dc883882b10f6523c1bb407f802a047402f4065a2ce0daa01cc0b3001203f42b880150c3e00140b68039028603ac0a881e100ca21fc3c481f702ca29bc7f3807680cb002400a80fd01f257a201cc00901fa187c000807501a200e417980d10012005407e861f000a05b4994800d03c6101472f80591ac100e617984f30be204f43b69694802b019400a800901a2000407e807500720bcc27981b31cae427c342827d02ca0d7a01cc0150002019401c82c7044500f61be8032802b019401c800d00fe02fc00a8223007a03f406b8725056605d403b856b019a17a404483fd058e090c1d88203043e0bac0b581050d0a034a044c015007a03f40ba82b300fe019401c8223017e0eac1638243011203dc175825d1385033e64d8b41193d033603f80650072088c05f80cc807b019401c807f044602fc01e80cd8762033201ec065007201fc00a8223007a08fc2f485710dea02fc0068171022243ec0da86b9019e034c163826a81a7108c131927d00ed033e0e981ed03e60994044403d801a00e41b586f500ca01fc11180bf02e204444818ac1115a059406381b501c200f40f99430819b0b1c12b4015819e033403280bf002a01fc163824301120a642ed820301b616945508103021a034a081c2490cfa28ea06dc0cf019a02fc03f860301a6165cb1840d380ca00e4006836b06ee00cc4df8c871045033603280390762088a065c4f106ed02fe0328039001a02fc1b5803327ae0f5205fc0cb084602fc03f8065007200342cb80cd040e088c0ca836b178a07841638243076217f410f853901a6031c87683f681a71abc8ba829f0c5613ec4bf88d7039a3faa066c07f019602fc066806500720c9c006924306d60dbc1bb80d309e20b1c086800f0022013468984c71a5a34dc0818084819701fc06d80ca820b03dc13581ed1385032e01980cb00fe019401c800d09d6090c1b593d7020a35d444f8da682270b4416d8026819700e4006836b00fe032c06dc59704d60a2c0fa40cb85da019414d8032817f033400680bf0afe0dba05fc0650072088c03f82630846449407e82ed00ca00e4006836b06ee034c181803309e218742c8947f094901fe0668065001a01fc08980bf05da13cc1b791250afe061484c80fd08461a142f893931026215c43d85af241e45043208377047e2a340da86b909d22a9c0ec8032817f01fc066800d0196033c03f851101fa41ec342850f08460194279939310f6450411f8813241e090c00683b128e62b2c1bb929907660a9c05f40cb830a0dba03fc039001a0dac03f80fd001a01dcb0c837700fe019407e80db02ca0b9c03b8243019e0ec4a0f80ca81b701dc34685f109e615c40f090c3025e209c41688310a4a14847b08f4f0f16080482788b8819717c407e806509e615c4346876f0846078400681270196031c07a8ac1261a08fc0b8890f20a200cc27481b48197090c29e806503c2003493582e9097611fc019923f09d2209c0da80cb09120ad203fc1e1019e036c03b8243004e15ac2f8806509e605d4159853d02aa1a14381876f08460b7425a82d101ea243c2ac848912b24b6c2f1807e82ab0acc51c922702ca05ca093c56b0be20194279853d090e458c0b9842302ca2cf43b740db801a0ddc03280cf03c200345e28cb902ca0f8451c40cf837a033603280390372088a032c00d02be01941bb40878c9a0012032c56f00ca036c0af808701d600e406781550c8e17b407e86a120e2108c06680f10c323c6c0c340f189c6120425088851022111442a866d0bf9033e01c800d06d61c9407e861d010e138c07884810ade036c0ae815f03c2049c14e823f019e12842538423018e41c48ad82fb0d11033e0ca80db01d6203c4098f61106e422497b80cf07ae152a0aac00d06c503c607581bc81b703ac03b8039001a0dac1b781e101b61c9485f80fc81b703ac03b800d06de05bc01c836b033207840af8377032a13dc29c80db02aa019404384bf06c61ad478a81b502fe03f48e880d909c603c422283250bf905fe27b90c10dae235206dc07502be021c0758039001a0dac1b78377178a07840cc82ab0ef22342064c09f000101960af808701d600e400680650012000407d80750292036c1f283c1019207840cc853f1e82064c0b2850f16d6143206dc0db09c23562032c24305f6021c223815f01d600e4006836b06de0ddc0cc853f0ade1204270817f178a17c40ce81af05d60b9403280c701d2067c35191fa833f00341bb856f00720dac0ca82430a1a)))) (q (q (ReplayFast.packedGroup 6 0x1b42cb80b5133e3e740b390550176361a085c21f078d01961218403010605540a182fb00a6005c117810b05c20b5407483b9014209b4141817100ca1c8453f83cb08223a12085c24305f6172c0298083002e04dc134828105065bb4098810b0632174a085c6bf0b2a02e4117813d24d205c40a88a7f0e4605fc085888e82a31c8404cc099147a19ac3318ec0827b41540b8413184860bec09b82810172020cb76830700a6005c2e5813102863f9c0e78a1b0312055c38b923b024104de09b82430806020c0aa82fb1c8a3a243358e8a826f090c00b80830b960bec07e84030d1e055411b85e90d9a21943e79041026e41ec7c08e270df219a474441378806059419f413181fa100c34781550b3653747f391cf0c1e3e341de811985063a42018c901054e0d0c1f88030816b069c7a183bc810703ac121801701fa100c2e58053060e1a3c04182af09e617c408c907b039a02d477141198be213cc2e5801724da4e1c75b40b5a5b64e1a041c243002e03f4201868f0106172c0298307045e098c16386a9043205c418081312b02054405a88d706b60464476826702b904660758053060e08bc86985650d7a122c8578119034a02e413d81dc816b0864075822f0c5612242b284b905aa02d40c196eb06120d6c390811911da039c2088da482630c0402985cb060e064428d815915d641542b2808f0912073a041d2430262020c0eb907a81070c1c2e580530a1a090c09880170ee609ec07593f10b2e01dc0418e568263490c12185cb00a61434163801701fa100c183822f027a09fc116817128621a3c18080eb02a2342c0c68f3712b607747138b15026e04c46a7418d9d3a04dc728413d8486172c029801701fa14340c68f3708061a3c7488ec3073e164409e808c831b0b1c1f340178032005a0c3c427047d060e46b871d0c2d05fe0d380bd017105f67ce81a682e7235c0b8416f87e208fa0b6c7550ea21e743d7857b048105ae0888e6701b2165c357853682bf008c08d400d801a06da06ec00d01b90576006851282ab00341d04151801a141209ec00d098104ce006848281cf0034073412f801a119a093c00d08c9045e006821681cb00340724113801a1052088c00d07fd000e0068002820f00345624105801a2882081c00d15a903ee0068aaa81f30af42f240e18b860b0a066cde1113e395204cca3d1d6e198475d408f803249b4047406980d2131a047c0e10142003406684bd0032030c07a847301c216542c487390132023c1438304811f00342398e75011e1602070c00d043e033425e801908e603f4061868f01e6035e2798ebc819b003400c80cd043e175406b847301fa030c347808705120bec27983371d39034e0698d4e81af03342ea827f010d0336006801901c2281423980fd019a0ef413e82fb078e13cc2f8868f1dc50336006858901c228141228473052e17742ef853501f241ec15785fd019a09f414080d681f307340d040f78b3a42ba070c0a1001a11cc0708581002a0a1c2f883c681c3003400c80c305f611cc04c859500a2023c73a82871672075c006818d04c601f4510408f858234d40ad818903220eb40be808f052902662ca825f0bc20ef413780988187038c07e4027801a0ffc9eb80e706f2368200cc2b3004e0064050408985fe030c4a380928033009c00c82b301b60b248ba8489244e022447e865125d9022616e83a704c5009e006801908e60acc160808901b609fc14482dd0592494c01385bd0ab212242459227056a038410f826304b227ec4d286250cf2063c7f540e189e6042404840898566022406fc5d5010d0226006847301120a0c00c807701c2389c004824705660a5c53b82c10642236406f9307032233f40ac8e6321a61414328806481c30024044824700320b0407084f3043e0c8406f8c5a81c30064059c0771cad0226159801900ee0bac083808880ef003403b4089801a002407682b300f216ec597868514ee17a400c84730582087c46c80df260e1aac20789fb0cf202247f5818f121e23fcb7686248113003425a902b0dde121c8c183d701660e3c28295870111037e159897d0e92474a06dc00902250196a7480df29f6392200cc00d06f60acc1b392270b8e122c2448559001203cc8ba847305821c9406c865301d60e8417d806505d60ef4099814305064fcc00c8e9481af0e845774039a9f215647ee8121084e06b401c40d59b5a36a432c8daa81a734340928d90819b0b1c1e340bf801a11ccb89832e816701fc17a95d2811303643298e7e80ff003406a407785ea0352032c2b3001203cc17d81a680bf074c10f805c807315842ac83bf1222498a00acf5b1d85003602f807f007200540068725043201dc07e853900ca100a03fc039002a063402f87250d5201dc07e9275080500e604480fd002a003402f80b3019a00e483d850f1fce49b42e3867d270e109c06b840306de42341b54039819a17c401c883f01a601fc01c84372c6e458c41f80cd0be202cc02f80150cf6561c05f40d187e61c7c1f892e70a6900e606685f10166005402f830101a2035c01c89d907e202fa01cc0d101ae02cc02f808900fe00e400a82c129ba49b47fd86a71f02235c21380db090e045c25b40db802a286c06680b300be13e40dd853525ce2cb4ac340d7819a17c4069c36d01d5034606684f9002a02249c392db24da) (q (ReplayFast.packedGroup 6 0xbc06493d701ce0d546738d751b2235e4084807f00b60e8c04240138006002400c81750566018c17680db036612e416e8f9922ea0ba4244848b244e108c2e389590d0a1a6403c85e9015e175c0878289043e13cc05c810924ae004c0f5835510ae212c2d7872301b101e6159806301b612e4913848b22ea0b74001807909e602e42f8800f008e359c6908125023636a203cc0190566018c06d84b9244e05d4244895903a6122c8ba80030e4a0f1c32980d901060b1c14381291d3601fc90388c480c70acc10080df04020024159816701da05d403180790b7e0c82031c2b30012000c03b8089019e080400c81750d32018c4ac938711b2122418e8617018a000c03b84950e4a05ac1068094811305d400c8009011108061598175003200241de8201011302244ac82430c05080615983bd0012059c001807701da006452581750bba177c392865326363c8403483c70f2614d20fcd3d701ce04bc9f980d90ca6368a018c031047d05ae1da816a804f0ed401341f7877608fa0d5c3b5035500b6016823e83e70ed46c341f1876a0b8a0f7c3b50d5907ae546823e83d30c5c11f40c5818a08fa04ec09d047d07967a9823e804b009411f41e1936a08fa089c3b5022504461da811083b3253c11f41cf854208fa0e1c41f047d06fe264823e837b2f3411f41b7876a10420d3c3b526f50696acc823e83474ce411f419f9e3608fa0ccd6d5047d0656a09823e832723a411f418f91da08fa0bed2a9047d057e44a823e82a31b9c11f413d876a07c2099c1ef047d0486376823e823f07ac11f410f876a0ad2079c3d1047d03861e9823e81a30c5411f40c9877e08fa05fc319047d028e186823e812b0ed41bc4081862608fa031c69f0031015600e815e809f17bc09940378762100a001c003029e000417d800381e602040b8814301e600dc001804f00aa02b4031823f14a6005c03f80fb07b6343c753845b1d49018e1db81670c6218ac46b86ed24c60254377806313d20b5c1e84063959a018c04dc293053245ec3388371230902563768025076e059c318862b11ae498c00b8acd00c60a4c14c917b0bc219c418f91852c9a0274453843909a1018e2ea938680ab03cc027800300aa2b3400b89e920b20f4411f807f0486026c08280fb27ca100a02ac04f01d60154153823f00fe0414a9b80fa80ab03cc001804f02ce18c41db862b11ae0bbc0a280eb0caa1bb49318095111e06648bd85df0522018c051804700a9028e07983b7006e0abc0d086ef031e125c857406389f23d240318f4111fe4ed44768f9d0a1d025601b80f3090e47140be80c1096e10e404e404f81e600dc000804f012a2b3414285f113b5025630582ef058a03840c9400381e60204390800281030024159816680071c6c01b85f101e6013c00184870d5e12dc294844f0b8606f49c38acd13b6005a027c1a71516059a001c0eb006e03cc00181a5023e139c18583c90382028c00040038e3e03cc0018acd002e068425b848b009e0a140a8404f81e6013c05640038c621864075871f0e3603cc1db8037092a0bbc05f81a1096e0cec1668055000600e40564003ab0e015438f85f10a7a0edc03a93d5031e42bc0408275051a5bb40d18251064e00cc00184e71bfd020638f819f01024ed4068931f08aa0a42040c50f01021aa202ac195012a015205fc03701e612b40de84f9055e011ca0b80ac806f03cc06481b7076e059c159862b0c62043c090801704c60ecc12c84ad01d600dc0b88b47037a13fc2b3818b033a0ccc1ae80be806f03cc06481b702ce0acc0b880c901e606dc0908017076600dc09e41bd87860b32090c0f30342043c12580c9036e059c318862b05660edc25b814302e6122c0c781210279043e06480f3021e068425b8561090e460c0cc8358821f032407981b702ce043c4478199013e0f1a087c0f3019206dc0b384ad04b2005c318862b076e0df42cb810f028a294c2fe88ed0baa24920dbc0c905f506ce00b85b4835f0aa411f41998cf62cb42ea80af111e066425e40f381e6052400041a585e201fa0d0c559096d067e58f83350086100c0ce80631289067663c8b1e82cf059c25e4199802e0ba20cad417008602b20c9d367040a11649bf418f8df63f74056418d854e08fa0c4c25905f905fe64d8c9d0cbe32820bec451021e13620b3c01705d5000e00193eb0ea9057637d812282af1594492871b06f1055646b85e7026d04f604f80ac826f235c5434131930a100a08cc93701f501a60d68068821702ec00d81e7098d035e0e5853504121592065c68500c902e62e383610a1a1a8400c40b5817a020e030811a80cb17c49c9886a80a701f408240178106090c05a805300ca005c07e840302aa1a3c05c80d704c502e607e84030d1e099c0658ebc80a702d404180650b96014c12180170d0a52b405c82630806055407e94c7000a18741bb83c107220bd41c4827b1cad02e6936850d0e920e9a05ac243002e1aa412180170106019405a82232486172c02982af002e03f42018307045e05c418080b904f60a04b76810b0bfa04e490081ed04723d0c35e817c81731a3c0aa8e90816b03f4201827f050a0a0c0aa86a91a161a3c0c640658486005c07e84030106055434780650d52046412185cb00a60194157809f0216005c9218171060203cc17d80b90d52050c183822f0bfa) (ReplayFast.packedGroup 6 0x121c79091c5161e183404a859f0385007600d8219000600749eb80e7006e016c0f6803880b7000400184f30be236a201bc01901ea006c00e88010ca61c64487871d0006086416882df05b603b40008013138607a427f85351222177c81581f302b206ec328944b04c60faca6883b10261007600d821900320b7c16d82ed002603f407680c70002000c24391630846007408084d5098e259c01c93af09e60a5409d83b10ece100c3479392803b006416880ed01ea3c848e28451003a07a44a3809c803b000c1be84f31e4214bc298801b0432006416882db003a09c40ed81d5071602440db83de803b000c1be84f31e4214a429891c50036086400c82db01da015c869813d03e605642bc803703b9006e00c80f50006006c020801d1e425ab41be91c50a5e14a4279815d00b61084689807d0361016e10687210c1a434a00ec01905be000497680412e6a0072020c2230005007600d81cb0c82006416882df05da03b407a800100062004329867b035a22842ab85610ac640ac211818313520ebc22284f30be216bc29e880a8037006416f80ed0002000c00e808327ae2fe400d806d041601048c18cb500b313cc2fe403d802605c200dc01905be023c2cc85930b12007401e82d105b603b407a80010026000c04193d717f201a414a801b00da0ea4005805902aa05c202cc5950bba194c7a481a5031633b4bb7835c803b006407680f5000600742cc844f00b61abc27f85dd1352088a00ec01901ea004c00e84ff09f2016c0c582e6803b006416f916301da0004001805900b60074263820b0d7a015c976405b803203d400189c104450166001801905be458c08586bd00a6015e38c860c80a7006416f804180024bb201ec01905be03b407a8001000608c4138863b00d62a6c0349163098e13fc0f386bd0bc62a0409c860d25d900e600082c70bf9006601c80010142006495e801900060bcc00084b304b6010415c80530c721b747bc93811636015c2cb86570e3200f202bc00103e9014e00c800305e60004259825b008212c415d82cb054a181c01eceed15b1006600080a1000600341678acd13aa1f42006c0990003004c07e800d071e000c14480010762100c03f82f5070500060018223001a0a24001800109e602ca000c00d051a004c14182890006087c101817100ee000419c890b0f6604ac64b820b0d79000600084950199003603f803d0002000c17a800d1cae3a24689827f00c637c453d82730f3238543d3805b07320952006c03d001a014c685400d801a0864001801905ea04b402990b901f5014e00184f309d60e7c2018033002605c4101800d007a000412585970e3a09ac1318845119a236c0e6973e801b00f400c801301fa1b642f4800300ee05c4006805309d613cc11180570746150472281ff0722065c5ef868503c6139202bc003044607041be81390422094c0e2405390e63a22006c01302e2000c03b836f001a395c744839b036a2f7c111400d87da004c0b8800309e60034101837d0496165c111820f0e3a5cfc46d403f800613cc0298d12807b000c03b8003007a13cc65b403d84f20a2c03a80130bd2000c163817104462f640b482f5118a3912016c03500de02c200cc003003213cc275803d007e004c016805702e204cc001811f098e003c01f802d0e4207da02bc01302e2048439080f2807f0064016800309e6092c009812927ae06940b8402d807e000c00c84f3002608cc0d7818d005a016402b824b0252046c04193d7001e07b410c826b0b7a098c0b9819d045626a202bc03f005a015c02cc01705ae12f202bc0190baa00fc7a18487035e193c016818d0466015c08f819880af000c279837d098e01ac030828f05a645d2016c03f031a06bc1198003003213cc07a82d105aa01dc01680570baa193c7a1837d0b2e01a438e8c970a69015e00184f3049604a408d806b051d00b6001801909e600b4125813f025100b601f82d5035e08cc001801909e617543278f4306fa13144b38187005a056c58f403f803200fc1ce8057007227240434057807e0e7400184f3097a098c9cd8000807f00fc01c8176807f00fc02c815305c900fe00182b7000222a40944019800600641798e57007302940014019803200e416d806305a20b7c7198e891be200142fd85b1007e39e47fb836504e6385201fc01900720b6c6f882d11c66018c16f80570b7a4c348158eb101e600fc42d82730f323aec28b8e1480af006401c82db01ea0b440098063080632d403c8b1f046a02044e180571be2000c0b881a5044607540e681b91a264b6c9c3808480f308d4009800306963d540b8834d034a04841119387121e4b6a031c013064e3a246f88337065216ec7c08e788033006401cc0b30005006600c86190bd20bb43398855208200e400982f901f900e601c801905a618ac2dc84030aa2048403c80630516344a03cc01300064e1c111807915960614422407982e6169427e80d101c228ec1ad818e80c706cc00184950bb2175435780e727ae087c6968d7f1aea01ec07280a902d900e600c82d3034a154200cc01302ce000c25e801705d20a2c0c681af0b7a3e64929819500322c7c028817102e645d425c80390069006625e8017002600642018ffb012100661938167000612f400b82e904e60a2c0c681af0b7a3e649298195002605c48ba85ab168e))) (q (ReplayFast.packedGroup 6 0x47c0ec404380363a22014c40300360e8c17a95791cae3a243f8827b106e42242bc8165285239e41988df0803f0e8c00d82f501fa010c201893907060e24abc827b0fde1fc48208029291e059400f907b1fce19f42bc404381fa01bc1d1801b157603f41d180430db255e43f787f120824bd437e8057265a011a021c0fd00da17c41d185e900360bd40838f7300e613e499687f110ae439433783d70c821ba40018119020615b402e8043032606f4342811480e701b42f885e90036011c02e868d15a1017677b919f10c6219403a881120821bdc2a4854d11e21114001969900b901be30e800280db006c17a81050746395c74482891d6d0026004801d01f901ae2cb806080d30bd439281031ee60864082400180021d4a033c0010a19018e00080f880c300041c3405b80020d22015c00100550166000810c80af00040e4405580021a22029c0010ba10146000823c809f00044aa404d80021d5a025c0010579011e0008850808b0004a4840438002068a020c0012a4500fe00094e2807b0004a67403b8002536a01cc001299900de00094d2806b0004a654031800250b2017c001274100960008634804700047cb401f80022f4a00ec001057a038a00dc4f10005006610c812e802b156c2ae80f2802701c48c2400d80020134156850d0b8e41ea005c6c30061000e29b80018002000c00586af089e14a412596ad090e006c00c9175043212dc318862b003a005c01180bb017a073c86981570096242c0d5400380020034001801304324f5a009c003001604a400f4001801a002c00d800100060054020803f04960bf42fe82070a5207b400982e91f3212e45a18489023600bc09480d501b2206c6914013801a002c020803f0496009400085fd0a5214c417e8207078e006c00184ad0aca004c38d821101b204a440f8d22804b002c00d8003041604a401a4013803218ac02080030ac6085402a813700790036009800d04e20a1c01e8041001600045ec807f118a3a3c744865f1d150036005800c802b002c00d801900020052009c00b003600640008013002b06cc04c401380160b1c10c801503b6075456581d1000613cc03b80190002024458f840306aa19f44cf801302fe178c4614013858e086400a827100250056005801b22ea00da009c1d503b62c7c00184f30122100c1aa867d1596004c005801b0032000424a86310c56267c169852b02e615f422793d701ce36a46ba8d7f009e34b2005c0150016000c01d80390016000417e8263004900e600580010072062201dc4f3003d00e600184f30016005400d8034803f006c01a80028017002c33d8b2d003600040098003003e0114023804300e6143c2ef80770d4a07d498d8287163d007e005865300360004001801f09f21c7437d803904c612f41ac888e80730f3c01c401f801619ec4008653003600640008003003e12f40d0862b111e235c2ef81f5007315f40ae401f802a002c33d88010ca6006c00c8017055e01cc12685dd2e6a1c6400f803900ae13fc2e790ae8073005400d80190006122c25c80570aba5b0416987d0803f072c06b848b1351005600586530cf62cb400d801300064f5c10c8aa9003e020c0308123091612dc13186a50029007e001800b1552006c9eb820f0ca6006401c8017004a01cc27c85df003d0096005867b0036006400b802500e500e60008304804b00041e640158036000c9eb8219010602d401d8011159a0a1c0ce400b8036006424384b7002e00540128051078a002c01c40518036121c25b801922ea011c03384230c32000c1be84f30182048c0ea8077019641ea01cc0250036121c25b801922ea00540238067002e18ac00184d5078a190c14380510c9e04442cc85dd0096014c01c939d0081014626a801b090e12dc8ba80030e321c7402884c700a60864105894915ad014600c8631004602ec46d84fd1f39009600d9175002a019c24384b7008e006402884d5002e000401287210546002c40a88c2804b006c24384b7003245d4318804700ce18ac00980030dd205cc029818d004a4e742ad80578afa0102029c0f7098d014600c862b0c62471407f81cf0e42027200ac013002a192c0b8404b80360004001849509e63b346b18e3d009e37ea00ac019003645d4315864f00a60b4c17680130006015c00a804102720694089804b080202aa025c0010006135410580590425005600c801b22ea18ac327805700a60b4c0018487096e005c00082190b221c8438e801500b60a547948a810ce2267c80c837f2b0213f449f831b00a20dcc0c890d30176012a02dc3ad036e3aa200ac0190c5618c400086e9072a267c4fd80bf01a22a04201829503ae0052029c0190036121c25b801722ea18c400083b7133e242c27e90d303e2047c149829900820eb4540401b80320004001801b00a601dc02d825b002e12cc1d981ef05260a6404d917b2dd217845408187075a010202dc00300ee006c000931b00a60064000805b002e0b8414b89e906b2458c8c1405b80a6006c00c80ed01ea000400980030c06018c09f84d503ea0ce4103817300b5018e00d80530c0600041be97350ca6194438c871d0bc2177c1ac88c3095e035c020405b80d21e4c4274053801a006e00d8052806f000400193d701ce04a406a401d80065ab422884c68037006c10c801901ea0074b9a800b0e42) (q (ReplayFast.packedGroup 6 0x3407d8003001e03ac0824003a08a01fa000c11d000618740028003000213c427684e30dea001c0a7803300520e4a003c003000213b427886f5000e0514004802906ae00442dc802e8013000c00084e30065001e0018009000213b4271801d0dea001c00b83930065001e00380530b720a62004c003000213c437a800709c605240a6800b006e0a642dc8045001200ca000c0030c3a001437a803f000200bc44785c10b8616e48388ad1002258640014001802616e404c807f0002007417d40138026077c007800300fe003407d86f5000e15b430e80eb020a0e24201801507c6040c8ae878f20825b7200ac00300fe003407d81fb0dea001c1d28119020e1ffc0104013800601fc00786f5004a182c2cf803f001a001c07d80eb020a0e240fd840302be028c0cd8106801b01fc00081428013000c27684f10b3612342c18225005e02bc09a4007800e002c07e40078012012c00380fd0d1e090c201400980120064320804b00fe000417d809880130024009803500960b4c00380fd0d16003400d82fa801b012c2e1802f1c0239046b580a9001e0372004c00701fa0024006801300960bea009c007009603f4004801505b2014c2e18012801b000400640138d1a004a00ac07f002a0004566801902920c1200ac0190b86005200cc0450c0a006401b804b001e03f430c803f0b72182c3049387000e1a3c345828d04ee05ec343868d0bf2007c0118429000600cc2b680f08047380401984e30005007e7a380230476000c019801f09c619143d681411bae37747b28d7480471e8400fc17900661914424400da0e2045a003c00d000e00662dc82830512014a003c00f001a0024761804b05f6001c02886051cbe19847644013a0e22b42006c0350012003472f8ec30cd63af2006c00d10ca0e3cb08400da082186437c80fc80130e3c34280090bd203f43668865208200341418055018e0064ab280128033000c278861d068d004e00680090506030c02a85bb01de004c9c3806719da232c9364013801a0024141805505ca02dc13b804f0b7603bc009895d29ba3e0407581712dda0e3428e816e80270034004828300aa03bc17280b7051a013c342838f0bd203f4366886520820d441a285bb0d0a004c34d804700b6416c29881ed215e063c0b14013815e021a006c2890013003c00f8019001e0d3c1d4800905f603a40068039007e232c0268893052601c4132400d869e003c1c780fd00320ea400482fb077a180c02780ef01d20d141a88685002600342f888cb0d9a33b402388652082416c32786510242008c04590af0e420792011c3bd0526461439081bf275d004e04f8293002617f200cc00f00460d3c02a82fb00963ef400c80628047003c00fc03b01860bec0504015805e0262007c00100fd001e02580150b5a007c00782d9000e356200fc0230bd20c1402582d905a602b430585e90b86009400f80988047001c0a28d96802b001c1778df0801f029c06e40078cd6005400c804b05a6182c003800f1ca9001e00c804b05b20bbc30582d30cd6197c2f4825b0b86009400d80ad003e35246f18d05024e001c40e401f85de012c169823305260a64b7485e103fa1c743838371065900663328004802b006c22c85e90846027c17e40118b2e07d2007c02b0b860092000c2f5000203f40078403002a00440a883dd0205004600080fd002a003c201800309e2007c17a802304320064008402380320e7c20387f10fe620dc42c80230c321c2434286cd0b22194c5a540238cde19cc2c880d8802b000408e400f800203f439280150012090c00f800101fa44941d8800f05ea008c10c8299051e176c0218059270e162c158869f0a3a067a011c01f058e0024016868503aa28e200ac01f000203f48928003001200f451c8165002a01d4163903b15a1005600080fd003e0ec401e83110e4a4494007800309e208641f18147002a16342ca91d103f201642c893871d99005600080fd007a1c9400f83b10622002410c814707c628e40b29125001e000c27880150562251c0cf92271da2009c0bd84d721e22b442229038802b1c941d883110432051c12189ff13124494011809300be17c476682730bae54940d38151033e078401881a9002a4b6a01ec01f000203f4892800f000613c43428725005a0b1c02c821901b2194c07393d71b5900b600f800101fa4494001959115a1003e00080fd0e4a007c10c83e3000613c400f82f5001e00461d681f927e6164476682891cc1003e004801f000613c41f1802d0806003c00884c7048a025c1cf80910092034a016c3b11476051c753400b843a000a000c1c70006187437a800905ea001400084030076052c1cf868f1cbe3a4416f803d00820a1c1378ade8003000c30e80050dea13c400f800905ea086472b82df0016426435180010afe1a140178609084601940bd82c727ae00b2005c2190012090c1d8861d000a1bd4422941f0072060404685e90b7219cc2c2800b10be0464aff404381b2194c07393d71b1500a62e194e7005e05ea00fc10500da17a42f8801f00d600a400182f507461c9400d80432ec6044487287ed00ae1114030405787b2206406c90f68087088c0be8069020d00a6001840322762b441d1801f0e4a01b42f884f900524c9434e869700865bb40b083f90b2e074c00d800901b2194c76882230222) (ReplayFast.packedGroup 0 0x10206)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37113 : (runProg 6 (evenMask 217) (s37113,get4 s37113 0) p37113).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1.H3 := by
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2071 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2220 := (m.upC 42 0 [46, 58] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4217 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4377 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6593 := (m.poolC false [29, 57] [40] 0 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6595 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 54] [40] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 39, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h23 h30 h56 h60 h64 h78 h80 h84 h87 h94 h112 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u48 := (R u112 Z2435 112)
  have u110 := (R u128 (R u112 (R u80 Z2477 80) 112) 128)
  have u108 := (R u128 (R u112 (R u80 Z2480 80) 112) 128)
  have u104 := (R u128 (R u112 (R u80 Z2481 80) 112) 128)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s37113 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3639,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z746 u16 16),Z4858,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1647 u30 30) u64 64),Z5610,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u49 Z2699 49),(R Z7476 u104 104),(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z163,Z3879,Z163,Z163⟩,⟨(R u84 Z1029 84),Z5001,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u45 Z1892 45),Z6214,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2937 113),(R (R Z7703 u30 30) u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z300,Z4219,Z300,Z300⟩,⟨Z1255,(R Z5163 u78 78),Z1255,Z1255⟩,⟨Z2155,Z6814,Z2155,Z2155⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨Z499,Z4616,Z499,Z499⟩,⟨Z1401,(R (R Z5425 u23 23) u87 87),Z1401,Z1401⟩,⟨(R u49 Z2496 49),Z7108,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3686,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u112 (R u80 Z822 80) 112),(R (R (R Z4907 u23 23) u78 78) u87 87),(R u112 (R u80 Z822 80) 112),(R u112 (R u80 Z822 80) 112)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5663,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u56 Z2750 56),(R Z7554 u104 104),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u84 Z187 84),Z4008,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z1065 u23 23),Z5028,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1964,Z6482,Z1964,Z1964⟩,⟨Z2991,Z7760,Z2991,Z2991⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4375 u23 23) u87 87),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1304,(R (R Z5223 u23 23) u87 87),Z1304,Z1304⟩,⟨(R u43 Z2222 43),(R Z6869 u104 104),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u128 Z3246 128)⟩,⟨⟨(R u43 Z530 43),(R (R (R Z4754 u23 23) u78 78) u87 87),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u60 Z1429 60),(R (R Z5521 u23 23) u87 87),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u113 Z2518 113),(R Z7146 u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3763,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z908,Z4928,Z908,Z908⟩,⟨Z1781,Z5724,Z1781,Z1781⟩,⟨Z2787,(R Z7620 u104 104),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z237 65),Z4074,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1102,(R Z5094 u78 78),Z1102,Z1102⟩,⟨Z1999,(R (R Z6594 u30 30) u94 94),Z1999,Z1999⟩,⟨(R u107 Z3042 107),(R (R Z7788 u30 30) u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u80 Z381 80),(R (R Z4400 u23 23) u87 87),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1335,Z5245,Z1335,Z1335⟩,⟨(R u60 (R u43 Z2252 43) 60),(R (R Z6973 u30 30) u94 94),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3337⟩,⟨⟨(R Z586 u16 16),Z4801,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1504,(R (R Z5543 u23 23) u87 87),Z1504,Z1504⟩,⟨(R u113 Z2553 113),(R (R Z7258 u30 30) u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3854,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z972 84),(R (R Z4973 u23 23) u87 87),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1858,Z5862,Z1858,Z1858⟩,⟨(R u56 Z2847 56),(R Z7661 u104 104),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z270,(R Z4142 u78 78),Z270,Z270⟩,⟨Z1140,(R Z5128 u78 78),Z1140,Z1140⟩,⟨Z2050,Z6736,Z2050,Z2050⟩,⟨(R u109 Z3134 109),(R Z7834 u104 104),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u65 Z449 65),Z4516,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1360,Z5271,Z1360,Z1360⟩,⟨(R u109 Z2326 109),(R (R Z7007 u30 30) u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3390⟩,⟨⟨(R u45 Z622 45),Z4828,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1579,(R (R Z5576 u23 23) u87 87),Z1579,Z1579⟩,⟨(R u113 Z2614 113),(R (R Z7425 u30 30) u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3656,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u80 Z751 80),Z4867,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5619,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2713 113),Z7507,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z167 u20 20),Z3883,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u84 Z1033 84),Z5005,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u109 Z1924 109),(R (R Z6314 u30 30) u94 94),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u60 Z2950 60),(R (R (R Z7735 u30 30) u94 94) u104 104),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R Z323 u23 23),Z4251,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1278,(R Z5172 u78 78),Z1278,Z1278⟩,⟨Z2178,Z6835,Z2178,Z2178⟩,(R (R Z3209 u94 94) u110 110)⟩,⟨⟨(R Z506 u78 78),Z4692,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1410,Z5456,Z1410,Z1410⟩,⟨(R u113 Z2506 113),Z7113,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3708,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4911 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1755,Z5671,Z1755,Z1755⟩,⟨Z2769,(R (R Z7588 u30 30) u94 94),Z2769,Z2769⟩⟩,⟨⟨(R u1 Z200 1),Z4020,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1077,Z5056,Z1077,Z1077⟩,⟨Z1968,(R (R Z6534 u30 30) u94 94),Z1968,Z1968⟩,⟨(R Z2995 u124 124),(R (R Z7771 u30 30) u94 94),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z357,(R (R Z4381 u23 23) u87 87),Z357,Z357⟩,⟨Z1309,(R (R Z5227 u23 23) u87 87),Z1309,Z1309⟩,⟨(R u107 Z2232 107),(R (R Z6892 u30 30) u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u128 (R u112 Z3300 112) 128)⟩,⟨⟨(R u107 Z547 107),(R Z4767 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u84 Z1441 84),(R (R Z5525 u23 23) u87 87),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u49 Z2524 49),(R Z7158 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3774,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z923 84),(R (R Z4952 u23 23) u87 87),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u107 Z1815 107),Z5759,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2827,(R Z7646 u104 104),Z2827,Z2827⟩⟩,⟨⟨Z249,Z4082,Z249,Z249⟩,⟨Z1111,(R (R (R Z5105 u23 23) u78 78) u87 87),Z1111,Z1111⟩,⟨Z2020,(R Z6630 u104 104),Z2020,Z2020⟩,⟨(R u60 Z3067 60),(R (R Z7794 u30 30) u94 94),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u80 Z390 80),(R (R Z4417 u23 23) u87 87),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1342,Z5249,Z1342,Z1342⟩,⟨(R u45 Z2304 45),Z6979,(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3353⟩,⟨⟨(R Z590 u16 16),(R (R Z4813 u23 23) u87 87),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1510,(R (R Z5550 u23 23) u87 87),Z1510,Z1510⟩,⟨(R u113 Z2557 113),(R (R Z7262 u30 30) u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3861,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1017 84),Z4980,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1862,Z5990,Z1862,Z1862⟩,⟨(R u56 Z2856 56),(R Z7673 u104 104),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z276,(R Z4152 u78 78),Z276,Z276⟩,⟨(R Z1146 u94 94),(R Z5136 u78 78),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2056,Z6745,Z2056,Z2056⟩,⟨(R u109 Z3143 109),Z7843,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z466,Z4548,Z466,Z466⟩,⟨Z1371,Z5284,Z1371,Z1371⟩,⟨(R u45 Z2335 45),(R Z7023 u104 104),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3395⟩,⟨⟨(R u109 Z659 109),Z4836,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1588,Z5590,Z1588,Z1588⟩,⟨Z2628,(R (R Z7444 u30 30) u94 94),Z2628,Z2628⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3672,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u80 Z758 80),Z4875,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u128 (R u80 Z1661 80) 128),Z5632,(R u128 (R u80 Z1661 80) 128),(R u128 (R u80 Z1661 80) 128)⟩,⟨(R u113 Z2720 113),(R (R Z7531 u30 30) u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z176,Z3976,Z176,Z176⟩,⟨(R u84 Z1037 84),Z5013,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u109 Z1936 109),(R (R Z6366 u30 30) u94 94),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u60 Z2960 60),(R (R Z7739 u30 30) u94 94),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨Z335,(R (R Z4315 u23 23) u87 87),Z335,Z335⟩,⟨Z1284,(R Z5182 u78 78),Z1284,Z1284⟩,⟨(R (R Z2204 u108 108) u110 110),(R (R Z6849 u30 30) u94 94),(R (R Z2204 u108 108) u110 110),(R (R Z2204 u108 108) u110 110)⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z510 u78 78),Z4738,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1414,(R (R Z5510 u23 23) u87 87),Z1414,Z1414⟩,⟨(R u113 Z2510 113),(R Z7131 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3715,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4919 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1770,Z5696,Z1770,Z1770⟩,⟨Z2779,(R (R Z7598 u30 30) u94 94),Z2779,Z2779⟩⟩,⟨⟨(R u1 Z213 1),(R Z4052 u78 78),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1091 u87 87),(R Z5063 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1979,(R (R Z6574 u30 30) u94 94),Z1979,Z1979⟩,⟨Z2999,(R (R (R Z7776 u30 30) u94 94) u104 104),Z2999,Z2999⟩⟩,⟨⟨Z365,(R (R Z4388 u23 23) u87 87),Z365,Z365⟩,⟨Z1316,(R (R Z5234 u23 23) u87 87),Z1316,Z1316⟩,⟨(R u107 Z2239 107),(R (R Z6908 u30 30) u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3321⟩,⟨⟨(R u107 Z556 107),Z4773,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u84 Z1453 84),(R (R Z5532 u23 23) u87 87),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u49 Z2529 49),(R (R Z7193 u30 30) u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3823,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z934,Z4965,Z934,Z934⟩,⟨(R u107 Z1828 107),Z5767,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R (R Z2836 u87 87) u120 120),Z7650,(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨Z261,Z4100,Z261,Z261⟩,⟨Z1124,(R (R (R Z5109 u23 23) u78 78) u87 87),Z1124,Z1124⟩,⟨Z2035,Z6682,Z2035,Z2035⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7805 u104 104),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R Z402 u104 104),Z4432,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1349,Z5257,Z1349,Z1349⟩,⟨(R u45 Z2309 45),Z6997,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3372⟩,⟨⟨(R u80 Z596 80),(R (R Z4817 u23 23) u87 87),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R Z1516 u94 94),(R (R Z5558 u23 23) u87 87),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u49 Z2588 49),Z7398,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3866,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1021 84),Z4990,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1873,Z6054,Z1873,Z1873⟩,⟨(R (R u56 Z2865 56) u64 64),Z7679,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z286,(R Z4168 u78 78),Z286,Z286⟩,⟨(R u56 Z1216 56),(R Z5146 u78 78),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u56 Z2065 56),(R (R Z6784 u30 30) u94 94),(R u56 Z2065 56),(R u56 Z2065 56)⟩,(R u109 Z3151 109)⟩,⟨⟨Z475,Z4556,Z475,Z475⟩,⟨Z1388,Z5302,Z1388,Z1388⟩,⟨(R u45 Z2339 45),(R (R Z7044 u30 30) u94 94),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3413⟩,⟨⟨(R Z665 u78 78),Z4840,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1611,Z5598,Z1611,Z1611⟩,⟨(R u60 (R u56 Z2645 56) 60),(R (R (R Z7455 u30 30) u94 94) u104 104),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3680,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u112 (R u80 Z810 80) 112),Z4888,(R u112 (R u80 Z810 80) 112),(R u112 (R u80 Z810 80) 112)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5654,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2734,(R (R Z7535 u30 30) u94 94),Z2734,Z2734⟩⟩,⟨⟨(R u84 Z183 84),Z4000,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1041 84),Z5020,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1950,Z6466,Z1950,Z1950⟩,⟨Z2979,(R Z7755 u104 104),Z2979,Z2979⟩⟩,⟨⟨Z348,(R (R Z4369 u23 23) u87 87),Z348,Z348⟩,⟨Z1293,Z5213,Z1293,Z1293⟩,⟨(R u43 Z2216 43),(R (R Z6853 u30 30) u94 94),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u128 Z3239 128)⟩,⟨⟨(R u43 Z519 43),Z4744,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u60 Z1420 60),(R (R Z5514 u23 23) u87 87),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u113 Z2514 113),(R (R Z7140 u30 30) u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3733,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z904 u20 20),Z4924,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1775,Z5710,Z1775,Z1775⟩,⟨(R Z2783 u120 120),(R (R Z7602 u30 30) u94 94),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4067 u23 23) u87 87),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1096,(R Z5071 u78 78),Z1096,Z1096⟩,⟨(R (R Z1993 u104 104) u110 110),(R (R Z6582 u30 30) u94 94),(R (R Z1993 u104 104) u110 110),(R (R Z1993 u104 104) u110 110)⟩,⟨(R u60 (R u43 Z3009 43) 60),(R (R (R Z7783 u30 30) u94 94) u104 104),(R u60 (R u43 Z3009 43) 60),(R u60 (R u43 Z3009 43) 60)⟩⟩,⟨⟨(R Z374 u16 16),(R (R Z4396 u23 23) u87 87),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1323,Z5238,Z1323,Z1323⟩,⟨(R u60 (R u43 Z2245 43) 60),(R (R Z6950 u30 30) u94 94),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3326⟩,⟨⟨Z565,Z4777,Z565,Z565⟩,⟨(R Z1489 u30 30),(R (R Z5536 u23 23) u87 87),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u113 Z2549 113),(R (R Z7239 u30 30) u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3829,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z959 u20 20) u23 23),(R (R Z4969 u23 23) u87 87),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1849,Z5788,Z1849,Z1849⟩,⟨(R u56 Z2841 56),(R (R Z7655 u30 30) u94 94),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z265,(R Z4124 u78 78),Z265,Z265⟩,⟨Z1131,(R Z5116 u78 78),Z1131,Z1131⟩,⟨(R (R Z2044 u104 104) u111 111),(R (R Z6722 u30 30) u94 94),(R (R Z2044 u104 104) u111 111),(R (R Z2044 u104 104) u111 111)⟩,⟨(R u45 Z3115 45),(R Z7819 u104 104),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u65 Z437 65),Z4492,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1356 u94 94),Z5267,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u109 Z2322 109),(R (R (R Z7003 u30 30) u94 94) u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3382⟩,⟨⟨Z605,(R (R Z4824 u23 23) u87 87),Z605,Z605⟩,⟨Z1573,(R (R Z5566 u23 23) u87 87),Z1573,Z1573⟩,⟨(R u113 Z2604 113),Z7412,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3578⟩⟩,⟨⟨⟨Z152,Z3875,Z152,Z152⟩,⟨(R u84 Z1025 84),Z4994,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1887 u108 108),(R (R Z6134 u30 30) u94 94),(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨(R u113 Z2921 113),(R (R (R Z7699 u30 30) u94 94) u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4198 u23 23) u87 87),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u84 Z1238 84),(R Z5150 u78 78),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6795,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z483,Z4584,Z483,Z483⟩,⟨Z1397,(R (R Z5421 u23 23) u87 87),Z1397,Z1397⟩,⟨(R u49 Z2490 49),(R Z7089 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3433⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4849,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R Z1620 u87 87),Z5602,(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨Z2681,(R (R Z7459 u30 30) u94 94),Z2681,Z2681⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3641,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z747 u16 16),Z4859,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5611,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2700 49),Z7490,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R Z164 u20 20),Z3880,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1030 84),Z5002,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u45 Z1899 45),Z6226,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2942,(R Z7720 u104 104),Z2942,Z2942⟩⟩,⟨⟨Z305,Z4220,Z305,Z305⟩,⟨Z1267,(R Z5164 u78 78),Z1267,Z1267⟩,⟨Z2175,(R (R Z6820 u30 30) u94 94),Z2175,Z2175⟩,(R u128 Z3185 128)⟩,⟨⟨Z500,Z4620,Z500,Z500⟩,⟨Z1407,(R (R Z5429 u23 23) u87 87),Z1407,Z1407⟩,⟨(R u49 Z2499 49),(R (R Z7109 u30 30) u94 94),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3688,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u112 (R u80 Z823 80) 112),(R Z4908 u78 78),(R u112 (R u80 Z823 80) 112),(R u112 (R u80 Z823 80) 112)⟩,⟨Z1731,Z5664,Z1731,Z1731⟩,⟨Z2754,(R (R Z7569 u30 30) u94 94),Z2754,Z2754⟩⟩,⟨⟨Z189,Z4010,Z189,Z189⟩,⟨Z1067,Z5034,Z1067,Z1067⟩,⟨Z1965,Z6486,Z1965,Z1965⟩,⟨Z2992,Z7763,Z2992,Z2992⟩⟩,⟨⟨Z353,(R (R Z4377 u23 23) u87 87),Z353,Z353⟩,⟨Z1305,(R (R Z5224 u23 23) u87 87),Z1305,Z1305⟩,⟨(R u43 Z2223 43),(R Z6871 u104 104),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R Z3263 u111 111)⟩,⟨⟨(R u43 Z531 43),(R Z4756 u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u60 Z1432 60),(R (R Z5522 u23 23) u87 87),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u113 Z2519 113),Z7149,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3765,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z920 84),Z4931,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1782,Z5737,Z1782,Z1782⟩,⟨(R u56 Z2789 56),(R (R Z7634 u30 30) u94 94),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R u65 Z239 65),Z4076,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1105,(R (R (R Z5102 u23 23) u78 78) u87 87),Z1105,Z1105⟩,⟨Z2006,(R (R Z6595 u30 30) u94 94),Z2006,Z2006⟩,⟨(R u107 Z3044 107),(R (R Z7789 u30 30) u94 94),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z382,(R (R Z4413 u23 23) u87 87),Z382,Z382⟩,⟨Z1336,Z5246,Z1336,Z1336⟩,⟨(R u45 Z2299 45),(R Z6976 u104 104),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3339⟩,⟨⟨(R Z587 u16 16),Z4802,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1506,(R (R Z5544 u23 23) u87 87),Z1506,Z1506⟩,⟨(R u113 Z2554 113),(R (R (R Z7259 u30 30) u94 94) u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3858,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z982,(R (R Z4977 u23 23) u87 87),Z982,Z982⟩,⟨Z1859,Z5962,Z1859,Z1859⟩,⟨(R u56 Z2850 56),Z7662,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z271,(R Z4144 u78 78),Z271,Z271⟩,⟨(R Z1142 u94 94),(R Z5130 u78 78),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u56 Z2052 56),(R (R Z6739 u30 30) u94 94),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u109 Z3137 109),(R Z7835 u104 104),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z455,Z4518,Z455,Z455⟩,⟨Z1361,Z5275,Z1361,Z1361⟩,⟨(R u109 Z2327 109),(R Z7010 u104 104),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3392⟩,⟨⟨(R u45 Z628 45),Z4829,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1582,(R (R Z5586 u23 23) u87 87),Z1582,Z1582⟩,⟨(R u113 Z2616 113),Z7431,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3658,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u80 Z752 80),Z4868,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u128 Z1658 128),Z5623,(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R u113 Z2714 113),(R (R Z7522 u30 30) u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u84 Z173 84),Z3884,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u84 Z1034 84),Z5010,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u109 Z1925 109),Z6318,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u60 Z2957 60),(R (R Z7736 u30 30) u94 94),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z330,Z4252,Z330,Z330⟩,⟨Z1279,(R Z5176 u78 78),Z1279,Z1279⟩,⟨Z2201,(R (R Z6839 u30 30) u94 94),Z2201,Z2201⟩,Z3211⟩,⟨⟨(R Z507 u78 78),Z4732,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1411,Z5462,Z1411,Z1411⟩,⟨(R u113 Z2507 113),Z7115,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3710,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4913 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1756,Z5678,Z1756,Z1756⟩,⟨Z2770,(R Z7591 u104 104),Z2770,Z2770⟩⟩,⟨⟨(R u1 Z201 1),Z4044,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1088,(R (R (R Z5059 u23 23) u78 78) u87 87),Z1088,Z1088⟩,⟨Z1969,Z6554,Z1969,Z1969⟩,⟨(R Z2996 u124 124),(R (R Z7772 u30 30) u94 94),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z359,(R (R Z4382 u23 23) u87 87),Z359,Z359⟩,⟨Z1310,(R (R Z5228 u23 23) u87 87),Z1310,Z1310⟩,⟨(R u107 Z2233 107),Z6893,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u128 (R u112 Z3306 112) 128)⟩,⟨⟨(R u107 Z548 107),(R (R Z4770 u23 23) u87 87),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1442,(R (R Z5526 u23 23) u87 87),Z1442,Z1442⟩,⟨(R u49 Z2525 49),(R Z7159 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3811,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z924 84),Z4954,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u107 Z1818 107),Z5760,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2830,Z7647,Z2830,Z2830⟩⟩,⟨⟨Z255,Z4084,Z255,Z255⟩,⟨Z1114,(R (R (R Z5106 u23 23) u78 78) u87 87),Z1114,Z1114⟩,⟨Z2021,(R Z6661 u104 104),Z2021,Z2021⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7797 u104 104),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z391,(R (R Z4418 u23 23) u87 87),Z391,Z391⟩,⟨Z1343,Z5250,Z1343,Z1343⟩,⟨(R u45 Z2306 45),(R (R Z6983 u30 30) u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3355⟩,⟨⟨(R Z591 u16 16),(R (R Z4814 u23 23) u87 87),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1513 u94 94),(R (R Z5551 u23 23) u87 87),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u113 Z2558 113),(R (R Z7263 u30 30) u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3862,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1018 84),Z4981,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1863,(R (R Z5994 u30 30) u94 94),Z1863,Z1863⟩,⟨(R u56 Z2859 56),(R Z7674 u104 104),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z277,(R Z4156 u78 78),Z277,Z277⟩,⟨(R Z1147 u94 94),(R Z5137 u78 78),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u56 Z2059 56),(R (R Z6755 u30 30) u94 94),(R u56 Z2059 56),(R u56 Z2059 56)⟩,(R u109 Z3145 109)⟩,⟨⟨Z470,Z4550,Z470,Z470⟩,⟨Z1383,Z5291,Z1383,Z1383⟩,⟨(R u45 Z2336 45),(R Z7024 u104 104),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3397⟩,⟨⟨(R u109 Z660 109),Z4837,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1591,Z5592,Z1591,Z1591⟩,⟨(R u60 (R u56 Z2633 56) 60),(R Z7447 u104 104),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3674,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z764,Z4876,Z764,Z764⟩,⟨(R u128 Z1669 128),Z5641,(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨(R u113 Z2725 113),(R (R Z7532 u30 30) u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u84 Z177 84),(R Z3980 u78 78),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z1038 84),Z5014,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1939,Z6390,Z1939,Z1939⟩,⟨(R u60 Z2962 60),(R Z7742 u104 104),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z341,(R (R Z4316 u23 23) u87 87),Z341,Z341⟩,⟨Z1286,(R Z5192 u78 78),Z1286,Z1286⟩,⟨(R Z2205 u108 108),(R (R (R Z6850 u30 30) u94 94) u104 104),(R Z2205 u108 108),(R Z2205 u108 108)⟩,(R Z3236 u64 64)⟩,⟨⟨(R Z511 u78 78),Z4739,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1416,(R (R Z5511 u23 23) u87 87),Z1416,Z1416⟩,⟨(R u113 Z2511 113),Z7134,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3716,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4920 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1771,Z5707,Z1771,Z1771⟩,⟨Z2780,(R (R (R Z7599 u30 30) u94 94) u104 104),Z2780,Z2780⟩⟩,⟨⟨(R u65 Z221 65),Z4054,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1093,(R Z5065 u78 78),Z1093,Z1093⟩,⟨Z1988,(R (R (R Z6577 u30 30) u94 94) u104 104),Z1988,Z1988⟩,⟨(R u60 (R u43 Z3002 43) 60),(R (R Z7777 u30 30) u94 94),(R u60 (R u43 Z3002 43) 60),(R u60 (R u43 Z3002 43) 60)⟩⟩,⟨⟨Z366,(R (R Z4390 u23 23) u87 87),Z366,Z366⟩,⟨Z1317,Z5235,Z1317,Z1317⟩,⟨(R u107 Z2240 107),(R (R Z6937 u30 30) u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3322⟩,⟨⟨(R u107 Z557 107),Z4774,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1462 u124 124),(R (R Z5533 u23 23) u87 87),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u49 Z2530 49),(R (R Z7206 u30 30) u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3826,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z936,(R (R Z4966 u23 23) u87 87),Z936,Z936⟩,⟨(R u107 Z1830 107),Z5772,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R (R Z2837 u87 87) u120 120),(R (R Z7652 u30 30) u94 94),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨Z262,Z4116,Z262,Z262⟩,⟨Z1125,(R (R (R Z5113 u23 23) u78 78) u87 87),Z1125,Z1125⟩,⟨Z2038,Z6694,Z2038,Z2038⟩,⟨(R (R u60 Z3078 60) u64 64),Z7808,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z406,Z4474,Z406,Z406⟩,⟨Z1353,Z5258,Z1353,Z1353⟩,⟨(R u45 Z2310 45),Z6998,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3373⟩,⟨⟨(R u80 Z597 80),(R (R Z4818 u23 23) u87 87),(R u80 Z597 80),(R u80 Z597 80)⟩,⟨(R Z1517 u94 94),(R (R Z5560 u23 23) u87 87),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u49 Z2591 49),Z7400,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3572⟩⟩,⟨⟨⟨Z139,Z3868,Z139,Z139⟩,⟨(R u84 Z1022 84),Z4991,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1879,(R (R Z6066 u30 30) u94 94),Z1879,Z1879⟩,⟨(R (R u56 Z2866 56) u64 64),Z7682,(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z289,(R Z4184 u78 78),Z289,Z289⟩,⟨(R u56 Z1217 56),(R Z5147 u78 78),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u56 Z2068 56),Z6786,(R u56 Z2068 56),(R u56 Z2068 56)⟩,Z3153⟩,⟨⟨Z477,Z4558,Z477,Z477⟩,⟨Z1389,(R (R Z5418 u23 23) u87 87),Z1389,Z1389⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7073 u30 30) u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3415⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4841,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1614,Z5599,Z1614,Z1614⟩,⟨(R u84 Z2664 84),(R (R Z7456 u30 30) u94 94),(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3682,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u112 (R u80 Z812 80) 112),Z4892,(R u112 (R u80 Z812 80) 112),(R u112 (R u80 Z812 80) 112)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5655,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u56 Z2736 56),(R (R Z7537 u30 30) u94 94),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R u84 Z184 84),Z4001,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1042,Z5021,Z1042,Z1042⟩,⟨Z1955,(R Z6470 u104 104),Z1955,Z1955⟩,⟨Z2982,(R Z7756 u104 104),Z2982,Z2982⟩⟩,⟨⟨(R Z349 u87 87),(R (R Z4370 u23 23) u87 87),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1296,Z5220,Z1296,Z1296⟩,⟨(R u43 Z2218 43),(R (R Z6854 u30 30) u94 94),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u128 Z3241 128)⟩,⟨⟨(R u43 Z521 43),Z4749,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u60 Z1423 60),(R (R Z5515 u23 23) u87 87),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u113 Z2515 113),(R (R Z7141 u30 30) u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3735,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z905 u20 20),Z4925,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1778,Z5711,Z1778,Z1778⟩,⟨(R Z2784 u120 120),(R (R Z7603 u30 30) u94 94),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z4068 u23 23) u87 87),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1098,(R Z5072 u78 78),Z1098,Z1098⟩,⟨(R Z1994 u110 110),(R (R Z6586 u30 30) u94 94),(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨(R u43 Z3018 43),(R (R (R Z7784 u30 30) u94 94) u104 104),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4397 u23 23) u87 87),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1327,Z5239,Z1327,Z1327⟩,⟨(R u43 Z2246 43),Z6961,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3327⟩,⟨⟨Z568,Z4782,Z568,Z568⟩,⟨(R Z1490 u30 30),(R (R Z5540 u23 23) u87 87),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u113 Z2550 113),(R (R Z7248 u30 30) u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3830,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z960 u20 20),(R (R Z4970 u23 23) u87 87),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1850,Z5789,Z1850,Z1850⟩,⟨(R u56 Z2843 56),(R (R Z7656 u30 30) u94 94),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z267,(R (R (R Z4134 u23 23) u78 78) u87 87),Z267,Z267⟩,⟨Z1133,(R Z5117 u78 78),Z1133,Z1133⟩,⟨(R (R Z2046 u104 104) u111 111),Z6723,(R (R Z2046 u104 104) u111 111),(R (R Z2046 u104 104) u111 111)⟩,⟨(R u45 Z3117 45),(R Z7820 u104 104),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u65 Z440 65),Z4508,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1357,Z5268,Z1357,Z1357⟩,⟨(R u109 Z2323 109),(R (R Z7004 u30 30) u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3384⟩,⟨⟨(R u80 Z608 80),(R (R Z4825 u23 23) u87 87),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1575,(R (R Z5570 u23 23) u87 87),Z1575,Z1575⟩,⟨(R u113 Z2605 113),(R (R Z7414 u30 30) u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3579⟩⟩,⟨⟨⟨Z154,Z3876,Z154,Z154⟩,⟨(R u84 Z1026 84),Z4995,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R (R Z1888 u104 104) u108 108),Z6174,(R (R Z1888 u104 104) u108 108),(R (R Z1888 u104 104) u108 108)⟩,⟨(R u113 Z2924 113),(R (R Z7700 u30 30) u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4200 u23 23) u87 87),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u84 Z1239 84),(R Z5151 u78 78),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6802,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z488,Z4586,Z488,Z488⟩,⟨Z1398,(R (R Z5422 u23 23) u87 87),Z1398,Z1398⟩,⟨(R u49 Z2491 49),Z7092,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3434⟩,⟨⟨(R Z696 u30 30),Z4851,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R Z1622 u87 87),Z5607,(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u49 Z2688 49),(R Z7462 u104 104),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3653,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z748 u16 16),Z4860,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5615,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2708 113),(R (R Z7492 u30 30) u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z165 u20 20),Z3881,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1031 84),Z5003,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u45 Z1904 45),Z6294,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2946,(R (R Z7733 u30 30) u94 94),Z2946,Z2946⟩⟩,⟨⟨Z309,Z4249,Z309,Z309⟩,⟨Z1275,(R Z5165 u78 78),Z1275,Z1275⟩,⟨Z2176,Z6826,Z2176,Z2176⟩,(R u128 Z3186 128)⟩,⟨⟨Z501,Z4628,Z501,Z501⟩,⟨Z1408,(R (R Z5430 u23 23) u87 87),Z1408,Z1408⟩,⟨(R u49 Z2502 49),Z7111,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3696,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u80 (R Z824 u78 78) 80),(R Z4909 u78 78),(R u80 (R Z824 u78 78) 80),(R u80 (R Z824 u78 78) 80)⟩,⟨Z1742,Z5665,Z1742,Z1742⟩,⟨Z2759,(R (R Z7579 u30 30) u94 94),Z2759,Z2759⟩⟩,⟨⟨Z194,Z4012,Z194,Z194⟩,⟨(R Z1068 u23 23),Z5045,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1966,(R (R Z6498 u30 30) u94 94),Z1966,Z1966⟩,⟨(R Z2993 u124 124),(R (R Z7769 u30 30) u94 94),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z354,(R (R Z4378 u23 23) u87 87),Z354,Z354⟩,⟨Z1306,(R (R Z5225 u23 23) u87 87),Z1306,Z1306⟩,⟨(R u43 Z2224 43),Z6889,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u128 (R u112 Z3293 112) 128)⟩,⟨⟨(R u107 Z542 107),(R Z4757 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1434 u20 20),(R (R Z5523 u23 23) u87 87),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u113 Z2521 113),Z7150,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3771,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z921 84),Z4935,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1784,Z5753,Z1784,Z1784⟩,⟨(R u56 Z2793 56),(R (R Z7643 u30 30) u94 94),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨Z244,Z4078,Z244,Z244⟩,⟨Z1107,(R (R (R Z5103 u23 23) u78 78) u87 87),Z1107,Z1107⟩,⟨Z2017,(R Z6606 u104 104),Z2017,Z2017⟩,⟨(R u107 Z3045 107),(R (R Z7791 u30 30) u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u80 Z384 80),(R (R Z4414 u23 23) u87 87),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1337,Z5247,Z1337,Z1337⟩,⟨(R u45 Z2300 45),Z6977,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3351⟩,⟨⟨(R Z588 u16 16),Z4811,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1507,(R (R Z5545 u23 23) u87 87),Z1507,Z1507⟩,⟨(R u113 Z2555 113),(R (R Z7260 u30 30) u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3859,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z988 u87 87),(R (R Z4978 u23 23) u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1860,Z5974,Z1860,Z1860⟩,⟨(R u56 Z2852 56),Z7663,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z272,(R Z4146 u78 78),Z272,Z272⟩,⟨(R Z1143 u94 94),(R Z5131 u78 78),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2053,Z6740,Z2053,Z2053⟩,⟨(R u109 Z3139 109),(R Z7837 u104 104),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z459,Z4520,Z459,Z459⟩,⟨Z1362,Z5276,Z1362,Z1362⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),(R Z7016 u104 104),(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,Z3393⟩,⟨⟨(R u45 Z634 45),Z4830,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1584,Z5587,Z1584,Z1584⟩,⟨(R u113 Z2617 113),(R (R Z7435 u30 30) u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3660,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u80 Z753 80),Z4869,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u80 Z1659 80),Z5624,(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u113 Z2718 113),(R Z7525 u104 104),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z174,Z3885,Z174,Z174⟩,⟨(R u84 Z1035 84),Z5011,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u109 Z1930 109),Z6334,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u60 Z2958 60),(R (R Z7737 u30 30) u94 94),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z331,(R (R Z4313 u23 23) u87 87),Z331,Z331⟩,⟨Z1281,(R Z5177 u78 78),Z1281,Z1281⟩,⟨(R (R Z2202 u108 108) u110 110),(R Z6842 u104 104),(R (R Z2202 u108 108) u110 110),(R (R Z2202 u108 108) u110 110)⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z508 u78 78),(R Z4733 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1412,Z5508,Z1412,Z1412⟩,⟨(R u113 Z2508 113),Z7116,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3712,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4914 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1768,Z5679,Z1768,Z1768⟩,⟨Z2777,Z7594,Z2777,Z2777⟩⟩,⟨⟨(R u1 Z206 1),Z4048,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1089 u87 87),(R Z5060 u78 78),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1975,Z6558,Z1975,Z1975⟩,⟨Z2997,(R (R Z7773 u30 30) u94 94),Z2997,Z2997⟩⟩,⟨⟨Z360,(R (R Z4383 u23 23) u87 87),Z360,Z360⟩,⟨Z1311,(R (R Z5229 u23 23) u87 87),Z1311,Z1311⟩,⟨(R u107 Z2234 107),(R Z6895 u104 104),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u128 (R (R Z3312 u120 120) u124 124) 128)⟩,⟨⟨(R u107 Z551 107),Z4771,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u84 Z1447 84),(R (R Z5530 u23 23) u87 87),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u49 Z2526 49),(R Z7160 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3813,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z926,Z4960,Z926,Z926⟩,⟨(R u107 Z1819 107),Z5761,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z2834 u120 120),Z7648,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z256,Z4088,Z256,Z256⟩,⟨(R Z1116 u30 30),(R (R (R Z5107 u23 23) u78 78) u87 87),(R Z1116 u30 30),(R Z1116 u30 30)⟩,⟨Z2022,(R Z6662 u104 104),Z2022,Z2022⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7803 u104 104),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u80 Z393 80),(R (R Z4420 u23 23) u87 87),(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1347,Z5251,Z1347,Z1347⟩,⟨(R u45 Z2307 45),(R (R Z6992 u30 30) u94 94),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3357⟩,⟨⟨(R u80 Z592 80),(R (R Z4815 u23 23) u87 87),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R Z1514 u94 94),(R (R Z5553 u23 23) u87 87),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨Z2575,(R Z7278 u104 104),Z2575,Z2575⟩,Z3561⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3863,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1019 84),Z4982,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1866,Z5998,Z1866,Z1866⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z7675 u104 104),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z283,(R Z4162 u78 78),Z283,Z283⟩,⟨Z1201,(R Z5138 u78 78),Z1201,Z1201⟩,⟨(R u56 Z2061 56),Z6779,(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R u109 Z3147 109)⟩,⟨⟨Z471,Z4552,Z471,Z471⟩,⟨Z1385,Z5297,Z1385,Z1385⟩,⟨(R u45 Z2337 45),Z7028,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3399⟩,⟨⟨(R u109 Z663 109),Z4838,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1599,Z5596,Z1599,Z1599⟩,⟨(R u60 (R u56 Z2639 56) 60),(R (R Z7453 u30 30) u94 94),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3675,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z776 u111 111),Z4881,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u128 (R u80 Z1670 80) 128),Z5642,(R u128 (R u80 Z1670 80) 128),(R u128 (R u80 Z1670 80) 128)⟩,⟨(R u113 Z2726 113),(R (R (R Z7533 u30 30) u94 94) u104 104),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u84 Z179 84),(R (R Z3994 u23 23) u87 87),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1039 84),Z5015,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1943,(R (R Z6414 u30 30) u94 94),Z1943,Z1943⟩,⟨Z2965,Z7745,Z2965,Z2965⟩⟩,⟨⟨Z344,Z4362,Z344,Z344⟩,⟨Z1287,(R (R Z5208 u23 23) u87 87),Z1287,Z1287⟩,⟨(R u43 Z2213 43),(R (R Z6851 u30 30) u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3237⟩,⟨⟨Z512,Z4742,Z512,Z512⟩,⟨(R u60 Z1417 60),(R (R Z5512 u23 23) u87 87),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u113 Z2512 113),(R (R Z7138 u30 30) u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3719,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4922,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1772,Z5708,Z1772,Z1772⟩,⟨(R Z2781 u120 120),(R (R Z7600 u30 30) u94 94),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4065 u23 23) u87 87),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1094 u87 87),(R Z5066 u78 78),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R (R Z1990 u104 104) u110 110),(R (R (R Z6578 u30 30) u94 94) u104 104),(R (R Z1990 u104 104) u110 110),(R (R Z1990 u104 104) u110 110)⟩,⟨(R u60 (R u43 Z3005 43) 60),(R (R Z7778 u30 30) u94 94),(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨Z369,(R (R Z4392 u23 23) u87 87),Z369,Z369⟩,⟨Z1321,Z5236,Z1321,Z1321⟩,⟨(R (R (R u107 Z2241 107) u108 108) u111 111),Z6939,(R (R (R u107 Z2241 107) u108 108) u111 111),(R (R (R u107 Z2241 107) u108 108) u111 111)⟩,Z3324⟩,⟨⟨(R u107 Z558 107),Z4775,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1466,(R (R Z5534 u23 23) u87 87),Z1466,Z1466⟩,⟨(R u49 Z2531 49),(R (R Z7218 u30 30) u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3522⟩⟩,⟨⟨⟨Z87,Z3827,Z87,Z87⟩,⟨(R (R Z957 u20 20) u23 23),(R (R Z4967 u23 23) u87 87),(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨Z1833,Z5773,Z1833,Z1833⟩,⟨(R (R Z2838 u87 87) u120 120),(R (R Z7653 u30 30) u94 94),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨Z263,Z4120,Z263,Z263⟩,⟨Z1127,(R (R (R Z5114 u23 23) u78 78) u87 87),Z1127,Z1127⟩,⟨Z2041,Z6713,Z2041,Z2041⟩,⟨Z3105,Z7809,Z3105,Z3105⟩⟩,⟨⟨(R u1 Z414 1),Z4476,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1354 u94 94),Z5259,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u45 Z2311 45),(R (R Z7001 u30 30) u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3375⟩,⟨⟨(R u80 Z602 80),(R (R Z4819 u23 23) u87 87),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1518,(R (R Z5564 u23 23) u87 87),Z1518,Z1518⟩,⟨(R u113 Z2602 113),(R (R Z7402 u30 30) u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3574⟩⟩,⟨⟨⟨Z141,Z3873,Z141,Z141⟩,⟨(R u84 Z1023 84),Z4992,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R (R Z1884 u104 104) u108 108),Z6086,(R (R Z1884 u104 104) u108 108),(R (R Z1884 u104 104) u108 108)⟩,⟨(R u49 Z2902 49),(R (R Z7688 u30 30) u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z292,(R Z4186 u78 78),Z292,Z292⟩,⟨(R u56 Z1221 56),(R Z5148 u78 78),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R Z2071 u48 48),Z6789,(R Z2071 u48 48),(R Z2071 u48 48)⟩,Z3158⟩,⟨⟨Z478,Z4562,Z478,Z478⟩,⟨Z1390,(R (R Z5419 u23 23) u87 87),Z1390,Z1390⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7076 u104 104),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3418⟩,⟨⟨(R Z693 u16 16),Z4847,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1617,Z5600,Z1617,Z1617⟩,⟨(R u84 Z2670 84),(R (R Z7457 u30 30) u94 94),(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3683,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u112 (R u80 Z813 80) 112),Z4903,(R u112 (R u80 Z813 80) 112),(R u112 (R u80 Z813 80) 112)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5661,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u56 Z2748 56),(R Z7540 u104 104),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z185,Z4003,Z185,Z185⟩,⟨(R Z1063 u23 23),Z5022,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1956,Z6474,Z1956,Z1956⟩,⟨Z2989,(R Z7757 u104 104),Z2989,Z2989⟩⟩,⟨⟨(R Z350 u87 87),(R (R Z4373 u23 23) u87 87),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1299,Z5221,Z1299,Z1299⟩,⟨(R u43 Z2220 43),(R Z6857 u104 104),(R u43 Z2220 43),(R u43 Z2220 43)⟩,(R u128 Z3242 128)⟩,⟨⟨(R u43 Z522 43),Z4750,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1425,(R (R Z5519 u23 23) u87 87),Z1425,Z1425⟩,⟨(R u113 Z2516 113),(R (R Z7142 u30 30) u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3739,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z906 u20 20),Z4926,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1779,Z5716,Z1779,Z1779⟩,⟨Z2785,(R Z7606 u104 104),Z2785,Z2785⟩⟩,⟨⟨(R u65 Z232 65),Z4069,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1099,(R (R (R Z5088 u23 23) u78 78) u87 87),Z1099,Z1099⟩,⟨(R (R Z1995 u104 104) u110 110),(R (R Z6590 u30 30) u94 94),(R (R Z1995 u104 104) u110 110),(R (R Z1995 u104 104) u110 110)⟩,⟨(R u107 Z3037 107),(R (R (R Z7785 u30 30) u94 94) u104 104),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4398 u23 23) u87 87),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1330 u30 30),Z5240,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R (R Z6962 u30 30) u94 94),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3328⟩,⟨⟨Z573,Z4783,Z573,Z573⟩,⟨(R Z1491 u30 30),(R (R Z5541 u23 23) u87 87),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u113 Z2551 113),Z7255,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3831,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z970 84),(R (R Z4971 u23 23) u87 87),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1853,Z5801,Z1853,Z1853⟩,⟨(R u56 Z2844 56),(R (R Z7657 u30 30) u94 94),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z268,(R (R (R Z4135 u23 23) u78 78) u87 87),Z268,Z268⟩,⟨Z1134,(R Z5126 u78 78),Z1134,Z1134⟩,⟨(R (R Z2047 u104 104) u111 111),Z6724,(R (R Z2047 u104 104) u111 111),(R (R Z2047 u104 104) u111 111)⟩,⟨(R u45 Z3119 45),(R Z7821 u104 104),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u65 Z443 65),Z4512,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1358 u94 94),Z5269,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u109 Z2324 109),(R (R Z7005 u30 30) u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3385⟩,⟨⟨(R Z615 u108 108),Z4826,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1576,(R (R Z5571 u23 23) u87 87),Z1576,Z1576⟩,⟨(R u113 Z2612 113),(R Z7417 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3581⟩⟩,⟨⟨⟨Z159,Z3877,Z159,Z159⟩,⟨(R u84 Z1027 84),Z4996,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R (R Z1889 u104 104) u108 108),Z6178,(R (R Z1889 u104 104) u108 108),(R (R Z1889 u104 104) u108 108)⟩,⟨(R u113 Z2928 113),(R (R Z7701 u30 30) u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z298 u78 78),Z4202,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R Z1251 u87 87) u120 120),(R Z5156 u78 78),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6807,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z489,Z4588,Z489,Z489⟩,⟨Z1399,(R (R Z5423 u23 23) u87 87),Z1399,Z1399⟩,⟨(R u49 Z2492 49),(R (R Z7098 u30 30) u94 94),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3437⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4852,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R Z1623 u87 87),Z5608,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u49 Z2692 49),Z7465,(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3654,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z749 u16 16),Z4861,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5616,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2712 113),(R (R Z7503 u30 30) u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z166 u20 20),Z3882,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1032 84),Z5004,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u109 Z1918 109),Z6306,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u60 Z2947 60),(R (R Z7734 u30 30) u94 94),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R Z321 u23 23),Z4250,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1276,(R Z5170 u78 78),Z1276,Z1276⟩,⟨Z2177,(R (R Z6830 u30 30) u94 94),Z2177,Z2177⟩,(R u128 Z3195 128)⟩,⟨⟨Z505,Z4688,Z505,Z505⟩,⟨Z1409,Z5441,Z1409,Z1409⟩,⟨(R u49 Z2505 49),(R Z7112 u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3707,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4910 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1754,Z5670,Z1754,Z1754⟩,⟨Z2768,Z7584,Z2768,Z2768⟩⟩,⟨⟨(R u1 Z195 1),Z4016,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1076,Z5046,Z1076,Z1076⟩,⟨Z1967,Z6522,Z1967,Z1967⟩,⟨(R Z2994 u124 124),(R (R (R Z7770 u30 30) u94 94) u104 104),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z356,(R (R Z4380 u23 23) u87 87),Z356,Z356⟩,⟨Z1307,(R (R Z5226 u23 23) u87 87),Z1307,Z1307⟩,⟨(R u43 Z2225 43),Z6891,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u128 Z3294 128)⟩,⟨⟨(R u107 Z545 107),(R Z4761 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1440,(R (R Z5524 u23 23) u87 87),Z1440,Z1440⟩,⟨Z2522,(R Z7152 u104 104),Z2522,Z2522⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3773,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z922 84),Z4936,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u43 Z1789 43),Z5754,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u56 Z2795 56),Z7644,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z247,Z4080,Z247,Z247⟩,⟨Z1108,(R (R (R Z5104 u23 23) u78 78) u87 87),Z1108,Z1108⟩,⟨Z2018,Z6614,Z2018,Z2018⟩,⟨(R Z3047 u124 124),(R (R Z7792 u30 30) u94 94),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u80 Z387 80),(R (R Z4416 u23 23) u87 87),(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1341,Z5248,Z1341,Z1341⟩,⟨(R u45 Z2301 45),Z6978,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3352⟩,⟨⟨Z589,Z4812,Z589,Z589⟩,⟨Z1509,(R (R Z5549 u23 23) u87 87),Z1509,Z1509⟩,⟨(R u113 Z2556 113),(R (R Z7261 u30 30) u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3860,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z1016 84),Z4979,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1861,Z5986,Z1861,Z1861⟩,⟨(R u56 Z2853 56),Z7664,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z273,(R Z4148 u78 78),Z273,Z273⟩,⟨(R Z1145 u94 94),(R Z5132 u78 78),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u56 Z2055 56),(R Z6742 u104 104),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u109 Z3141 109),(R Z7840 u104 104),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨Z460,Z4532,Z460,Z460⟩,⟨Z1365,Z5283,Z1365,Z1365⟩,⟨(R u45 Z2334 45),(R Z7022 u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3394⟩,⟨⟨(R u109 Z657 109),Z4831,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1585,Z5588,Z1585,Z1585⟩,⟨Z2626,Z7440,Z2626,Z2626⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3671,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u80 Z755 80),Z4874,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u128 Z1660 128),Z5626,(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u113 Z2719 113),Z7528,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u84 Z175 84),Z3886,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u84 Z1036 84),Z5012,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u109 Z1931 109),Z6362,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u60 Z2959 60),(R (R Z7738 u30 30) u94 94),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z333,(R (R Z4314 u23 23) u87 87),Z333,Z333⟩,⟨Z1283,(R Z5181 u78 78),Z1283,Z1283⟩,⟨(R (R Z2203 u108 108) u110 110),(R (R Z6848 u30 30) u94 94),(R (R Z2203 u108 108) u110 110),(R (R Z2203 u108 108) u110 110)⟩,(R Z3234 u64 64)⟩,⟨⟨Z509,(R (R Z4737 u23 23) u87 87),Z509,Z509⟩,⟨Z1413,(R (R Z5509 u23 23) u87 87),Z1413,Z1413⟩,⟨(R u113 Z2509 113),(R (R Z7128 u30 30) u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3713,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4915 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1769,Z5685,Z1769,Z1769⟩,⟨Z2778,(R (R Z7597 u30 30) u94 94),Z2778,Z2778⟩⟩,⟨⟨(R u1 Z207 1),(R Z4050 u78 78),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1090 u87 87),(R Z5061 u78 78),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1976,(R (R Z6570 u30 30) u94 94),Z1976,Z1976⟩,⟨(R Z2998 u124 124),(R (R Z7774 u30 30) u94 94),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z363,(R (R Z4384 u23 23) u87 87),Z363,Z363⟩,⟨Z1315,(R (R Z5233 u23 23) u87 87),Z1315,Z1315⟩,⟨(R u107 Z2238 107),Z6898,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3317⟩,⟨⟨(R u107 Z554 107),Z4772,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u84 Z1450 84),(R (R Z5531 u23 23) u87 87),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u49 Z2528 49),(R Z7161 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3817,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z927,Z4964,Z927,Z927⟩,⟨(R u107 Z1827 107),Z5766,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R (R Z2835 u87 87) u120 120),Z7649,(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨Z258,Z4092,Z258,Z258⟩,⟨Z1122,(R (R (R Z5108 u23 23) u78 78) u87 87),Z1122,Z1122⟩,⟨Z2034,(R Z6666 u104 104),Z2034,Z2034⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7804 u104 104),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u80 Z396 80),Z4430,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1348,Z5256,Z1348,Z1348⟩,⟨(R u45 Z2308 45),(R Z6995 u104 104),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3359⟩,⟨⟨Z593,(R (R Z4816 u23 23) u87 87),Z593,Z593⟩,⟨(R Z1515 u94 94),(R (R Z5557 u23 23) u87 87),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u49 Z2579 49),(R Z7280 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3864,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1020 84),Z4985,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1867,Z6018,Z1867,Z1867⟩,⟨(R (R u56 Z2864 56) u64 64),Z7678,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z285,(R Z4166 u78 78),Z285,Z285⟩,⟨Z1215,(R Z5140 u78 78),Z1215,Z1215⟩,⟨Z2062,Z6782,Z2062,Z2062⟩,(R u109 Z3150 109)⟩,⟨⟨Z472,Z4554,Z472,Z472⟩,⟨Z1387,Z5301,Z1387,Z1387⟩,⟨(R u45 Z2338 45),Z7041,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3412⟩,⟨⟨(R u109 Z664 109),Z4839,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1610,Z5597,Z1610,Z1610⟩,⟨(R u56 Z2640 56),(R (R Z7454 u30 30) u94 94),(R u56 Z2640 56),(R u56 Z2640 56)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3677,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u80 Z809 80),Z4882,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u128 (R u80 Z1671 80) 128),Z5653,(R u128 (R u80 Z1671 80) 128),(R u128 (R u80 Z1671 80) 128)⟩,⟨Z2731,(R (R Z7534 u30 30) u94 94),Z2731,Z2731⟩⟩,⟨⟨(R u84 Z181 84),(R (R Z3996 u23 23) u87 87),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1040 84),Z5019,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1947,(R (R Z6458 u30 30) u94 94),Z1947,Z1947⟩,⟨Z2978,(R Z7754 u104 104),Z2978,Z2978⟩⟩,⟨⟨(R Z347 u87 87),Z4364,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1292,Z5210,Z1292,Z1292⟩,⟨(R u43 Z2214 43),(R (R Z6852 u30 30) u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u128 Z3238 128)⟩,⟨⟨(R u43 Z516 43),Z4743,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1419,(R (R Z5513 u23 23) u87 87),Z1419,Z1419⟩,⟨(R u113 Z2513 113),(R (R (R Z7139 u30 30) u94 94) u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3721,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z883,(R (R Z4923 u23 23) u87 87),Z883,Z883⟩,⟨Z1774,Z5709,Z1774,Z1774⟩,⟨(R Z2782 u120 120),(R (R Z7601 u30 30) u94 94),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4066 u23 23) u87 87),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1095,(R Z5067 u78 78),Z1095,Z1095⟩,⟨(R (R Z1991 u104 104) u110 110),(R (R Z6581 u30 30) u94 94),(R (R Z1991 u104 104) u110 110),(R (R Z1991 u104 104) u110 110)⟩,⟨(R u60 (R u43 Z3007 43) 60),(R (R (R Z7782 u30 30) u94 94) u104 104),(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩,⟨⟨Z372,(R (R Z4394 u23 23) u87 87),Z372,Z372⟩,⟨Z1322,Z5237,Z1322,Z1322⟩,⟨(R u43 Z2244 43),(R Z6940 u104 104),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3325⟩,⟨⟨Z559,Z4776,Z559,Z559⟩,⟨Z1477,(R (R Z5535 u23 23) u87 87),Z1477,Z1477⟩,⟨(R u49 Z2532 49),(R (R Z7229 u30 30) u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3524⟩⟩,⟨⟨⟨Z88,Z3828,Z88,Z88⟩,⟨(R (R Z958 u20 20) u23 23),(R (R Z4968 u23 23) u87 87),(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨Z1837,Z5777,Z1837,Z1837⟩,⟨(R Z2839 u87 87),(R (R (R Z7654 u30 30) u94 94) u104 104),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z264,(R Z4122 u78 78),Z264,Z264⟩,⟨Z1128,(R Z5115 u78 78),Z1128,Z1128⟩,⟨(R (R Z2043 u104 104) u111 111),Z6719,(R (R Z2043 u104 104) u111 111),(R (R Z2043 u104 104) u111 111)⟩,⟨(R u45 Z3108 45),Z7812,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u65 Z434 65),Z4480,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1355 u94 94),Z5260,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u45 Z2312 45),(R (R Z7002 u30 30) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3378⟩,⟨⟨(R u80 Z603 80),(R (R Z4820 u23 23) u87 87),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1572,(R (R Z5565 u23 23) u87 87),Z1572,Z1572⟩,⟨(R u113 Z2603 113),(R Z7405 u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3575⟩⟩,⟨⟨⟨Z146,Z3874,Z146,Z146⟩,⟨(R u84 Z1024 84),Z4993,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R (R Z1885 u104 104) u108 108),Z6110,(R (R Z1885 u104 104) u108 108),(R (R Z1885 u104 104) u108 108)⟩,⟨(R u49 Z2911 49),(R (R Z7697 u30 30) u94 94),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4188 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R Z1222 u20 20) u23 23),(R Z5149 u78 78),(R (R Z1222 u20 20) u23 23),(R (R Z1222 u20 20) u23 23)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6793,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R Z3179 u64 64)⟩,⟨⟨Z480,Z4568,Z480,Z480⟩,⟨Z1393,(R (R Z5420 u23 23) u87 87),Z1393,Z1393⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7079,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3432⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4848,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R Z1619 u87 87),Z5601,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z7458 u30 30) u94 94),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3684,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u112 (R u80 Z821 80) 112),(R Z4904 u78 78),(R u112 (R u80 Z821 80) 112),(R u112 (R u80 Z821 80) 112)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5662,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u56 Z2749 56),Z7543,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u84 Z186 84),Z4004,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1064 u23 23),Z5027,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1962,Z6478,Z1962,Z1962⟩,⟨Z2990,Z7759,Z2990,Z2990⟩⟩,⟨⟨(R Z351 u87 87),(R (R Z4374 u23 23) u87 87),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1302,(R (R Z5222 u23 23) u87 87),Z1302,Z1302⟩,⟨(R u43 Z2221 43),Z6860,(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u128 Z3244 128)⟩,⟨⟨(R u43 Z525 43),(R Z4751 u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u60 Z1426 60),(R (R Z5520 u23 23) u87 87),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u113 Z2517 113),(R (R Z7143 u30 30) u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3756,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z907 u20 20),Z4927,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1780,Z5718,Z1780,Z1780⟩,⟨(R Z2786 u120 120),Z7609,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u65 Z233 65),Z4071,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1101,(R Z5091 u78 78),Z1101,Z1101⟩,⟨Z1996,(R (R Z6593 u30 30) u94 94),Z1996,Z1996⟩,⟨(R u107 Z3041 107),(R (R Z7787 u30 30) u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z380,(R (R Z4399 u23 23) u87 87),Z380,Z380⟩,⟨(R Z1333 u30 30),Z5241,(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u43 Z2251 43),Z6972,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3335⟩,⟨⟨Z579,(R (R Z4799 u23 23) u87 87),Z579,Z579⟩,⟨Z1503,(R (R Z5542 u23 23) u87 87),Z1503,Z1503⟩,⟨(R u113 Z2552 113),(R (R Z7257 u30 30) u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3832,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z971 84),(R (R Z4972 u23 23) u87 87),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1856,Z5806,Z1856,Z1856⟩,⟨(R u56 Z2846 56),(R (R Z7658 u30 30) u94 94),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z269,(R (R (R Z4136 u23 23) u78 78) u87 87),Z269,Z269⟩,⟨Z1137,(R Z5127 u78 78),Z1137,Z1137⟩,⟨(R Z2048 u111 111),(R Z6725 u104 104),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u45 Z3121 45),(R Z7833 u104 104),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u65 Z446 65),Z4514,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1359 u94 94),Z5270,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u109 Z2325 109),(R (R Z7006 u30 30) u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3388⟩,⟨⟨Z618,Z4827,Z618,Z618⟩,⟨Z1578,(R (R Z5575 u23 23) u87 87),Z1578,Z1578⟩,⟨(R u113 Z2613 113),Z7419,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3585⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3878,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1028 84),Z5000,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1890,(R (R Z6198 u30 30) u94 94),Z1890,Z1890⟩,⟨(R u113 Z2934 113),(R (R Z7702 u30 30) u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z299 u78 78),Z4217,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1254,(R Z5157 u78 78),Z1254,Z1254⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6809 u30 30) u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R Z3183 u30 30)⟩,⟨⟨Z495,Z4600,Z495,Z495⟩,⟨Z1400,(R (R Z5424 u23 23) u87 87),Z1400,Z1400⟩,⟨(R u49 Z2495 49),(R Z7101 u104 104),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3439⟩,⟨⟨Z724,Z4857,Z724,Z724⟩,⟨Z1625,Z5609,Z1625,Z1625⟩,⟨(R u49 Z2694 49),(R Z7474 u104 104),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3635⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37113 ok37113)
