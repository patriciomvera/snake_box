import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s40319 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522835) (lf 57349) (lf 57349)) (node (lf 1053936882281627786) (lf 900803493190025240) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8560262142083443769540) (lf 116012436537358) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132506789388489) (lf 936853185627668494) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 110511187370117) (lf 3359055) (lf 110511187370117) (lf 110511187370117)) (node (lf 16443187349) (lf 138550948364346) (lf 16443187349) (lf 16443187349)) (node (lf 132505178595533) (lf 1004410480452206634) (lf 132505178595533) (lf 132505178595533)) (node (lf 7584210991) (lf 130852622024764) (lf 7584210991) (lf 7584210991))) (node (node (lf 1243006692703223812) (lf 3375485) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1531963) (lf 954865381221548078) (lf 1531963) (lf 1531963)) (node (lf 8120967257) (lf 129757339058284) (lf 8120967257) (lf 8120967257)) (node (lf 68727329415253) (lf 140748628918310) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12550627467) (lf 109964250415176) (lf 12550627467) (lf 12550627467)) (node (lf 141300197695649) (lf 9150666030031676768320) (lf 141300197695649) (lf 141300197695649)) (node (lf 1925351) (lf 1153055654153191432) (lf 1925351) (lf 1925351)) (node (lf 16980599027) (lf 936853188446240824) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1597575) (lf 3326245) (lf 1597575) (lf 1597575)) (node (lf 61026184060971) (lf 9298077831044803428376) (lf 61026184060971) (lf 61026184060971)) (node (lf 1679437) (lf 14966587428) (lf 1679437) (lf 1679437)) (node (lf 7181262891) (lf 1062930883168141332) (lf 7181262891) (lf 7181262891))) (node (node (lf 10403045515) (lf 3473755) (lf 10403045515) (lf 10403045515)) (node (lf 93696104730989123407757334) (lf 113263388508236) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 942163) (lf 122607358148656) (lf 942163) (lf 942163)) (node (lf 62129856946281) (lf 134154378543220) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1745045) (lf 10201096216) (lf 1745045) (lf 1745045)) (node (lf 138001528610987) (lf 1135020364117164078) (lf 138001528610987) (lf 138001528610987)) (node (lf 761931) (lf 936825697433911304) (lf 761931) (lf 761931)) (node (lf 136905641205973) (lf 1153025969620500522) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 352291) (lf 918841539252813888) (lf 352291) (lf 352291)) (node (lf 97926681079912863791333380) (lf 122604673597448) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693605) (lf 936842190377009164) (lf 7315693605) (lf 7315693605)) (node (lf 141304224719085) (lf 129756331606076) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 9463472261) (lf 3326259) (lf 9463472261) (lf 9463472261)) (node (lf 61027123585039) (lf 16107536496) (lf 61027123585039) (lf 61027123585039)) (node (lf 130305886871693) (lf 116009885581348) (lf 130305886871693) (lf 130305886871693)) (node (lf 68727060930637) (lf 792727003643379754) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1171471) (lf 3211625) (lf 1171471) (lf 1171471)) (node (lf 7010591510958326464662) (lf 136354475212896) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098997070630109332) (lf 1004407182856798264) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 141303419363537) (lf 114360618139684) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10330573011789929414664) (lf 548910) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4362592315) (lf 8265006136212335362102) (lf 4362592315) (lf 4362592315)) (node (lf 6510321741) (lf 114359947821064) (lf 6510321741) (lf 6510321741)) (node (lf 16712130743) (lf 1153022671488221232) (lf 16712130743) (lf 16712130743))) (node (node (lf 12282290311) (lf 1135019269370642508) (lf 12282290311) (lf 12282290311)) (node (lf 4899528711) (lf 140752454746120) (lf 4899528711) (lf 4899528711)) (node (lf 7449927751) (lf 1153049057351761932) (lf 7449927751) (lf 7449927751)) (node (lf 141303956250849) (lf 8781695118660283990078) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 13355786375) (lf 3522881) (lf 13355786375) (lf 13355786375)) (node (lf 11289668611578869858322) (lf 109963377180726) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 114912858300615) (lf 122606687060006) (lf 114912858300615) (lf 114912858300615)) (node (lf 139104396091565) (lf 1098975076840013872) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 149536802717704) (lf 3539313) (lf 149536802717704) (lf 149536802717704)) (node (lf 12953526455) (lf 1080977171810222158) (lf 12953526455) (lf 12953526455)) (node (lf 1728711) (lf 17181597756) (lf 1728711) (lf 1728711)) (node (lf 9445818464107209818288) (lf 114362363183140) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 119307817394313) (lf 13691805772) (lf 119307817394313) (lf 119307817394313)) (node (lf 35738356260921) (lf 9298077849736501100602) (lf 35738356260921) (lf 35738356260921)) (node (lf 141302345375905) (lf 855758700152324104) (lf 141302345375905) (lf 141302345375905)) (node (lf 141303956283577) (lf 140751448440880) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 127555698294950) (lf 105563317338136) (lf 127555698294950) (lf 127555698294950)) (node (lf 12101460469257547055112) (lf 1044957718492545036) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 66528037642341) (lf 114358739042318) (lf 66528037642341) (lf 66528037642341)) (node (lf 3350935) (lf 1071984268622545000) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155655) (lf 3424537) (lf 155655) (lf 155655)) (node (lf 130304007577771) (lf 7379517368183718068248) (lf 130304007577771) (lf 130304007577771)) (node (lf 8560262142083443769480) (lf 1071972719321268238) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638241481) (lf 1153029266276384782) (lf 15638241481) (lf 15638241481))) (node (node (lf 1138699) (lf 3490127) (lf 1138699) (lf 1138699)) (node (lf 16376021140) (lf 116561118134336) (lf 16376021140) (lf 16376021140)) (node (lf 123709085556937) (lf 1044957720505810986) (lf 123709085556937) (lf 123709085556937)) (node (lf 7449927759) (lf 1044939577892864062) (lf 7449927759) (lf 7449927759))) (node (node (lf 10268876947) (lf 3473789) (lf 10268876947) (lf 10268876947)) (node (lf 33539064487979) (lf 927847081589604398) (lf 33539064487979) (lf 33539064487979)) (node (lf 8120901657) (lf 1071984269629177960) (lf 8120901657) (lf 8120901657)) (node (lf 68727329300565) (lf 1071971071664439334) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 10805747853) (lf 123158389325870) (lf 10805747853) (lf 10805747853)) (node (lf 1153027620231119008) (lf 8855446073854818779212) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1990891) (lf 87970325757964) (lf 1990891) (lf 1990891)) (node (lf 16846250171) (lf 140751448506424) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1335443) (lf 3326247) (lf 1335443) (lf 1335443)) (node (lf 34637904994319) (lf 8855446045267516456984) (lf 34637904994319) (lf 34637904994319)) (node (lf 59929625468997) (lf 14161281084) (lf 59929625468997) (lf 59929625468997)) (node (lf 15906726059) (lf 1153051256911921172) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624500363) (lf 3440993) (lf 13624500363) (lf 13624500363)) (node (lf 135802102669491) (lf 136353133035596) (lf 135802102669491) (lf 135802102669491)) (node (lf 1990867) (lf 1004410480854859824) (lf 1990867) (lf 1990867)) (node (lf 1657386792662171752) (lf 1099005863165591656) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10268893331) (lf 878307490654584856) (lf 10268893331) (lf 10268893331)) (node (lf 1126004372998078618) (lf 1080987063388209198) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 12765696388744587329562) (lf 6272532570977943535624) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 16980549861) (lf 1062963872678117418) (lf 16980549861) (lf 16980549861))) (node (node (lf 1466531) (lf 1116999922857476160) (lf 1466531) (lf 1466531)) (node (lf 125907840344261) (lf 1004399483054063624) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906709733) (lf 1153022669072302092) (lf 15906709733) (lf 15906709733)) (node (lf 140754468897004) (lf 1071986461069115452) (lf 140754468897004) (lf 140754468897004)))) (node (node (node (lf 13221601413) (lf 3211577) (lf 13221601413) (lf 13221601413)) (node (lf 1450033) (lf 12482723886) (lf 1450033) (lf 1450033)) (node (lf 130305886822541) (lf 14965768228) (lf 130305886822541) (lf 130305886822541)) (node (lf 13429788191944845590604) (lf 114360619106346) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 113259295359110) (lf 3195245) (lf 113259295359110) (lf 113259295359110)) (node (lf 9076653869361651826838) (lf 138555109113976) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 729111) (lf 140751649833016) (lf 729111) (lf 729111)) (node (lf 132507057856721) (lf 855781789896425508) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10330573028832560971784) (lf 12214362166) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 34638576148527) (lf 9150503894947532996662) (lf 34638576148527) (lf 34638576148527)) (node (lf 8389369933) (lf 1098966279136378888) (lf 8389369933) (lf 8389369933)) (node (lf 2039929) (lf 140749300006960) (lf 2039929) (lf 2039929))) (node (node (lf 1035927981061849222) (lf 1135023667417153620) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893181639) (lf 122604942032908) (lf 13893181639) (lf 13893181639)) (node (lf 16040927463) (lf 87970459975694) (lf 16040927463) (lf 16040927463)) (node (lf 1157563659344281824) (lf 9003083069142965534782) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 11208417415) (lf 3293509) (lf 11208417415) (lf 11208417415)) (node (lf 12550856883) (lf 123157516910646) (lf 12550856883) (lf 12550856883)) (node (lf 131405666967695) (lf 1071979318001647654) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104127393965) (lf 114361155977266) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1812111379) (lf 3277173) (lf 1812111379) (lf 1812111379)) (node (lf 16711622839) (lf 1080980470345105492) (lf 16711622839) (lf 16711622839)) (node (lf 2023647) (lf 1044957721847988286) (lf 2023647) (lf 2023647)) (node (lf 7852679219) (lf 130855843250212) (lf 7852679219) (lf 7852679219))) (node (node (lf 7969822190145161576596) (lf 15033720928) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1441187619047702584) (lf 9298276008120105762874) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1153045214564843680) (lf 936853185225015304) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 9445854497302812360888) (lf 1153055656837546032) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 127555698294920) (lf 116558433779736) (lf 127555698294920) (lf 127555698294920)) (node (lf 128106595147973) (lf 140752454778892) (lf 128106595147973) (lf 128106595147973)) (node (lf 13282196226605860044900) (lf 936842190511226894) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3293449) (lf 140753327751276) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1106053) (lf 3277083) (lf 1106053) (lf 1106053)) (node (lf 129754184655018) (lf 9150422813661565763608) (lf 129754184655018) (lf 129754184655018)) (node (lf 5167996939) (lf 950352989795991572) (lf 5167996939) (lf 5167996939)) (node (lf 16712016073) (lf 140751448162318) (lf 16712016073) (lf 16712016073))) (node (node (lf 1812062219) (lf 3473749) (lf 1812062219) (lf 1812062219)) (node (lf 31339772796967) (lf 138551351017536) (lf 31339772796967) (lf 31339772796967)) (node (lf 8855446076609906966728) (lf 1071979318270083114) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 132507192058063) (lf 140750240350270) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10268876933) (lf 3383707) (lf 10268876933) (lf 10268876933)) (node (lf 67624059232299) (lf 1135012667535654958) (lf 67624059232299) (lf 67624059232299)) (node (lf 14564368537) (lf 1099008066416705644) (lf 14564368537) (lf 14564368537)) (node (lf 139104933028083) (lf 1153052357631524902) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10738630796) (lf 837769597188259894) (lf 10738630796) (lf 10738630796)) (node (lf 1630403) (lf 9298167932724164952142) (lf 1630403) (lf 1630403)) (node (lf 1990819) (lf 855771899526365196) (lf 1990819) (lf 1990819)) (node (lf 68727329366077) (lf 1153055657374416952) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1409359877) (lf 3309867) (lf 1409359877) (lf 1409359877)) (node (lf 25841409253391) (lf 12215222326) (lf 25841409253391) (lf 25841409253391)) (node (lf 12249052438445024641036) (lf 122608298491966) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16846250155) (lf 13959954468) (lf 16846250155) (lf 16846250155))) (node (node (lf 5167489029) (lf 3539297) (lf 5167489029) (lf 5167489029)) (node (lf 135802102669479) (lf 131955220676686) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762974726248130400632900) (lf 1071979318672736304) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1657386792527921200) (lf 140753327358060) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 12282159239) (lf 1116999920173121560) (lf 12282159239) (lf 12282159239)) (node (lf 68723839311931) (lf 1135043453861691438) (lf 68723839311931) (lf 68723839311931)) (node (lf 1728715) (lf 1152999579059339272) (lf 1728715) (lf 1728715)) (node (lf 2023543) (lf 1153049059365027882) (lf 2023543) (lf 2023543))) (node (node (lf 1315106069256880132) (lf 1008916280780783688) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8412670172896167502018) (lf 114358336774152) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676933) (lf 936853185493450764) (lf 15906676933) (lf 15906676933)) (node (lf 210014640652350) (lf 140753863868476) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 1006706695) (lf 3244349) (lf 1006706695) (lf 1006706695)) (node (lf 7583834161) (lf 13825065006) (lf 7583834161) (lf 7583834161)) (node (lf 1062962225558880396) (lf 129757338239012) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507057873069) (lf 828759099197292592) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1006739465) (lf 3285391) (lf 1006739465) (lf 1006739465)) (node (lf 66524279136281) (lf 116559775957038) (lf 66524279136281) (lf 66524279136281)) (node (lf 581655) (lf 122608700391484) (lf 581655) (lf 581655)) (node (lf 132507057660081) (lf 104457765879844) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 101715631349911) (lf 12482797626) (lf 101715631349911) (lf 101715631349911)) (node (lf 106115691405495) (lf 9150593966940080570422) (lf 106115691405495) (lf 106115691405495)) (node (lf 193520556802136) (lf 936839991085285384) (lf 193520556802136) (lf 193520556802136)) (node (lf 13872496543863466164280) (lf 8781505959779352690736) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12416508041) (lf 1117024662070427760) (lf 12416508041) (lf 12416508041)) (node (lf 13893165191) (lf 1004399483322499084) (lf 13893165191) (lf 13893165191)) (node (lf 16577847527) (lf 87970460172302) (lf 16577847527) (lf 16577847527)) (node (lf 1157561459784024256) (lf 1071971073677705284) (lf 1157561459784024256) (lf 1157561459784024256)))) (node (node (node (lf 1677795335) (lf 3408201) (lf 1677795335) (lf 1677795335)) (node (lf 16308986035) (lf 105565599039546) (lf 16308986035) (lf 16308986035)) (node (lf 131405532684431) (lf 1004399485335765034) (lf 131405532684431) (lf 131405532684431)) (node (lf 9298240007368015970476) (lf 114361558630456) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10134659219) (lf 3408249) (lf 10134659219) (lf 10134659219)) (node (lf 16711688377) (lf 900819985864507438) (lf 16711688377) (lf 16711688377)) (node (lf 2023575) (lf 140750239719486) (lf 2023575) (lf 2023575)) (node (lf 16443662515) (lf 140753326932004) (lf 16443662515) (lf 16443662515))) (node (node (lf 1269787) (lf 16643981347) (lf 1269787) (lf 1269787)) (node (lf 106115691389105) (lf 9298077853035035983936) (lf 106115691389105) (lf 106115691389105)) (node (lf 876647) (lf 1044949471886901256) (lf 876647) (lf 876647)) (node (lf 9445854496202495295672) (lf 1153025970157371442) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10994736874783047434250) (lf 138548666662936) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 128107132035269) (lf 950352989393338382) (lf 128107132035269) (lf 128107132035269)) (node (lf 13282196226605860028488) (lf 1153018271159943182) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3260685) (lf 1153051262549065832) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1597573) (lf 3195173) (lf 1597573) (lf 1597573)) (node (lf 129754184654988) (lf 7527172385566955733016) (lf 129754184654988) (lf 129754184654988)) (node (lf 15772278987) (lf 1004410478975811604) (lf 15772278987) (lf 15772278987)) (node (lf 8255283307) (lf 1153055654555844622) (lf 8255283307) (lf 8255283307))) (node (node (lf 9597722763) (lf 3539287) (lf 9597722763) (lf 9597722763)) (node (lf 30239992635415) (lf 123158724870216) (lf 30239992635415) (lf 30239992635415)) (node (lf 1080987069898670280) (lf 140752455024682) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 131957436268750) (lf 140750643003460) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 117108257235077) (lf 3506559) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015911276715) (lf 1117004865827602478) (lf 105015911276715) (lf 105015911276715)) (node (lf 16711885001) (lf 140753461993582) (lf 16711885001) (lf 16711885001)) (node (lf 16443662549) (lf 1153022671085568042) (lf 16443662549) (lf 16443662549))) (node (node (lf 123708011454617) (lf 1080971125435793466) (lf 123708011454617) (lf 123708011454617)) (node (lf 55530505183301) (lf 9298276029010826690656) (lf 55530505183301) (lf 55530505183301)) (node (lf 7852597349) (lf 114358604824588) (lf 7852597349) (lf 7852597349)) (node (lf 14020088513050138345532) (lf 114362363183164) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 4630618117) (lf 3244337) (lf 4630618117) (lf 4630618117)) (node (lf 61026049810447) (lf 13691617356) (lf 61026049810447) (lf 61026049810447)) (node (lf 114912724082885) (lf 130856850292846) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129722712141) (lf 792724804620124198) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 11610988677) (lf 3260771) (lf 11610988677) (lf 11610988677)) (node (lf 100617327796375) (lf 131955623329876) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704738771141) (lf 950363986925699122) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507192107185) (lf 765703198936973348) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 31337759301653) (lf 1409091) (lf 31337759301653) (lf 31337759301653)) (node (lf 173731159212093) (lf 7822257256844736544822) (lf 173731159212093) (lf 173731159212093)) (node (lf 1663131) (lf 792721504474628104) (lf 1663131) (lf 1663131)) (node (lf 974951) (lf 936846590839504944) (lf 974951) (lf 974951))) (node (node (lf 10847144912193109418018) (lf 1135017070347386952) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8412670172895966150788) (lf 1071979315988381704) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449944167) (lf 1044949472155336716) (lf 7449944167) (lf 7449944167)) (node (lf 141304224751809) (lf 1062963874020294718) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 4765048839) (lf 3408193) (lf 4765048839) (lf 4765048839)) (node (lf 132504104607917) (lf 16643981358) (lf 132504104607917) (lf 132504104607917)) (node (lf 1504262753983479878) (lf 950352991003951142) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 139104396091621) (lf 114361021759536) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1225005487863463944) (lf 3441009) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 12953526455) (lf 1116992774689718326) (lf 12953526455) (lf 12953526455)) (node (lf 1827033) (lf 129756532932668) (lf 1827033) (lf 1827033)) (node (lf 141303419117745) (lf 114361960480804) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 119307817394325) (lf 12885450816) (lf 119307817394325) (lf 119307817394325)) (node (lf 12886466746) (lf 8855337977568157040698) (lf 12886466746) (lf 12886466746)) (node (lf 23623114840) (lf 1153018270757289992) (lf 23623114840) (lf 23623114840)) (node (lf 141303956300021) (lf 1044949474571255856) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 15637881009) (lf 11543969816) (lf 15637881009) (lf 15637881009)) (node (lf 40136939708425) (lf 1004407179904008204) (lf 40136939708425) (lf 40136939708425)) (node (lf 15503777959) (lf 1062937482520002574) (lf 15503777959) (lf 15503777959)) (node (lf 3227907) (lf 1153051260133146692) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10268778631) (lf 3375437) (lf 10268778631) (lf 10268778631)) (node (lf 8929061901273685835922) (lf 116560715481146) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8781650092566125265038) (lf 116009885728810) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584211051) (lf 104464342564924) (lf 7584211051) (lf 7584211051))) (node (node (lf 7748434236364146507923) (lf 3506553) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953526425) (lf 864793387331960878) (lf 12953526425) (lf 12953526425)) (node (lf 5973385289) (lf 1062972120760156228) (lf 5973385289) (lf 5973385289)) (node (lf 9224480056519836713138) (lf 936845490656772134) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1269907) (lf 16912449571) (lf 1269907) (lf 1269907)) (node (lf 141300197744817) (lf 9298113881832055013440) (lf 141300197744817) (lf 141300197744817)) (node (lf 1925349) (lf 140751448113160) (lf 1925349) (lf 1925349)) (node (lf 8389615675) (lf 855785088431390776) (lf 8389615675) (lf 8389615675))) (node (node (lf 129204227498123) (lf 1080958478770372632) (lf 129204227498123) (lf 129204227498123)) (node (lf 128106595131529) (lf 1004403881503293454) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835915977) (lf 1153022669206519822) (lf 136904835915977) (lf 136904835915977)) (node (lf 3440913) (lf 1153052362329145452) (lf 3440913) (lf 3440913)))))) (node (node (node (node (node (lf 90117) (lf 3277077) (lf 90117) (lf 90117)) (node (lf 8633913990596238000266) (lf 918817891967942680) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7969930299079227113608) (lf 122609506304014) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16175145189) (lf 1153025967741452302) (lf 16175145189) (lf 16175145189))) (node (node (lf 13490004101) (lf 3408207) (lf 13490004101) (lf 13490004101)) (node (lf 12349489300) (lf 109964048269376) (lf 12349489300) (lf 12349489300)) (node (lf 123709085573321) (lf 116012436766762) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856700463) (lf 17181179964) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1243039678052057092) (lf 3391869) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 34638710399027) (lf 1116994970222805038) (lf 34638710399027) (lf 34638710399027)) (node (lf 6510288921) (lf 130856850686062) (lf 6510288921) (lf 6510288921)) (node (lf 68727597867109) (lf 936853187238281254) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10805797013) (lf 136352529481848) (lf 10805797013) (lf 10805797013)) (node (lf 141300197630113) (lf 8855392028460266979400) (lf 141300197630113) (lf 141300197630113)) (node (lf 1990887) (lf 720654015100207116) (lf 1990887) (lf 1990887)) (node (lf 16980599019) (lf 1153025970560024632) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1204363) (lf 3162407) (lf 1204363) (lf 1204363)) (node (lf 34637904994343) (lf 9298086838244058185752) (lf 34637904994343) (lf 34637904994343)) (node (lf 59928551710789) (lf 116009886548010) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040960235) (lf 140747420958740) (lf 16040960235) (lf 16040960235))) (node (node (lf 11476787339) (lf 3318163) (lf 11476787339) (lf 11476787339)) (node (lf 105015777091763) (lf 116561923440716) (lf 105015777091763) (lf 105015777091763)) (node (lf 679955) (lf 950363986791481392) (lf 679955) (lf 679955)) (node (lf 62129856946225) (lf 17181573280) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14295408773) (lf 13087473688) (lf 14295408773) (lf 14295408773)) (node (lf 138001260109995) (lf 1008922871206674478) (lf 138001260109995) (lf 138001260109995)) (node (lf 1007709) (lf 1152998479547695112) (lf 1007709) (lf 1007709)) (node (lf 16712114405) (lf 936856486041649194) (lf 16712114405) (lf 16712114405))) (node (node (lf 417827) (lf 954870336271843392) (lf 417827) (lf 417827)) (node (lf 97926681115941660810297348) (lf 1004393985495842824) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564549) (lf 936845488911941644) (lf 7852564549) (lf 7852564549)) (node (lf 140754468946164) (lf 17181573180) (lf 140754468946164) (lf 140754468946164)))) (node (node (node (lf 10000343173) (lf 3359031) (lf 10000343173) (lf 10000343173)) (node (lf 91277957943850287122169894) (lf 16644407416) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130306155323589) (lf 122606955348004) (lf 130306155323589) (lf 130306155323589)) (node (lf 68726792429645) (lf 801734202898137130) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 5301985295) (lf 3228009) (lf 5301985295) (lf 5301985295)) (node (lf 9076653869361651925158) (lf 138553498501216) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098995421161226388) (lf 116012436881464) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 141303419363505) (lf 140748897206308) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10330573028832560988180) (lf 1597486) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 35738356211759) (lf 9298023804341949300790) (lf 35738356211759) (lf 35738356211759)) (node (lf 8389402717) (lf 1044923083607834632) (lf 8389402717) (lf 8389402717)) (node (lf 16577880247) (lf 855780690384879664) (lf 16577880247) (lf 16577880247))) (node (node (lf 15503646887) (lf 1008922877850550356) (lf 15503646887) (lf 15503646887)) (node (lf 6912860231) (lf 1004380791624548364) (lf 6912860231) (lf 6912860231)) (node (lf 7449927719) (lf 1153051256375050252) (lf 7449927719) (lf 7449927719)) (node (lf 141303956250817) (lf 1153049060707205182) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 10134610055) (lf 3547567) (lf 10134610055) (lf 10134610055)) (node (lf 11289920815357227327522) (lf 112162400469046) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 131405666967755) (lf 1004407181648838694) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507057627309) (lf 140749300826160) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 149536802701320) (lf 3359091) (lf 149536802701320) (lf 149536802701320)) (node (lf 106115288719513) (lf 1117005968829251662) (lf 106115288719513) (lf 106115288719513)) (node (lf 2023635) (lf 17181696060) (lf 2023635) (lf 2023635)) (node (lf 9445818464106941382832) (lf 140750642249764) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 119309428072601) (lf 13825761358) (lf 119309428072601) (lf 119309428072601)) (node (lf 35738356260913) (lf 9298086856935755857978) (lf 35738356260913) (lf 35738356260913)) (node (lf 1153045214564909264) (lf 114358336585736) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 141303956185273) (lf 1153049059767681072) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 127555161342088) (lf 109961363914776) (lf 127555161342088) (lf 127555161342088)) (node (lf 12101532535098123534344) (lf 1071979316256817164) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 62129454227529) (lf 140747018108942) (lf 62129454227529) (lf 62129454227529)) (node (lf 3482023) (lf 140753059315816) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 155659) (lf 3473689) (lf 155659) (lf 155659)) (node (lf 130303739125901) (lf 7379535382582227583000) (lf 130303739125901) (lf 130303739125901)) (node (lf 8560262142083443753096) (lf 1071979316391034894) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136905372803273) (lf 1044949472289554446) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1006739467) (lf 3375445) (lf 1006739467) (lf 1006739467)) (node (lf 16376070292) (lf 123158187999296) (lf 16376070292) (lf 16376070292)) (node (lf 132505178579145) (lf 1062965521945559082) (lf 132505178579145) (lf 132505178579145)) (node (lf 7449731119) (lf 1062953976402378814) (lf 7449731119) (lf 7449731119))) (node (node (lf 117108257235091) (lf 3506557) (lf 117108257235091) (lf 117108257235091)) (node (lf 33539064487963) (lf 954868679756480558) (lf 33539064487963) (lf 33539064487963)) (node (lf 15101272277) (lf 1099005867393450088) (lf 15101272277) (lf 15101272277)) (node (lf 13724936103172250681444) (lf 140751448358950) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10738679956) (lf 131954482479150) (lf 10738679956) (lf 10738679956)) (node (lf 1153027619828400288) (lf 9298167931624653324364) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1925315) (lf 747685508469276684) (lf 1925315) (lf 1925315)) (node (lf 1135045111048913082) (lf 1153049060304551992) (lf 1135045111048913082) (lf 1135045111048913082)))) (node (node (node (lf 1597587) (lf 3162411) (lf 1597587) (lf 1597587)) (node (lf 61027123601455) (lf 9150593950447406153752) (lf 61027123601455) (lf 61027123601455)) (node (lf 51132458639373) (lf 14966587452) (lf 51132458639373) (lf 51132458639373)) (node (lf 16846282987) (lf 96767761055780) (lf 16846282987) (lf 16846282987))) (node (node (lf 7453250302387237781643) (lf 3473761) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105015777091751) (lf 138552156323916) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728659) (lf 116012436815920) (lf 1728659) (lf 1728659)) (node (lf 13577312605488510992432) (lf 140753058922600) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10268893319) (lf 900809545872900120) (lf 10268893319) (lf 10268893319)) (node (lf 1126004372998013082) (lf 1117015860944044078) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1827019) (lf 7231763262812585050120) (lf 1827019) (lf 1827019)) (node (lf 16980549845) (lf 1071971071932874794) (lf 16980549845) (lf 16980549845))) (node (node (lf 160531180961796) (lf 1135014321366990912) (lf 160531180961796) (lf 160531180961796)) (node (lf 112713432342661) (lf 1004403881100640264) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443580645) (lf 114358605021196) (lf 16443580645) (lf 16443580645)) (node (lf 210014909153390) (lf 1099008059235991612) (lf 210014909153390) (lf 210014909153390)))) (node (node (node (lf 13221666949) (lf 3277113) (lf 13221666949) (lf 13221666949)) (node (lf 4362477615) (lf 12885426222) (lf 4362477615) (lf 4362477615)) (node (lf 1062963875027697860) (lf 122608297689124) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 13429788193594314358860) (lf 1062942981286101034) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 13825597578) (lf 3244397) (lf 13825597578) (lf 13825597578)) (node (lf 1515577) (lf 100067101294638) (lf 1515577) (lf 1515577)) (node (lf 680007) (lf 140752455139384) (lf 680007) (lf 680007)) (node (lf 132507057856689) (lf 140749434142756) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 88520954929301) (lf 13087719478) (lf 88520954929301) (lf 88520954929301)) (node (lf 4228341815) (lf 9298077847537477845046) (lf 4228341815) (lf 4228341815)) (node (lf 1843423) (lf 140748226887688) (lf 1843423) (lf 1843423)) (node (lf 66528440393833) (lf 936853187909369904) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12416589991) (lf 1080987068958376032) (lf 12416589991) (lf 12416589991)) (node (lf 15503794375) (lf 1004393985764278284) (lf 15503794375) (lf 15503794375)) (node (lf 16577798375) (lf 747685508603494414) (lf 16577798375) (lf 16577798375)) (node (lf 1157563659344281792) (lf 1153052359242137662) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 13356032135) (lf 3342661) (lf 13356032135) (lf 13356032135)) (node (lf 12282388627) (lf 131953610063926) (lf 12282388627) (lf 12282388627)) (node (lf 131405532717255) (lf 140751649685542) (lf 131405532717255) (lf 131405532717255)) (node (lf 9298240007368016167116) (lf 140749435043890) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 3422724115) (lf 3342709) (lf 3422724115) (lf 3422724115)) (node (lf 136901614297241) (lf 1080987067414872160) (lf 136901614297241) (lf 136901614297241)) (node (lf 1826967) (lf 1062965523287736382) (lf 1826967) (lf 1826967)) (node (lf 111830139851395719213236274) (lf 134154378182692) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 7969822186296669536392) (lf 15033983072) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1441187619047702576) (lf 9298059838636526469184) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 843877) (lf 1153025967338799112) (lf 843877) (lf 843877)) (node (lf 9445854497302812229816) (lf 1062947375842558002) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1400875) (lf 123155503644696) (lf 1400875) (lf 1400875)) (node (lf 110514274869385) (lf 122606285078542) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282160193960349040712) (lf 1153014972625010702) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3178765) (lf 140753461969006) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1138821) (lf 3293467) (lf 1138821) (lf 1138821)) (node (lf 1062946280693907596) (lf 9297996766251510611992) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 13893214411) (lf 1004396185324437524) (lf 13893214411) (lf 13893214411)) (node (lf 9150666052579048063176) (lf 1153049057485979662) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 2885804043) (lf 3490133) (lf 2885804043) (lf 2885804043)) (node (lf 34638441930791) (lf 112163608428616) (lf 34638441930791) (lf 34638441930791)) (node (lf 1008921229322191048) (lf 1098994318964588586) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1080995317913796814) (lf 114362363936836) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1253525) (lf 3408255) (lf 1253525) (lf 1253525)) (node (lf 34638576115755) (lf 954873077803057198) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101272265) (lf 140753326932051) (lf 15101272265) (lf 15101272265)) (node (lf 16712114419) (lf 936845490925207594) (lf 16712114419) (lf 16712114419))) (node (node (lf 12953329817) (lf 837769590745808950) (lf 12953329817) (lf 12953329817)) (node (lf 1663171) (lf 9298239990318203011150) (lf 1663171) (lf 1663171)) (node (lf 8929278100447367282850) (lf 114359947853836) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 68726792364093) (lf 114361960480828) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 2483101701) (lf 3457327) (lf 2483101701) (lf 2483101701)) (node (lf 61026049810471) (lf 12483657786) (lf 61026049810471) (lf 61026049810471)) (node (lf 12249124496039062568972) (lf 14161674400) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 15772246187) (lf 129753110380580) (lf 15772246187) (lf 15772246187))) (node (node (lf 1207006482449645572) (lf 3162467) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 105015642841255) (lf 136353267253326) (lf 105015642841255) (lf 105015642841255)) (node (lf 102762089264516544363790356) (lf 1099000916437008432) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192107241) (lf 1099009161700474990) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 819738705199775878) (lf 1135014318682636312) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 173727132655674) (lf 7084387493895012302902) (lf 173727132655674) (lf 173727132655674)) (node (lf 2056403) (lf 936830095480487944) (lf 2056403) (lf 2056403)) (node (lf 991351) (lf 1153051258388316202) (lf 991351) (lf 991351))) (node (node (lf 1368103) (lf 1080973872671359048) (lf 1368103) (lf 1368103)) (node (lf 7822338331541218279556) (lf 116012436488200) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443547845) (lf 1153025967607234572) (lf 16443547845) (lf 16443547845)) (node (lf 1720442135784570942) (lf 936856487383826494) (lf 1720442135784570942) (lf 1720442135784570942)))) (node (node (node (lf 2617319431) (lf 3277117) (lf 2617319431) (lf 2617319431)) (node (lf 1369155863667154990) (lf 14227767342) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1062963875027648652) (lf 130856849883172) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 139104127639757) (lf 96767761154096) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 3288457229) (lf 3342703) (lf 3288457229) (lf 3288457229)) (node (lf 66524816023577) (lf 837769597792239670) (lf 66524816023577) (lf 66524816023577)) (node (lf 974871) (lf 14161674300) (lf 974871) (lf 974871)) (node (lf 141303419314385) (lf 13959135268) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 101715094462601) (lf 13087752250) (lf 101715094462601) (lf 101715094462601)) (node (lf 105565935583414) (lf 9298167919530025418806) (lf 105565935583414) (lf 105565935583414)) (node (lf 193520556802136) (lf 936842190108573704) (lf 193520556802136) (lf 193520556802136)) (node (lf 13872496543863466033208) (lf 1153025970023153712) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 15637880999) (lf 1135039060579942512) (lf 15637880999) (lf 15637880999)) (node (lf 15503777927) (lf 1004403881369075724) (lf 15503777927) (lf 15503777927)) (node (lf 16040911047) (lf 855771899660582926) (lf 16040911047) (lf 16040911047)) (node (lf 9482761497348356702400) (lf 140751448604740) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 1677795333) (lf 3424585) (lf 1677795333) (lf 1677795333)) (node (lf 16308920467) (lf 109963645616186) (lf 16308920467) (lf 16308920467)) (node (lf 8781650092566125297862) (lf 950357389318963242) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9298226494919463764140) (lf 1062950677867495480) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 12013707411) (lf 3424633) (lf 12013707411) (lf 12013707411)) (node (lf 1515673) (lf 918834384642424878) (lf 1515673) (lf 1515673)) (node (lf 9076798002143725928598) (lf 140751649882174) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16846348531) (lf 140753461166116) (lf 16846348531) (lf 16846348531))) (node (node (lf 3959644179) (lf 16644333688) (lf 3959644179) (lf 3959644179)) (node (lf 106115691389089) (lf 9150512907644345892928) (lf 106115691389089) (lf 106115691389089)) (node (lf 942183) (lf 1062963870396416008) (lf 942183) (lf 942183)) (node (lf 2056315) (lf 1153029268692303922) (lf 2056315) (lf 2056315))) (node (node (lf 10994736881380117200906) (lf 819749700382408728) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 114912455598217) (lf 1004396184921784334) (lf 114912455598217) (lf 114912455598217)) (node (lf 136905372803303) (lf 936846588557803534) (lf 136905372803303) (lf 136905372803303)) (node (lf 3293453) (lf 9003083092232709718120) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1138823) (lf 3227941) (lf 1138823) (lf 1138823)) (node (lf 26941189349415) (lf 7822320290746845429784) (lf 26941189349415) (lf 26941189349415)) (node (lf 13893197963) (lf 122609506353172) (lf 13893197963) (lf 13893197963)) (node (lf 7315742795) (lf 855771900063236116) (lf 7315742795) (lf 7315742795))) (node (node (lf 10403029131) (lf 3359067) (lf 10403029131) (lf 10403029131)) (node (lf 34638307581975) (lf 131954818023496) (lf 34638307581975) (lf 34638307581975)) (node (lf 1080987069898653896) (lf 1004400585250062384) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 131957436235982) (lf 127557308776552) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 14295441557) (lf 3539327) (lf 14295441557) (lf 14295441557)) (node (lf 105015911276699) (lf 1135019264605519918) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564270233) (lf 140753462091886) (lf 14564270233) (lf 14564270233)) (node (lf 139104933028069) (lf 1062942977796046890) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 123158188531864) (lf 1116999922454822970) (lf 123158188531864) (lf 123158188531864)) (node (lf 55531042054213) (lf 1004379691844468744) (lf 55531042054213) (lf 55531042054213)) (node (lf 7047258181) (lf 140746883891212) (lf 7047258181) (lf 7047258181)) (node (lf 141304224768245) (lf 1062957271447273532) (lf 141304224768245) (lf 141304224768245)))) (node (node (node (lf 2483200005) (lf 3162419) (lf 2483200005) (lf 2483200005)) (node (lf 34637770711055) (lf 13825835086) (lf 34637770711055) (lf 34637770711055)) (node (lf 130306155323595) (lf 17181179987) (lf 130306155323595) (lf 130306155323595)) (node (lf 68726792478797) (lf 114360350670886) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 13758472325) (lf 3309923) (lf 13758472325) (lf 13758472325)) (node (lf 135801968418983) (lf 136353669906516) (lf 135801968418983) (lf 135801968418983)) (node (lf 134704470204565) (lf 1004410480989077554) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419363561) (lf 801731996492808228) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 31337759301641) (lf 1597612) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564735) (lf 9297996782744185028662) (lf 1564735) (lf 1564735)) (node (lf 2056347) (lf 87970057519112) (lf 2056347) (lf 2056347)) (node (lf 974903) (lf 1153019372953288752) (lf 974903) (lf 974903))) (node (node (lf 10847144907794593103878) (lf 1008918479804039244) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1630279) (lf 1099000913752653832) (lf 1630279) (lf 1630279)) (node (lf 7986815079) (lf 1062963870664851468) (lf 7986815079) (lf 7986815079)) (node (lf 141304224686305) (lf 1071971073275052094) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 9597689991) (lf 3440961) (lf 9597689991) (lf 9597689991)) (node (lf 16174817457) (lf 16912449582) (lf 16174817457) (lf 16174817457)) (node (lf 1504245711217672206) (lf 1004396186532397094) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 132507057823949) (lf 1044931881311469616) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 149534520999944) (lf 3457393) (lf 149534520999944) (lf 149534520999944)) (node (lf 1515703) (lf 900822191598796858) (lf 1515703) (lf 1515703)) (node (lf 1777863) (lf 129757338239036) (lf 1777863) (lf 1777863)) (node (lf 9445818464107210014928) (lf 1062953972912341028) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 101715094446217) (lf 13087801408) (lf 101715094446217) (lf 101715094446217)) (node (lf 12886466742) (lf 9150485882748046737466) (lf 12886466742) (lf 12886466742)) (node (lf 141302345441489) (lf 936846588155150344) (lf 141302345441489) (lf 141302345441489)) (node (lf 141303956300009) (lf 1062963873080770608) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 15637815433) (lf 10200924184) (lf 15637815433) (lf 15637815433)) (node (lf 57729259986953) (lf 1004410478438940684) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076870068535266164902) (lf 1071944681774759950) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3252619) (lf 1153052359644790852) (lf 3252619) (lf 3252619)))) (node (node (node (lf 110511187370119) (lf 3391821) (lf 110511187370119) (lf 110511187370119)) (node (lf 12416606357) (lf 123157785346106) (lf 12416606357) (lf 12416606357)) (node (lf 8781650092016033906830) (lf 950363986388828202) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856929871) (lf 13959954492) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1220629) (lf 3539321) (lf 1220629) (lf 1220629)) (node (lf 16711688377) (lf 900822184887795758) (lf 16711688377) (lf 16711688377)) (node (lf 8120901717) (lf 1099000917779185732) (lf 8120901717) (lf 8120901717)) (node (lf 2007157) (lf 1153018272770555942) (lf 2007157) (lf 2007157))) (node (node (lf 1269899) (lf 16912769148) (lf 1269899) (lf 1269899)) (node (lf 141300197744801) (lf 8855446067257749012544) (lf 141300197744801) (lf 141300197744801)) (node (lf 1990885) (lf 1153049057083326472) (lf 1990885) (lf 1990885)) (node (lf 1007731) (lf 114361557811256) (lf 1007731) (lf 1007731))) (node (node (lf 129205167022219) (lf 1116987275789402136) (lf 129205167022219) (lf 129205167022219)) (node (lf 128107668971721) (lf 122605076447246) (lf 128107668971721) (lf 128107668971721)) (node (lf 16712016103) (lf 114358739238926) (lf 16712016103) (lf 16712016103)) (node (lf 3457297) (lf 1153055660864077932) (lf 3457297) (lf 3457297)))))) (node (node (node (node (node (lf 155653) (lf 3375385) (lf 155653) (lf 155653)) (node (lf 1053944578863022218) (lf 1008889885857529880) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8560226109437932765320) (lf 1044957718626762766) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136904835899593) (lf 936856484162600974) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 13490135177) (lf 3440975) (lf 13490135177) (lf 13490135177)) (node (lf 16376070322) (lf 112163071557696) (lf 16376070322) (lf 16376070322)) (node (lf 132505178595529) (lf 122609506533418) (lf 132505178595529) (lf 132505178595529)) (node (lf 7449960527) (lf 882809991307231294) (lf 7449960527) (lf 7449960527))) (node (node (lf 1243039678253408260) (lf 3416479) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 34638710399019) (lf 1135009369000722478) (lf 34638710399019) (lf 34638710399019)) (node (lf 8120901705) (lf 17181573203) (lf 8120901705) (lf 8120901705)) (node (lf 68727597867093) (lf 1153025969352065062) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10805797005) (lf 107215269134382) (lf 10805797005) (lf 10805797005)) (node (lf 869299194036617376) (lf 9150666034429723279432) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1892547) (lf 936826797213990924) (lf 1892547) (lf 1892547)) (node (lf 16980598971) (lf 1153029269094957112) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1335435) (lf 3211559) (lf 1335435) (lf 1335435)) (node (lf 26941189316623) (lf 8265096191712208519192) (lf 26941189316623) (lf 26941189316623)) (node (lf 42336231399437) (lf 122607358967856) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846266603) (lf 936856484565254164) (lf 16846266603) (lf 16846266603))) (node (node (lf 13624270987) (lf 3375457) (lf 13624270987) (lf 13624270987)) (node (lf 101717107957927) (lf 123158993305676) (lf 101717107957927) (lf 101717107957927)) (node (lf 1745107) (lf 1004407182319927344) (lf 1745107) (lf 1745107)) (node (lf 62129856913457) (lf 1062977066146562152) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1677910035) (lf 837753097467224088) (lf 1677910035) (lf 1677910035)) (node (lf 855786745484361882) (lf 1080980466318344238) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1007699) (lf 720654014831771656) (lf 1007699) (lf 1007699)) (node (lf 16712114389) (lf 1153029268155433002) (lf 16712114389) (lf 16712114389))) (node (node (lf 1368227) (lf 1008913531800387648) (lf 1368227) (lf 1368227)) (node (lf 97926681115943859833552900) (lf 950352988990685192) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564517) (lf 1153018271025725452) (lf 7852564517) (lf 7852564517)) (node (lf 140754468946156) (lf 1062977062656868412) (lf 140754468946156) (lf 140754468946156)))) (node (node (node (lf 13221568645) (lf 3424567) (lf 13221568645) (lf 13221568645)) (node (lf 91277957943850287122169870) (lf 16912842876) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912724033677) (lf 122607358050340) (lf 114912724033677) (lf 114912724033677)) (node (lf 13429788193594314408036) (lf 93469226270762) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9597698182) (lf 3342697) (lf 9597698182) (lf 9597698182)) (node (lf 9076653869361651925142) (lf 136355548954736) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 729159) (lf 1044957721445335096) (lf 729159) (lf 729159)) (node (lf 132507191877809) (lf 114361020842020) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 84628054252196339615170568) (lf 12214255651) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 4362592311) (lf 9150485880549023481910) (lf 4362592311) (lf 4362592311)) (node (lf 6241820749) (lf 1062937482117349384) (lf 6241820749) (lf 6241820749)) (node (lf 16577781943) (lf 114361020940336) (lf 16577781943) (lf 16577781943))) (node (node (lf 15503515783) (lf 1080980471888609364) (lf 15503515783) (lf 15503515783)) (node (lf 5302181895) (lf 1004384090159480844) (lf 5302181895) (lf 5302181895)) (node (lf 7986798631) (lf 1153052355886694412) (lf 7986798631) (lf 7986798631)) (node (lf 141303956119745) (lf 8781713133058793504830) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 11208351879) (lf 3227973) (lf 11208351879) (lf 11208351879)) (node (lf 11289920813158002606098) (lf 113261912113206) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 114912858300559) (lf 1004410480183771174) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104127590573) (lf 97867272781874) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1204243) (lf 3391859) (lf 1204243) (lf 1204243)) (node (lf 136902151184567) (lf 1135020367338766414) (lf 136902151184567) (lf 136902151184567)) (node (lf 1728663) (lf 116012436930622) (lf 1728663) (lf 1728663)) (node (lf 9445818463007429755056) (lf 127557308317732) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 6789122479188201341064) (lf 13826023502) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 35738356228145) (lf 9150539925943575281722) (lf 35738356228145) (lf 35738356228145)) (node (lf 1013431976446263456) (lf 1062924286098374664) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 141303956054201) (lf 1153051258790969392) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 127555698213000) (lf 112160387203096) (lf 127555698213000) (lf 127555698213000)) (node (lf 12101532535098123517960) (lf 1099000914021089292) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 66527500738633) (lf 936839991487938574) (lf 66527500738633) (lf 66527500738633)) (node (lf 3514795) (lf 1071986467645800556) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548875) (lf 3490073) (lf 548875) (lf 548875)) (node (lf 130304007577741) (lf 7527109335172172431384) (lf 130304007577741) (lf 130304007577741)) (node (lf 1663051) (lf 140751649488910) (lf 1663051) (lf 1663051)) (node (lf 16712081641) (lf 1062963870799069198) (lf 16712081641) (lf 16712081641))) (node (node (lf 1812045835) (lf 3391829) (lf 1812045835) (lf 1812045835)) (node (lf 1499191) (lf 131954281152576) (lf 1499191) (lf 1499191)) (node (lf 132506252353741) (lf 1062972119015325738) (lf 132506252353741) (lf 132506252353741)) (node (lf 110620845065368920025317422) (lf 1071961175657136190) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1220755) (lf 3539325) (lf 1220755) (lf 1220755)) (node (lf 67624059232307) (lf 1008911876090232878) (lf 67624059232307) (lf 67624059232307)) (node (lf 14564368585) (lf 140753059340392) (lf 14564368585) (lf 14564368585)) (node (lf 13724936101522781798484) (lf 1153049059096592422) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10738679948) (lf 136352529055790) (lf 10738679948) (lf 10738679948)) (node (lf 565315) (lf 9298239989218691383372) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 792721504743063564) (lf 1925283) (lf 1925283)) (node (lf 2072701) (lf 1153051259327840312) (lf 2072701) (lf 2072701)))) (node (node (node (lf 7158066364012550996100) (lf 3195179) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61026184060943) (lf 9298275989428408090648) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928551661581) (lf 104464342736958) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943819) (lf 10737909796) (lf 16040943819) (lf 16040943819))) (node (node (lf 1155085) (lf 3490145) (lf 1155085) (lf 1155085)) (node (lf 105015777091735) (lf 116562057658446) (lf 105015777091735) (lf 105015777091735)) (node (lf 1744981) (lf 122609506582576) (lf 1744981) (lf 1744981)) (node (lf 1657386792662171696) (lf 1071986464424575084) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 12282175639) (lf 918823944382414872) (lf 12282175639) (lf 12282175639)) (node (lf 1126002723126591642) (lf 1135030259721961518) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 2056415) (lf 936826796945555464) (lf 2056415) (lf 2056415)) (node (lf 16443547861) (lf 1098992669697146922) (lf 16443547861) (lf 16443547861))) (node (node (lf 160535408844834) (lf 918844288233209928) (lf 160535408844834) (lf 160535408844834)) (node (lf 125908377215173) (lf 122604673794056) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638241477) (lf 1062926485121630220) (lf 15638241477) (lf 15638241477)) (node (lf 210014909153342) (lf 140753326932028) (lf 210014909153342) (lf 210014909153342)))) (node (node (node (lf 882786900221427845) (lf 3178813) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 62126769446959) (lf 13422362670) (lf 62126769446959) (lf 62126769446959)) (node (lf 936861435992506508) (lf 14966980644) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 139104396091627) (lf 140748898172970) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13825597574) (lf 3342701) (lf 13825597574) (lf 13825597574)) (node (lf 35737953558553) (lf 109962706092078) (lf 35737953558553) (lf 35737953558553)) (node (lf 679959) (lf 116011227922492) (lf 679959) (lf 679959)) (node (lf 141303419347153) (lf 1044936275599491108) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 84122774184073) (lf 12482723875) (lf 84122774184073) (lf 84122774184073)) (node (lf 4228341807) (lf 9150512902146787754038) (lf 4228341807) (lf 4228341807)) (node (lf 1827023) (lf 114358336389128) (lf 1827023) (lf 1827023)) (node (lf 66528306077753) (lf 8560145030894435418160) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 11879637129) (lf 1117015865977405536) (lf 11879637129) (lf 11879637129)) (node (lf 13490512007) (lf 950352989259120652) (lf 13490512007) (lf 13490512007)) (node (lf 15638257863) (lf 792721504877281294) (lf 15638257863) (lf 15638257863)) (node (lf 1157563659344150720) (lf 1044949475913433156) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 7305658333200028598407) (lf 3211591) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16308953267) (lf 136351656640566) (lf 16308953267) (lf 16308953267)) (node (lf 113813078204559) (lf 140752454991910) (lf 113813078204559) (lf 113813078204559)) (node (lf 9298240007368016167084) (lf 101165807665208) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1812127763) (lf 3252619) (lf 1812127763) (lf 1812127763)) (node (lf 1581241) (lf 837769590141796398) (lf 1581241) (lf 1581241)) (node (lf 2023623) (lf 1071972722542493758) (lf 2023623) (lf 2023623)) (node (lf 16577896691) (lf 17181573156) (lf 16577896691) (lf 16577896691))) (node (node (lf 7969822190145161576584) (lf 16107462768) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1441187619047669808) (lf 7600977398250670227520) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 876645) (lf 936856483759947784) (lf 876645) (lf 876645)) (node (lf 9187586568371679461560) (lf 140749434224690) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10994520702000933650442) (lf 131951596797976) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 128107132035271) (lf 122605076250638) (lf 128107132035271) (lf 128107132035271)) (node (lf 13282196222757368004680) (lf 936845489046159374) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3195149) (lf 140753864622196) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1204357) (lf 3326235) (lf 1204357) (lf 1204357)) (node (lf 1062946280693907596) (lf 7600923333064909127704) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 15772262603) (lf 1004399483859370004) (lf 15772262603) (lf 15772262603)) (node (lf 1925227) (lf 1153051256509267982) (lf 1925227) (lf 1925227))) (node (node (lf 2885902347) (lf 3359063) (lf 2885902347) (lf 2885902347)) (node (lf 31339772698647) (lf 113263120072776) (lf 31339772698647) (lf 31339772698647)) (node (lf 1080978823360118984) (lf 1099000916034355242) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 131957436268774) (lf 1044942876427747396) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 14295441557) (lf 3441023) (lf 14295441557) (lf 14295441557)) (node (lf 34638576050203) (lf 1080973869248479278) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711950553) (lf 140753327775852) (lf 16711950553) (lf 16711950553)) (node (lf 139104664576213) (lf 1153018273038991402) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 15100813465) (lf 918836583665713187) (lf 15100813465) (lf 15100813465)) (node (lf 1613893) (lf 9150593983432754987092) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 1071944681640542220) (lf 1876069) (lf 1876069)) (node (lf 14020088513050675347548) (lf 1062953972912341052) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 4630585349) (lf 3178801) (lf 4630585349) (lf 4630585349)) (node (lf 34637770743823) (lf 12886310976) (lf 34637770743823) (lf 34637770743823)) (node (lf 12249124504285601153036) (lf 14966980768) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 9224444023324234301610) (lf 134151156957220) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11610988683) (lf 3195235) (lf 11610988683) (lf 11610988683)) (node (lf 105015642841239) (lf 138552290541646) (lf 105015642841239) (lf 105015642841239)) (node (lf 102762974726248130400632852) (lf 140751649767472) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419363565) (lf 140753461575790) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1253401) (lf 1409059) (lf 1253401) (lf 1253401)) (node (lf 1423205656265465914) (lf 7527109351664846848054) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1728667) (lf 87970057322504) (lf 1728667) (lf 1728667)) (node (lf 8121147447) (lf 1153052357899960362) (lf 8121147447) (lf 8121147447))) (node (node (lf 56628540203047) (lf 1080973874818842696) (lf 56628540203047) (lf 56628540203047)) (node (lf 8412634141899923931268) (lf 122609506254856) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1099008067021611204) (lf 936856484028383244) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 141304224751857) (lf 1153029269497610302) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 2617368583) (lf 3350935) (lf 2617368583) (lf 2617368583)) (node (lf 12953460909) (lf 15033172014) (lf 12953460909) (lf 12953460909)) (node (lf 1695823) (lf 17181597732) (lf 1695823) (lf 1695823)) (node (lf 139104127639725) (lf 855780696961564720) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 3288457225) (lf 3375473) (lf 3288457225) (lf 3288457225)) (node (lf 1405158271937331224) (lf 900819992575541302) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 12618104419557378146326) (lf 14966980668) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 141303419314353) (lf 129749620326436) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 88520954912905) (lf 12885426211) (lf 88520954912905) (lf 88520954912905)) (node (lf 105565935583414) (lf 7527136375461634375738) (lf 105565935583414) (lf 105565935583414)) (node (lf 193520556802136) (lf 1153014972222357512) (lf 193520556802136) (lf 193520556802136)) (node (lf 13872496543862660726840) (lf 936856486444302384) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 15637733513) (lf 1135043456478969976) (lf 15637733513) (lf 15637733513)) (node (lf 1646665) (lf 122604942229516) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 114359947870222) (lf 16040911015) (lf 16040911015)) (node (lf 3162371) (lf 9003056050843736145988) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4899151881) (lf 3457353) (lf 4899151881) (lf 4899151881)) (node (lf 133603213631667) (lf 112162668904506) (lf 133603213631667) (lf 133603213631667)) (node (lf 8191291231262545068174) (lf 950360687853895722) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9298240007367613317292) (lf 1071957877122252856) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 12013723795) (lf 3449251) (lf 12013723795) (lf 12013723795)) (node (lf 2039993) (lf 1008906378532012078) (lf 2039993) (lf 2039993)) (node (lf 1777753) (lf 140752455188542) (lf 1777753) (lf 1777753)) (node (lf 16577880243) (lf 140753863868452) (lf 16577880243) (lf 16577880243))) (node (node (lf 3959644171) (lf 16643981379) (lf 3959644171) (lf 3959644171)) (node (lf 141300197744825) (lf 9298086860234290741312) (lf 141300197744825) (lf 141300197744825)) (node (lf 106994141370981130044981282) (lf 1071971069651173384) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1024123) (lf 140751448457266) (lf 1024123) (lf 1024123))) (node (node (lf 102815948431499) (lf 954857689203769368) (lf 102815948431499) (lf 102815948431499)) (node (lf 128107668906181) (lf 1004399483456716814) (lf 128107668906181) (lf 128107668906181)) (node (lf 132506789404873) (lf 1153019370671587342) (lf 132506789404873) (lf 132506789404873)) (node (lf 3375377) (lf 1153052362060709992) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1204359) (lf 3260709) (lf 1204359) (lf 1204359)) (node (lf 34637904994347) (lf 9150485864056349065240) (lf 34637904994347) (lf 34637904994347)) (node (lf 15772246155) (lf 1044957719029415956) (lf 15772246155) (lf 15772246155)) (node (lf 7315742763) (lf 114359947919380) (lf 7315742763) (lf 7315742763))) (node (node (lf 11476770955) (lf 3391835) (lf 11476770955) (lf 11476770955)) (node (lf 93696104730989123407855638) (lf 136352864600136) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728595) (lf 950360688256548912) (lf 1728595) (lf 1728595)) (node (lf 131407344877774) (lf 129756332032108) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1220741) (lf 10200834072) (lf 1220741) (lf 1220741)) (node (lf 138001528610995) (lf 954876376337989678) (lf 138001528610995) (lf 138001528610995)) (node (lf 16711884953) (lf 5239505895649074839560) (lf 16711884953) (lf 16711884953)) (node (lf 139104933028053) (lf 140748897353770) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 303139) (lf 1135009371618508858) (lf 303139) (lf 303139)) (node (lf 55531042086981) (lf 1004380791356112904) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047258149) (lf 936839991353720844) (lf 7047258149) (lf 7047258149)) (node (lf 141304224768237) (lf 140750642249788) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 4630683653) (lf 3195187) (lf 4630683653) (lf 4630683653)) (node (lf 61027123585063) (lf 14228488276) (lf 61027123585063) (lf 61027123585063)) (node (lf 114912724082829) (lf 17181597856) (lf 114912724082829) (lf 114912724082829)) (node (lf 68727060930661) (lf 1071947981517602854) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 13758734477) (lf 3342691) (lf 13758734477) (lf 13758734477)) (node (lf 105015642742935) (lf 138552693194836) (lf 105015642742935) (lf 105015642742935)) (node (lf 1098997070630109380) (lf 1071979318806954034) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 132507192074449) (lf 801734195516096548) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 31337759285257) (lf 376867) (lf 31337759285257) (lf 31337759285257)) (node (lf 35738356244535) (lf 7527136373262611120182) (lf 35738356244535) (lf 35738356244535)) (node (lf 1126021966727823514) (lf 855771899257929736) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 16712130803) (lf 936849889374437424) (lf 16712130803) (lf 16712130803))) (node (node (lf 10847144912192639614982) (lf 1080976073842098252) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5302198343) (lf 140746615840776) (lf 5302198343) (lf 5302198343)) (node (lf 7047274567) (lf 1071971069919608844) (lf 7047274567) (lf 7047274567)) (node (lf 141304224686273) (lf 140751448555582) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 10134560903) (lf 3473729) (lf 10134560903) (lf 10134560903)) (node (lf 131954281685164) (lf 102266795671606) (lf 131954281685164) (lf 131954281685164)) (node (lf 1504262753983479822) (lf 1004399485067329574) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 132507057823917) (lf 1062946279820984368) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1225005487863463944) (lf 3482023) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 12416639129) (lf 1116994973712973882) (lf 12416639129) (lf 12416639129)) (node (lf 2023641) (lf 130856849883196) (lf 2023641) (lf 2023641)) (node (lf 9445818464107210014896) (lf 1071961172301299748) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 119307280490633) (lf 13423370312) (lf 119307280490633) (lf 119307280490633)) (node (lf 12819316918) (lf 7600977394952135344186) (lf 12819316918) (lf 12819316918)) (node (lf 123709622460577) (lf 1153019370268934152) (lf 123709622460577) (lf 123709622460577)) (node (lf 141303956299961) (lf 1071971072335527984) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 15637880969) (lf 100065759117336) (lf 15637880969) (lf 15637880969)) (node (lf 57729259970569) (lf 116012436520972) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 1098966279539032078) (lf 1908841) (lf 1908841)) (node (lf 3260675) (lf 1153055658179723332) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13490004103) (lf 3457357) (lf 13490004103) (lf 13490004103)) (node (lf 16443187379) (lf 131953878499386) (lf 16443187379) (lf 16443187379)) (node (lf 114912858317001) (lf 1004407181917274154) (lf 114912858317001) (lf 114912858317001)) (node (lf 7584211047) (lf 127554087092284) (lf 7584211047) (lf 7584211047))) (node (node (lf 46730922074131) (lf 3187075) (lf 46730922074131) (lf 46730922074131)) (node (lf 136902151184537) (lf 918836583665713198) (lf 136902151184537) (lf 136902151184537)) (node (lf 5973385241) (lf 129756331606099) (lf 5973385241) (lf 5973385241)) (node (lf 68727597867123) (lf 114360349851686) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1532059) (lf 16912449603) (lf 1532059) (lf 1532059)) (node (lf 106115288670369) (lf 9150593972437638709312) (lf 106115288670369) (lf 106115288670369)) (node (lf 1876163) (lf 1153051256106614792) (lf 1876163) (lf 1876163)) (node (lf 1007723) (lf 1062950674377441336) (lf 1007723) (lf 1007723))) (node (node (lf 837764100167843978) (lf 1135001674298916888) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 119311039013001) (lf 1004407180038225934) (lf 119311039013001) (lf 119311039013001)) (node (lf 15638257865) (lf 1062927584633257998) (lf 15638257865) (lf 15638257865)) (node (lf 3490065) (lf 1153055660998295662) (lf 3490065) (lf 3490065)))))) (node (node (node (node (node (lf 90119) (lf 3408153) (lf 90119) (lf 90119)) (node (lf 97318390292621) (lf 1134990677302951960) (lf 97318390292621) (lf 97318390292621)) (node (lf 8560262138234951729288) (lf 1062972117136277518) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16712016101) (lf 8781532962685419290638) (lf 16712016101) (lf 16712016101))) (node (node (lf 900803497552822404) (lf 3457359) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 134152768077972) (lf 113262583201856) (lf 134152768077972) (lf 134152768077972)) (node (lf 132506252353743) (lf 1044951123436044330) (lf 132506252353743) (lf 132506252353743)) (node (lf 7449960495) (lf 114361961283646) (lf 7449960495) (lf 7449960495))) (node (node (lf 10268876947) (lf 3441021) (lf 10268876947) (lf 10268876947)) (node (lf 34638710399003) (lf 918839882200645678) (lf 34638710399003) (lf 34638710399003)) (node (lf 5973286937) (lf 1062977070374420584) (lf 5973286937) (lf 5973286937)) (node (lf 66528306045013) (lf 1062963872409681958) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10403094669) (lf 109962102112302) (lf 10403094669) (lf 10403094669)) (node (lf 1153027620231119024) (lf 9298276015816687157320) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1892515) (lf 1152999579327774732) (lf 1892515) (lf 1892515)) (node (lf 16846315707) (lf 1062963873617641528) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1597579) (lf 3227943) (lf 1597579) (lf 1597579)) (node (lf 61026184060967) (lf 9150539907251877609496) (lf 61026184060967) (lf 61026184060967)) (node (lf 59928551710733) (lf 122607895838776) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906726091) (lf 1062963871201722388) (lf 15906726091) (lf 15906726091))) (node (node (lf 11476885643) (lf 3408225) (lf 11476885643) (lf 11476885643)) (node (lf 101717107957911) (lf 131955086458956) (lf 101717107957911) (lf 101717107957911)) (node (lf 1728707) (lf 950367285326413872) (lf 1728707) (lf 1728707)) (node (lf 62129722695729) (lf 1071984265401319528) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3691192343) (lf 837753098071392280) (lf 3691192343) (lf 3691192343)) (node (lf 1126004372998078634) (lf 1117009263874179118) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1007691) (lf 639585916293333000) (lf 1007691) (lf 1007691)) (node (lf 139104664461525) (lf 1044949474168602666) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1400995) (lf 1080971125838446656) (lf 1400995) (lf 1400995)) (node (lf 117111747322053) (lf 1004396184519131144) (lf 117111747322053) (lf 117111747322053)) (node (lf 6778560549) (lf 1153019370537369612) (lf 6778560549) (lf 6778560549)) (node (lf 139105000128748) (lf 140753058463804) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 10000375941) (lf 3178809) (lf 10000375941) (lf 10000375941)) (node (lf 91277957943850287122137102) (lf 12214255662) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130306155323533) (lf 122607894986788) (lf 130306155323533) (lf 130306155323533)) (node (lf 13429734148749317144652) (lf 855777398426681386) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 113259295359110) (lf 3178861) (lf 113259295359110) (lf 113259295359110)) (node (lf 9076626847213796245654) (lf 138554572243056) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 974937) (lf 1071979319209607224) (lf 974937) (lf 974937)) (node (lf 141303419347177) (lf 140749299908644) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10330573028832560988168) (lf 12215148598) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4362592303) (lf 8265060179407863906358) (lf 4362592303) (lf 4362592303)) (node (lf 8389369941) (lf 1071944681372106760) (lf 8389369941) (lf 8389369941)) (node (lf 1117028513516142774) (lf 1062946276330930224) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 127005875298439) (lf 1117009268907638868) (lf 127005875298439) (lf 127005875298439)) (node (lf 98531217785703672605851654) (lf 122606285062156) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6912794663) (lf 1153055654421626892) (lf 6912794663) (lf 6912794663)) (node (lf 141303419248833) (lf 1153051259730493502) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 13355835527) (lf 3260741) (lf 13355835527) (lf 13355835527)) (node (lf 11289920815357025861650) (lf 116560447045686) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 114912858267791) (lf 122609506500646) (lf 114912858267791) (lf 114912858267791)) (node (lf 130307497500845) (lf 855781796473192498) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1543675923) (lf 3506547) (lf 1543675923) (lf 1543675923)) (node (lf 12416639129) (lf 1008922876307046484) (lf 12416639129) (lf 12416639129)) (node (lf 1827015) (lf 1044951124778221630) (lf 1827015) (lf 1827015)) (node (lf 1990771) (lf 129756331606052) (lf 1990771) (lf 1990771))) (node (node (lf 7969714099905612644488) (lf 14228676692) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 35738222010417) (lf 9298113878533520130106) (lf 35738222010417) (lf 35738222010417)) (node (lf 1153045214564909216) (lf 140746615652360) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 9445854497302812360920) (lf 1153052358302613552) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1044936280432230536) (lf 113259898847256) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 114912455614661) (lf 140751649472524) (lf 114912455614661) (lf 114912455614661)) (node (lf 66528037642313) (lf 1153012773601722382) (lf 66528037642313) (lf 66528037642313)) (node (lf 3547567) (lf 1099008065410072684) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522841) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 96768634470540) (lf 7822257240352062128152) (lf 96768634470540) (lf 96768634470540)) (node (lf 5302231115) (lf 140752454795278) (lf 5302231115) (lf 5302231115)) (node (lf 16175145161) (lf 1071971070053826574) (lf 16175145161) (lf 16175145161))) (node (node (lf 2885787659) (lf 3424597) (lf 2885787659) (lf 2885787659)) (node (lf 34638441930803) (lf 136352327729216) (lf 34638441930803) (lf 34638441930803)) (node (lf 132506252353737) (lf 1071972721200316458) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192090831) (lf 1098982773421408318) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 14295408787) (lf 3359103) (lf 14295408787) (lf 14295408787)) (node (lf 33539064422427) (lf 1116998268757737518) (lf 33539064422427) (lf 33539064422427)) (node (lf 16711885013) (lf 1071986468652433516) (lf 16711885013) (lf 16711885013)) (node (lf 13724936103172250566740) (lf 1153051258119880742) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10335977612) (lf 837769590141796387) (lf 10335977612) (lf 10335977612)) (node (lf 1614019) (lf 8855392031758801862734) (lf 1614019) (lf 1614019)) (node (lf 1990851) (lf 87970325954572) (lf 1990851) (lf 1990851)) (node (lf 68727732084845) (lf 1153052358839484472) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 1089541) (lf 3244331) (lf 1089541) (lf 1089541)) (node (lf 34637770743847) (lf 1409070) (lf 34637770743847) (lf 34637770743847)) (node (lf 12249124504285601153092) (lf 116011228725310) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16040943787) (lf 104464342564900) (lf 16040943787) (lf 16040943787))) (node (node (lf 5167489035) (lf 3514795) (lf 5167489035) (lf 5167489035)) (node (lf 135802505339063) (lf 123159127523406) (lf 135802505339063) (lf 135802505339063)) (node (lf 64327135043605) (lf 1062972119417978928) (lf 64327135043605) (lf 64327135043605)) (node (lf 1657386792662138928) (lf 1099008062188847212) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 12282159251) (lf 1008913529116033048) (lf 12282159251) (lf 12282159251)) (node (lf 9224227823600260169882) (lf 1135039055815114798) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1826971) (lf 8559928836122088685576) (lf 1826971) (lf 1826971)) (node (lf 9298276040563618513108) (lf 140751448391722) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1315106069256880132) (lf 954873085252239432) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 117111478853765) (lf 1004407179635572744) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443613413) (lf 140746884087820) (lf 16443613413) (lf 16443613413)) (node (lf 210014909087806) (lf 140753461166140) (lf 210014909087806) (lf 210014909087806)))) (node (node (node (lf 1105927) (lf 3195197) (lf 1105927) (lf 1105927)) (node (lf 7583703087) (lf 13690830894) (lf 7583703087) (lf 7583703087)) (node (lf 1062963875027697804) (lf 127558314950692) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 132507057873101) (lf 801737501433020464) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 113259295359110) (lf 3162479) (lf 113259295359110) (lf 113259295359110)) (node (lf 66524816023607) (lf 112161729380398) (lf 66524816023607) (lf 66524816023607)) (node (lf 974919) (lf 122608297689148) (lf 974919) (lf 974919)) (node (lf 141303419347121) (lf 140749836845092) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 88520954929289) (lf 12483584058) (lf 88520954929289) (lf 88520954929289)) (node (lf 4228309039) (lf 9150539923744552026166) (lf 4228309039) (lf 4228309039)) (node (lf 1843297) (lf 140746615455752) (lf 1843297) (lf 1843297)) (node (lf 13872496543863466164312) (lf 8707718983484380266544) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 15637815463) (lf 1135030264486920288) (lf 15637815463) (lf 15637815463)) (node (lf 15503843527) (lf 1004396184787566604) (lf 15503843527) (lf 15503843527)) (node (lf 15638257831) (lf 828750301896310798) (lf 15638257831) (lf 15638257831)) (node (lf 1157563658807279808) (lf 1062963874422947908) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 1122313) (lf 3375433) (lf 1122313) (lf 1122313)) (node (lf 12550824083) (lf 138550679928886) (lf 12550824083) (lf 12550824083)) (node (lf 131405532717199) (lf 950356289807319082) (lf 131405532717199) (lf 131405532717199)) (node (lf 8855504637150434525356) (lf 855785095008075832) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 82814444134824463330082835) (lf 3375481) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12953526425) (lf 864791188308672558) (lf 12953526425) (lf 12953526425)) (node (lf 1630359) (lf 1071979319612260414) (lf 1630359) (lf 1630359)) (node (lf 16846332147) (lf 140753058463780) (lf 16846332147) (lf 16846332147))) (node (node (lf 7969822190145161560200) (lf 16107724912) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1441187618913452080) (lf 8855355995265201438784) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 942181) (lf 1153029265873731592) (lf 942181) (lf 942181)) (node (lf 9445854497302006923448) (lf 936853188043587634) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10994736881380318601250) (lf 136349643374616) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 119311039013061) (lf 1004393985898496014) (lf 119311039013061) (lf 119311039013061)) (node (lf 13282196226605860044872) (lf 8781442890692871716878) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3244301) (lf 8781713156148537688168) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335429) (lf 3178789) (lf 1335429) (lf 1335429)) (node (lf 129753983303820) (lf 9298023787849274884120) (lf 129753983303820) (lf 129753983303820)) (node (lf 13758980235) (lf 1004407180440879124) (lf 13758980235) (lf 13758980235)) (node (lf 7449976939) (lf 1153052356020912142) (lf 7449976939) (lf 7449976939))) (node (node (lf 5033517067) (lf 3424599) (lf 5033517067) (lf 5033517067)) (node (lf 65424767508519) (lf 116561655005256) (lf 65424767508519) (lf 65424767508519)) (node (lf 1080987069898670284) (lf 140751649718314) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1080995317913796814) (lf 1062957274937262148) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10268876933) (lf 3473791) (lf 10268876933) (lf 10268876933)) (node (lf 67624193450027) (lf 1117002666804314158) (lf 67624193450027) (lf 67624193450027)) (node (lf 15101272217) (lf 140753327874156) (lf 15101272217) (lf 15101272217)) (node (lf 16980549875) (lf 1153019372550635562) (lf 16980549875) (lf 16980549875))) (node (node (lf 15101075617) (lf 918836589504331834) (lf 15101075617) (lf 15101075617)) (node (lf 46734412161093) (lf 9298167936022699835476) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315726437) (lf 140748226920460) (lf 7315726437) (lf 7315726437)) (node (lf 14020088513050675216444) (lf 140750239547452) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 2483134469) (lf 3211569) (lf 2483134469) (lf 2483134469)) (node (lf 61027123585067) (lf 13423181896) (lf 61027123585067) (lf 61027123585067)) (node (lf 12249124504285601103884) (lf 127558315409512) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1941613) (lf 17181179940) (lf 1941613) (lf 1941613))) (node (node (lf 13758472331) (lf 3228003) (lf 13758472331) (lf 13758472331)) (node (lf 135802505322675) (lf 123159530176596) (lf 135802505322675) (lf 135802505322675)) (node (lf 102762974708232082422267924) (lf 140752455073840) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 132507192107217) (lf 140753864228980) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 13745439023113) (lf 1409187) (lf 13745439023113) (lf 13745439023113)) (node (lf 173731159187514) (lf 7600896327959819272246) (lf 173731159187514) (lf 173731159187514)) (node (lf 2056395) (lf 747685508200841224) (lf 2056395) (lf 2056395)) (node (lf 974963) (lf 1153055656434892842) (lf 974963) (lf 974963))) (node (node (lf 10846928735012479320070) (lf 1117002671837872200) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8412670170696942895236) (lf 1062972116733624328) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892455) (lf 1153029266142167052) (lf 1892455) (lf 1892455)) (node (lf 141304224751841) (lf 1044949475510779966) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 4764852231) (lf 3375425) (lf 4764852231) (lf 4764852231)) (node (lf 16174686381) (lf 16107044910) (lf 16174686381) (lf 16174686381)) (node (lf 61028197556239) (lf 17181696036) (lf 61028197556239) (lf 61028197556239)) (node (lf 130307900154029) (lf 882802294725836848) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 3288440841) (lf 3408241) (lf 3288440841) (lf 3288440841)) (node (lf 1405189058732695606) (lf 927841590339813430) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1777875) (lf 127558314950716) (lf 1777875) (lf 1777875)) (node (lf 132506789224625) (lf 17180360740) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 101715631349909) (lf 12886237248) (lf 101715631349909) (lf 101715631349909)) (node (lf 105565935583414) (lf 7822320309438543102010) (lf 105565935583414) (lf 105565935583414)) (node (lf 23623114844) (lf 936845488643506184) (lf 23623114844) (lf 23623114844)) (node (lf 13872496542763149099064) (lf 1153029268558086192) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 12416589961) (lf 1135043458626453624) (lf 12416589961) (lf 12416589961)) (node (lf 57729259987013) (lf 950363984375562252) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781927) (lf 1044923084010487822) (lf 16577781927) (lf 16577781927)) (node (lf 3187075) (lf 1153049061109858372) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9740205143286557491204) (lf 3490121) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 133603213598867) (lf 113262180548666) (lf 133603213598867) (lf 133603213598867)) (node (lf 8781650092566125297806) (lf 1004403883382341674) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1957999) (lf 140749837697080) (lf 1957999) (lf 1957999))) (node (node (lf 12013756563) (lf 3473785) (lf 12013756563) (lf 12013756563)) (node (lf 16711622809) (lf 1116992771199516718) (lf 16711622809) (lf 16711622809)) (node (lf 6510288981) (lf 116012436979780) (lf 6510288981) (lf 6510288981)) (node (lf 16846315699) (lf 936842192121839654) (lf 16846315699) (lf 16846315699))) (node (node (lf 1270046982567772170) (lf 16644595832) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 106115691323553) (lf 8855392024062220468288) (lf 106115691323553) (lf 106115691323553)) (node (lf 1892581) (lf 1098992667415445512) (lf 1892581) (lf 1892581)) (node (lf 8389615731) (lf 1153055656971763762) (lf 8389615731) (lf 8389615731))) (node (node (lf 129205167038635) (lf 1008900884732313624) (lf 129205167038635) (lf 129205167038635)) (node (lf 119310502109321) (lf 1004400582968360974) (lf 119310502109321) (lf 119310502109321)) (node (lf 16175145191) (lf 936849887092736014) (lf 16175145191) (lf 16175145191)) (node (lf 3408145) (lf 1153055660595642472) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1335431) (lf 3309861) (lf 1335431) (lf 1335431)) (node (lf 26941189349391) (lf 8265060162915189489688) (lf 26941189349391) (lf 26941189349391)) (node (lf 8634004080183119200394) (lf 1062972117538930708) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449960491) (lf 936845489448812564) (lf 7449960491) (lf 7449960491))) (node (node (lf 13624254603) (lf 3440987) (lf 13624254603) (lf 13624254603)) (node (lf 93696104703966975552176150) (lf 138551887888456) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 696403) (lf 1004403883784994864) (lf 696403) (lf 696403)) (node (lf 1974385) (lf 130855843659886) (lf 1974385) (lf 1974385))) (node (node (lf 14295408773) (lf 10939990040) (lf 14295408773) (lf 14295408773)) (node (lf 105015911211163) (lf 1008919572671741998) (lf 105015911211163) (lf 105015911211163)) (node (lf 9150593986187708924056) (lf 720652915320127496) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 16980582645) (lf 936853187506716714) (lf 16980582645) (lf 16980582645))) (node (node (lf 319523) (lf 900827140743299136) (lf 319523) (lf 319523)) (node (lf 46734412128261) (lf 1004384089891045384) (lf 46734412128261) (lf 46734412128261)) (node (lf 7315693637) (lf 1153012773467504652) (lf 7315693637) (lf 7315693637)) (node (lf 139105067245805) (lf 127557308317756) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 4630814725) (lf 3227955) (lf 4630814725) (lf 4630814725)) (node (lf 61026049777679) (lf 15033794656) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886871749) (lf 17181696160) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129722662989) (lf 1098969579281874982) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 918828891447050372) (lf 3178857) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 135802505322663) (lf 131956428636256) (lf 135802505322663) (lf 135802505322663)) (node (lf 972894631594852500) (lf 122607895019576) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 132507192074417) (lf 855777391849848868) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10330428896601853558792) (lf 1335342) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35738356244527) (lf 7822284278442500816950) (lf 35738356244527) (lf 35738356244527)) (node (lf 6510321749) (lf 882793497022201864) (lf 6510321749) (lf 6510321749)) (node (lf 16712130791) (lf 8781478938181588418608) (lf 16712130791) (lf 16712130791))) (node (node (lf 88859811120685952352403462) (lf 1117004870861127756) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6912811079) (lf 140751649439752) (lf 6912811079) (lf 6912811079)) (node (lf 7047274535) (lf 140751448145932) (lf 7047274535) (lf 7047274535)) (node (lf 141304224555201) (lf 8707908142365311565886) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 11208302727) (lf 3506497) (lf 11208302727) (lf 11208302727)) (node (lf 1466419) (lf 105565330604086) (lf 1466419) (lf 1466419)) (node (lf 1504262753983447054) (lf 1004403883113906214) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 139104396091597) (lf 1071953479075741744) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 149536802717708) (lf 3506545) (lf 149536802717708) (lf 149536802717708)) (node (lf 16711622839) (lf 1008918478260535372) (lf 16711622839) (lf 16711622839)) (node (lf 1777815) (lf 17180549180) (lf 1777815) (lf 1777815)) (node (lf 8892402629997261095088) (lf 140750239547428) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 101715631349897) (lf 13691543628) (lf 101715631349897) (lf 101715631349897)) (node (lf 1581121) (lf 8855355991966666555450) (lf 1581121) (lf 1581121)) (node (lf 141302345441441) (lf 936849886690082824) (lf 141302345441441) (lf 141302345441441)) (node (lf 141303956283625) (lf 1098992670099800112) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 101166882275464) (lf 102264782405656) (lf 101166882275464) (lf 101166882275464)) (node (lf 12101532535098123534404) (lf 122609506287628) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 66528037642343) (lf 140748226936846) (lf 66528037642343) (lf 66528037642343)) (node (lf 3293443) (lf 1062977069367787624) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10268778629) (lf 3490125) (lf 10268778629) (lf 10268778629)) (node (lf 16443138197) (lf 136351925076026) (lf 16443138197) (lf 16443138197)) (node (lf 123709085573325) (lf 950367284923760682) (lf 123709085573325) (lf 123709085573325)) (node (lf 7584211023) (lf 129753110380604) (lf 7584211023) (lf 7584211023))) (node (node (lf 46730922074117) (lf 3219847) (lf 46730922074117) (lf 46730922074117)) (node (lf 16711622809) (lf 927843783054671918) (lf 16711622809) (lf 16711622809)) (node (lf 6510288969) (lf 129756533751916) (lf 6510288969) (lf 6510288969)) (node (lf 66528306159701) (lf 1062940778772791334) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 12550627475) (lf 16913031292) (lf 12550627475) (lf 12550627475)) (node (lf 141300197695665) (lf 9298167925027583557696) (lf 141300197695665) (lf 141300197695665)) (node (lf 1876131) (lf 1153052355618258952) (lf 1876131) (lf 1876131)) (node (lf 1007675) (lf 140749836877880) (lf 1007675) (lf 1007675))) (node (node (lf 1053944578930204834) (lf 864774695634190360) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 128107132035209) (lf 1004410478573158414) (lf 128107132035209) (lf 128107132035209)) (node (lf 136905372803301) (lf 140747018305550) (lf 136905372803301) (lf 136905372803301)) (lf 3522833))))))
set_option maxRecDepth 524288 in
private def p40319 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c348878d21066e440405984210cde082488b8d52a20302240479100a21f12bc887511d9a9a06742d2803b0362206c47688cb22221e4488c511b840e080a88ccd4d033a00ec0d8881b11da232c88686951ae94436350910ca22335342d2869f0d861b3c88850c38d42430a88acd2120ea354a888cd751ae61e44886510b871a12bc1d15107905e43f6476881b03610d566ab835522160c0415281a91a9a43f40e481d30baa35c46ba859d0d4a441c6a983191ac635a41159110a20f35340ce82210c3e07bc41788ed103606b287ec3011a9a01946968d6321fa205c40d88fd11da20ac42891071aa6440e10f80932205442e1aa82a51aae06a46a6819d2102442c88982051aa644542c186f1039235dc03285a51a5a0bb404981ad1ac6205c47e882b2206445e18290bea22b06a4152908104f200746b181c903a60bb42ea8d711aea1a9488890bea22706a42c085890392007413c50018c3e4002888d0fd06c642ce40c90b304a5442e152910983524422840c1a92102442600d80230392160c13c5081835242040e4801d00ca09e46968589043e4402840c5810baa08146ba82211aa50d566ab81a91aa20d541129049044e088c6968d751ad2028c840435586aa23f440b90fd9a9a438413e8d76a19716bc6a6802f007e00ec01b8d6d1a6634841c784bb219543860ce85a503590d566a88d57035235340ce90fd04f609f46998d631aee442c8708d5322120c146b483551af1443e6b68049219d43866a6819d1ac600ec0d5881b11da232c2d291110c5e18a4870910ea223355c8888d2101a634b40518204a2230274102510f9ae635d4803910d8c2e1912885cd4d033a355c699803b0356206c47688511aa20c0488491071aa543f641588231a9a067414690fd054606dc2db856b0ae2170c6b48001000e35d40d781f11032354c47f862f106e358c1b190a504a54426415882303de07b42b880070375441e18083191ad20d8c1995105903623b44288332a20706740f65101840a354a87fc69f0cd543f66a6819d051a0a940dc8d50a1f7143427950f9a1e6353287bc8171a9a43d601b90f3833a06aa81ec03711d706742ce81b08fc3012c81e47718fc223aa3b4c76909ba1dc2461c8ed118543c60c0817f005943be69685d521db01940e450eb8b92188c3598694a1d30684411882b0376001c0f850e786ce094a3f6c8ff0fd9439641787db0199438e2c48694a1c31e446b947d58faa003a86fc0d31a4143760bf8328a1b735e486cc5c90d761a5286bc8ed10a143563c88336a1a716e435285e8a1a318c429e50cf895a12bc6b690cd871e432e22483b8a19310fc29e483b91fa20ea407c1470fcf1f9c407435586ea0d52863c537089d431641f88ed105d42f621090bca187185c2dc8645218315d446388fd116542fe1aa8d68a17b12b425790bb877235b285cc06709e542de1c783b8a16b234447450b391fe20da858cd751a5a028c34d50af86ce0cca466c7e1119942b647e8822a15741fc0f950a9884202ca413c6b51af11f6e3ed8826917b15d43f088bca14f18740f750a58d3e1a52851c66b2143189484fc6270a7942763e58d78a137188c34a50999aa6355c824821d056635a284bc253212b208c47e8834a127164c01681c70b2600b43a2909182620b22847c825211b23fc41647d790761f5c4268332a11718a4100508981d60982843c17d0651421683f884ca10741fc3f5508186321a6a83fc8fd105541f6412883d91fe20f283dd035031d1fce45187f2a0f3143426050778fde21964768864a0eb023c059507384ba41c61bb8d40a0df232c836c8ed103541ae03280c4a0d3168401d81b0a0cf18cc0548202916f1f6c45b8574a0cb18bc10046758a161592338c6710af219d2066c1a100aa08c40dd40cb8196006c0664ffd9ffa3fda831c0530b7e06ea830c38d007e0e946bb84af1a653ff67fd86a11ff9417e30985a9042d417608e828aa0b705ec82cc0a90a79415e37885ab0e5d4156176838aa0a7136426b80a1014a14f2828c0a30c520812827c5d50c461a7243ac7330eaa1f961b687e391e623d442d414591ee23e43f187e510ea20341f184d10289413647b904b91ba21d2824cd511aae086c6a950478a96129428584f2a047152c28a87c10acd32a62a5847f082611d21fac54d20450fa61fa83e909e5329e317869697b332a465384f297af2f5c5ec84f2a08b0c6413c85890409410e1ad8c4aa0830cb481fc7890f0e164a205c3cb079a0722202c40b09b6101281ec38f097616cc1dc503b8c5a18ac29e5039883214f4315847aa06f276c06189e6a06b05e40bd802ca067146c0b65031914e17c6482888c8bdf17c42b585eea05f2414453502d881e10c2815c41b08f540a60d281e491131f94444411b85e6046c0b5502789a61eb2812c54b0906408e1e48478a0430f242a5848308e9407e2a584890ac540763c287a6a037104c225469b8c5e081234cc69b0b021a62193c2eb0a3a05b20b7c1fd040205f431886330a7905960b784df02c90c96193853b0649406630e8644a02f16e430f868ca02b19543328592a027021420350118a120b443a9500f85e605aa806c4f70a7e1552805c5410aad40262a08430a00f35d46b986a31aad40162818558a00715042a8c5030aa1026e04d809f0a7940060d08237060a07ba7ffc19d035d) (q (ReplayFast.packedGroup 6 0x95c14682b31ad20d84182833505ae1e343a4909ca17718546a6819d03e60c1485d8d6891d318540d88d531a9a067401b808f11d235cc3118d631aea43e440b88fd105607cc0f89001060208cc6b48d5121770acc8894d339006234440e48e9815a06c431b821689731d041dcc5190c221db20d8c0f7035235340ce8209040e358c6b98d210b4200dc0d8881b103a23b446888cb1006433c86a8d3309720ee413c8023002a00ac072828b040a1a6c08185790c2a35d425688e90c92191c3c686a10e5e35e43af8d7091d3108421690ba897335340ce85a1006e06c440e88d111d2206c47687ef035215ec2c4858f0dce1bc41028d77002602243c8870d217a02ca1dcc28d040e34846a6819d041235cc2d0803701ee06c440d88ed0fde205c47e882303522ecc5da91070026009c04481f901660a2c210842d1ada16cc1dc83b50b2612e42db87450796102427985cf0b920ad46a88d75220235a2883c28d040e34846b180f71abe35340ce82091ae6168401b81b1102e23f4411881911fe21240d482050d3615e42c0858b0c2a35d4883878d1af244446b4836101ee357c16b87491a820e0c12b87caa2230a346a6819d056635442e181b9037a08fc02780c51a59441e6a6819d0b4200dc07b8d5f1ac606c440e88d111d2206c476885111962ecc5da83390c92191488683611af21084216869f1ae235a46b682b5056e0fa41d88613095a1d243af870f1aed43566a6819d041235cc2d082071a4200dc6b181b1102e23f441190cf103623b446581a901e609fc6bb879121aa441c6b491191aa2447c146826d2222081434d858b1aea00b42e1804f037944466a6819d041235cc2d082071a4200dc0d8881b11da232c40b88fd104606a401381f9222216dc2b885bf0b2619246b8842d0b5a35b288fc0f303522ecc5da8279208a1bdc82d511d814e14f288cc1a9056609e4822858300360722883c7911a9a06742d0803701ee357c0d8881b11da21441b08338a203067411e81b8a1ab35342d08013009635b421686490c2a0812867cd4d033a168401b80f71abe06c440d88ed10a20c0418c8d69217f0d8419950ab814608021aac823105606fa07bcd4d22320d546b98d4d04fa35dc2d280f7060206740d8881b11da214486a8d6286e341fc40b435581ee0d540be8370a0c30044062435581ee0c041aa81a91a9a067431283230f0a0c746b18d531ad209ec13e8d331aee00ec2d281b1102e207c47e88a3105621a48008d750d7241841068d212156433c0f650619a9a35dc2d2866d0ce216c421090611ad90dc61aa81a91a9a2ecc5da8371084243248878d6d1a42169c01f90ab217d43f64518868a17f35340ce80b321fa1fba855c089011e354c104908a86e303dc18083551a9a06741b88209041a358c6a98d21006e023c85590bf03e6185430f8d75220235c4883881b11da214419b911b8f1a19ac2bb8694a20307641aa50bf9a9a00dc0ce882f11da206c13e9100a15708246a9820d1a42023c6a68037033a1b2c35c8d711aea441c30f90ab102d0dc60d48bb3176a0dc431490590401427e856881686e3427c0178d5301ee0c041aa832b06e242fc12e51019aee16940d850bf9a9a067436586b91ae235d4883861f102e23f441581ef046642fa84fd09f0112354c07b830106aa35340ce91010ce21b2c35c8d711aea187c0f9882f11da206c8839119807609ec699510791d63532880c35501ee354c84f8301220e3484880835501ee0cac1b8825ca20f2ecc5da809aa13f354c84f80bf1a41427e6a680f706020d540ce8037011e427c33886cb0d7235c46ba859d220d427e6a680371ac603dc180835517662ed43c691012232427c337511981ee0c046a6819d0b2a06c488bc81b11da214419b5101811e353401b819d0d7219643268d752202441e30f910703e5443e220853ca20335345d98bb50b4e16746b68d7121921b2c33750cf845e42fe0e58d50854b16fc2f640f79a9a09f46bb85a504f634cc01d8d6306aa06a40ce81b1102e23f4411882b221e440407b8279051a0a8c1528d691aa206fc6a9820720cf02740fe41bf845e0c140f781ed0ae2001c0df40f79a9a06742d2803b0362207446888030352039407b826b0206008c5d98bb520ce42fc6a95067840e446c83390d0a17f12bc6b68d4d033a169401d81b1103623b442888cb219e16c46b98791066e0ce4182835f217d433e2578d6d095a00ac00a8d4d0b4a0ee486784211ae61e4430e8648a203440469051158b96164a888c1a91a9a06741028023014609e4696828d00aa06f2880c27b1a66358c8878d4d033a09f46bb85a5007606c440e88d11006206c47687ef103223fc460881711fa22cc1aa81a903b2072c16d8d711aa209e42df80150056039408184ad095e35b488085790c2a0ee41db842107aa02cc2f6800d0dfe15d2880c4af1ada12b42df8d4d033a169401d81b1103623b43f7881911fe230488080b308420ee41d985770b620f546b985eb0f221a7c88c510f9a9a067413e8d770b4a09ec699803b0362206c47687ef1196358c1aa857b0b0616240ec8d711af2444488e8d73221e1e34335866d084208241069114a21f06a41aa827b1a66358c13e8d770af6160c2c486e703b235c46bc911d1ae635340ce85a5007606c440d88ed11964444176826d103a234447488510fde) (ReplayFast.packedGroup 6 0x223e47a888ea0e7127c27b84b520cf40c480650498eea2034817c7ad120640864828912a00f12d40a18807911a241440348278a2a209a6bbc7970aaa2ec6817890295f304b40b4486984d20b12415c7110e36164a413c7b70acd208e45688af11f1206e4888856901b1dd43cb441d8302107429e46758a9619d20d7c03f035d176628684be88830e9c25f433585a614240a3431b8eea1eba18bc41b20410c5604e9064857717642eb84f2843b18bc34a41b191f203de457880c80d716a4337400d80d603dc00681de8357011c016400d8356432c40b88fd105601ac07b81a91a9a06740068d690566444c88481b1040a34b46a981bf1aea436c0f441b1836207a2006cd630636354c0358d570356003414690812196205c47e882b01ee06a46a6819d060a07b40f48093036234b2006c31b1aa6432c40b88fd105600346ba90011ac5003607b8d5f1a9a01ac6ab831b1aa608741b290cb103223fc41b82530d3e212416b8749103e228c434881711fa20ac0d4819d17662ec45da86770baa0cd46b985a10d4e18748538d7103e20c5418b8003001a025c0498d2d03620ae415d87330d2a1eac2bc89130c2624141ea83e9113a35b4294842907410cd62ea806b1aae0c6c6a9821d01ee357c1b290cb103223fc41b82530d3e426a18dc0f71abe01ac6ab8365063611046968335013a437a19ac1ab00d6355c0d4869b040a18a419a4441835601ac6ab81a90146414434d8335a00e42cc865431b835601ac6ab81a9045608a485841ab81ee357c0358d57060206ac6b483651ac6441486541fd8526170c88041b18b9e43b20d5c3011a9a01ac6ab819d06320c7418d8d532196205c47e882b035635d4110861f03dd06ae07b8d5f1ac601ac6ab8d5306ce432c40d88ed10a20cd43c6881911fe230440b88fd10562ecc5da81b10c2a18746b98827223606ac887820e836301ac6a68d53035206740f981ef0126412484c90ee835703dc6af86150ada15c430e8d730cda15dc2d785a91aee35c43a690a50bd101ae6a6806b1a4200dc86a81b1033a07f418083191aa606ac047881711fa20ac0f9861d0c3e35cc2208d7483fb432c40b88fd104607f46a98af91af107f686a81b1035235340ce81fd03fe008c05185890c5e09e488c8d2d1aea0a346a8823f00aa06da57cd0d506f2432c40b88fd15f21b0c6ba861f217a3544159835295f343541bc90f880d706a40d8910720ce354c6b191111ae6432c40b88fd21aa06a403590731aea187c85e8d510566019457c5073a1aa06c4220c6b920e501ae8888d73220e432c40b88fd105643540d881a91a9a06745da8d2d012620b46a882b3217606fc6ba85d50d72072434b801d00d609e423a857b088219ba888d0cb102e23f441590d5035235340ce861d2222006c0448099223e07c2888c1b122224484888861d2196205c47e882b21aa06c40d48d4d033a024c41681f11aa208e41598d750baa072400880bea22318746a685a12196206c47688cb21aa06c48915107a1aa06c46a6819d06020c646a990cb102e206c47e88ed1056232c8838d730b4218740f98089012634b488891238842191c34f9072a20f435418c8d531a9a0c04865881711fa20ac18d831d036206745d98bb5221e441c0f68089012644868888d2ca20f2ed45d990d5063a0c6c88783191aa606c40d491070036026488fcd2d047208c46ba8d510baa0acc0e45107a22234b411c91070c4635d2888d061017d441e11c82311aea35442ea86b90d29435e86b881aa1ab35a40d880f71abe358c1b090d5146943e60d8825ca1ef18a40ff50d59a820e0c6bc507186020cca1aac623042d06fe30f8239012607c20d8c1a90362354c1aa8d5120e2019412a81bf15f343540e441bf837e0d546a881b11aa603dc6af82b31ad2358c1b0830504d22be20dfc1a906aa35448388065037e06c46a980f71abe2ecc5da8d632196206440d88ff11da2124428825504ae43540e4828d05660ae415d8d6906c20c1411b82d7066a35d43a48d790f1a1a5c3e9847109e6157c6a050d580ca432c40b88fd1056160c0e185d51aea187c86a8023018943560d48d4d033a09e418081f301120312838c3551aa206fc0d88d531a5a41c411c8d750baa095c34a50718362354c04983551aa235340ce8d6320e20acc865881711fa20ac0f6830104aa0d4a865cd4d033a432a838cd4d033a35a418281ed105e20ac47688fd103643dc0d68d210b4208346b943558362354c07b8d5f20e20d52416c0550462067441681bb0ad615c40d68371219d20b60ce8823104a23f447f8817105a06b42b690ce86ab35340ce8d690526358c1aa88fd102e432e0d690e1035616846bb90cb1ae541c607b90710362354c87c8d75037e06cc86a8d78a1f335340ce861f0466170c85e81b911fa209440b88ff105a07c400190f8a0e341c4874c28d06b5435686c81e4a13b0314474c06309e5214e4688852837f06c46a980f71abe35340ce861511d234841068d731ac6168484e8d51035a205c47e8823105606fc6b490bd1aea41c45d98bb506b20c6c81d50cf812608c40f850bd8466170c87441bf852606fa84ecd4d11d234841068d730b4206c46a9819d035a358c30a8d4d033a205c47e882b213a07cc18090baa13b206c4768851103223fc42480f71abe358c2c081a9012634b403281c904aa))) (q (ReplayFast.packedGroup 6 0x7ce0d081f283df06840f743a1871a0e821d1c38d07450e961c683a4896f127c25b41ad833a06b225ac49f096912c624f84b081df218c07747fd915e1ff243bc8af10ed1f6647687d8912f23fc44b484f91fe213a40cc8ff103122d647f88c890fb237443e47fb91ba1fea408c8f5102122ce47a88f2913b241444e4813920a204a43dc90510f5227e488889e902b244440a485590aa234a451c855118921ae42a886a9003228c40047e991461fa23eec8d10fb9212e468884a90072344401489b91fa226a3eac8fd0fa9228647e88ce8dd7239c375489f91c61baa44ec8e50dd515d645c8574913722cc2ba4899917615d244bc8b50ae914a6450852890db227c2944815913614a2409c89d0a51135644c84d49023225c26a43c790da0f1a0bbc81502ed200640981768fbb20440bb40ef900203ba007c7dd001d1f663ec800ea45316fc0dec19f037944fe286913ea0231cd480851f18a3a47c28d7c195235d446617591188bb312942ec516d8a9645b20dfc1a1037d42ae0d390aaa44f0ba425c4315834e0c52828c1a720a1102e0d2840aa0571534815469b834e1a6a1d8c38f07610ede1c783b68df312a437c40f9895603e20e4c1a5039115a62a585688acf152c2b345658a9615922b1c54b0ac5130e25284c2897f129425f441f8726107a1d9c38f07650ed61c783b488eb153423a4205834e08120ffc1a703fd080e0d382028403069c10044778a9a11da239c54d08e511e62a6847888f7153423d4d5b801a356a13cc1a904f10c9e0968326a3cb144c8f2501f8a26407a912c02d020e04a40b35223808a1132910c013018d487e2a185548983143c2528121098148761cb83e0a43719047f45219881e10ba260c7250981485e09388098a0620240a352158a06203c80652138826113a908c13f1013202447a88a90aa1203e40788b0a41f1ed438f91cd0f4619648fd520da3161d4a905c127054146ce25281212365196632c87290f5148262a683c909e547962a584890ac921ce8f2887290ff22bc43f52079126242a8acc54b22b14816096816aa40723c43a752018e3e1daa8ffc81b06d947f607d9140a3f71e0c3c08592a3f314ec3d351f791ea21ca326c6590c9a164a8d6c77f235947d62a587bb0acd243e488890f0f5920fe476883ea2671d0438f9132a3e71dfc1a5873b0f5947c63a082eb0edd47be39a8754a3db18dc3d251e38a22478a8f5c88110dd12ce24f84b2897b12f489f83ad0cdd47a61de83e2a3cf22043fa51e591ea23628e4c50f23911f7e00788a30fbd478e3959134a0cb069c8325183894a460a8f0c49f01f612d28efd04b1015224e45788928fff218c3ff4881922222028eec7850e3e1e8a8ecc5c90d25422e39991d88293069c845413f8292132409f51db8f7646028ecc6810d5e1ec48ebd0ef11a947564218856a3a7452c42d51c9894a472289fc4a5227d11062528440a3a321841b748db91ba236a8e7c4df09e21daa8e6c73f0be61d9a8e5ce9106c63a0a8e4c71d0981471e42b836ca26b129489a51c5868e28ba1fac48507e9240e48b883391ba20ca161c7530586240a8e1d0b110b146e628491b8a33b46743a95145824645128e0c5e707c546fe29c8450a2431e1489051bd8a861dd48b851bb81962fd2446c547111946e60a181b10ea50b0e48288f085830b0427882c2911b1dd4399849f09f61c14446515fa2be1d3a8dbc115025a14440b451b5893e1c1425a51b38e5613028d8c33106d146be28b915d825a0b748ae51ad8e660d0486551ab88d2032a8d4c81b06d5469e399877f0f59469616991a38e661d4a8d0c26905ba0a1a446c4b5111a224c48288af11e2244c485919f8e9e1eac3508794a33b17c4478519b8e6641228ccc5011aef150c6bb5079894a41e28cbc49f072e12c28cac041017d210e4888842a32723c43a95191915215628c7c113231b05f40c5518ba1de23ba8c4c3bd112b244444a84d4a30f441c1b65185894a04548c1c511098146062a5848f0a26158a430c86310c145fe125836ca2fb245c443c8dd110d45ee03a8146a2f31cac3d1517785de05928bac73522e71dfc1a591718f5a45be87c8554a2db1efc2b3516b8a0a179c3aa516986a20e128b3c4a90a79459604d802ca2c71a6461c51618f021e8a8afc4cf07c545760898168a2b71d043b55159891a158a8abc4d10281455603a8140a2a713fc2a951519222243c86f484591ea21128a7c143229b22a48a5c8f5101145263208ffaa28f1cfc39e8592a28b043c01651438f0a1e8a85ec345217a437a40dc81b121d450625284c0a27f0e9c25e513d8a8644ee4528556a27339bc1b38e54a26f129425e48ad915e22b289ac115098144ce16f876aa2630b341b6512f81820382896c8c10bd944ae03a83e0a2531c4c3918592a24f09341b6512584d20c92891c77906621e5a890c2690651447e28e8168a2371a043d751198a3a2be2888c1950315401e27e849f200d44268068369220f22b4457885ea20b1464305876ea04340844465101825204ac01647c58a9614543e250f9914a43be488890ea1db09a416f82c4a1bf1cec1a287aca1b7044c0c550d5822a062a3e2c1970f89432e3d690bd921e244442b8368a177229c2aa41078222041c01648278a96209a859c3c9081142c648289028f8b1f142b3509987ca4206446890510e1) (q (ReplayFast.packedGroup 6 0x1a940708895112e015c1e3534f82fa1e141a8832b031e1e9c04e8148a69b28d49a18a350df6401499988a521de290c399934d0f46450c3b9934914654d363998a3506f64d1c519934b8efe4d263d6834d145d4d1e0be9120a68b05f41a89120a687401445488b326864d1c518871f26894d1e80288a911664ccc5189345a022290a9a1d0050df64ccc454914b14621bec0938a4305a2050c9a0c0fb05153b3637d8ecd14854cce3dc9332a67f09f4194533b8b5e188c2c9463d947a18f45224ecd915222cc168873515cf47bc2ee8ae68c7b276431e8a3e90cb004c432486781ee051a432c0b720f518f64328547146a27dc176900d114a229c45490ef216222cc31e88671d9a290c8cfc7750e66467a766c7412671219e17686fb0e0a456c521463d90ca28d44fb82ed0d3e1f2451a8383201a229c85885f1114a43bc146854707aa1d2499d84b1096a1dd401e87950c8218f41d0886721fa212c40f886305ae18440f4806f242a134c3d586a11d994cf604580b2a6771bec91353398c221dba99bd27b028d4cce308876890cb28fc4fb9333201a229487788a707aa1dd44329335a3e628c2999ca350e0a290c37d900d114a43bc17686110eda1cc43ba93318f561a045174ae79152452c4528843024e050c0a380fb00de0a1c0f3825f03660a7a432d0b10be2151c25884b50f2e1e5401e83330c8218f44288865074127de4fb89f50a062b9a4fbc4fd09ee27da997cfff10d721ac410532d8c1a1da2995c5b107694ca6483879490ff21fc48c532780b60322992c8b710a14c8e20b8450a64322b42aa531f85e6059298ed2d1031d4c6e1e48472a63301e40958166a62f149c21a5315916647dc886531392164c464568556a61f01e409592e2a61b103c40a530b80920eca984c3b30b694c1e2788168a60b14e422753038b660eda980c3bd21114bfe28e860d05fe1dba97ec53f09ee0e5c85d52fb876e16c422752f980ca072297bd1f903154bd681a818aa5e74ae43d352f1a5c613c43b7501b8902406a860d0c10c914bbe22f80d50d5d4bb613a86f8a5d7136c277816aa5d31cec91e52e78c0e164a972c6fb22854b8e28e82ff02d54b86141905705154b7e44388aaa44b04ac91252dd8e3e1db296dc6230cdd4b6602f81e0a5af0e5437d9136a4d301d493452d58a6e1e9a84cc3970a8a426425952d3a33a12d2968c04907694b3e25892cda40e1e52965d285122d4b2622c917d0f554b1e8fb83e4a4c3121493052c5891e144c2b24807900e12d2961c4cf23ee0f828abc3e507c612bc8ab52c1886a149c3ca52bf8502062a938c5070df6130c1ca83e524e20f8295ec4d1028d4aee2a7819aa57314dc22852b783861d142ed52b58e821dba959c045010d4ac6308860707694a960be878525494abe02d8086a55b1dd494dc73325354aae48a812710214aa60618df0a54f12b41cb924f1fb14a963d287a30a7a16bc313866ea3c31bec8f052a38c6e02b421b52a18eea1eaa94fc50d0242110294ec4d30ea54a6e33f87aaa5330bd43b75295910243bc94a52978e8609b437c529588b24a4e29387aaa523142c8d9528f8a16158a946c593251710643478472a513185c2cb85eb0c8e4a1e45a88c0a50b221c22e5283a49e3f4a940c77524ff1ccc3d541b1a4b206c48f7527d8086021a93dc7e7123549e62c1872ea1030f9484084b0a46f04bc91b525b816e496a93bc0a320c949d692c81b1202149ce31e8794a4e313443a68146a4df143c8e4871d01f644dc0a0839524db13441f0526b808202fc00d8086a4d3140c2f383e507c613442678141095e1d3a933c6370d59499639987aca3fb1bec8fe5263a07611bc20f51ef85a247ba930c3c908e9497e28691b2a39b47348fd87a2a4bb1dd43ca525b882e113292cc12705a2051a92bc733237949561de845aa4a717a4928c8971181493e02283b2a2bf179c8af48e582622392926c5150f82158a925c5150f6e158a924d0b70b6216cc3d352478a7e1c14818d00d206212c2922c1b303c5490e22f917d0f5d42ee25985f12175222644488dea4830484397523f8e6648f63ba87aca477190435652398bba1db291bc26b01f148d62d983b4a327104c239500789fa1c142a384b5200e17c42699192a46714542b243d98e6a13f424f87050a8e404447788f1112a17c41ec84b0a463103c22d522f8a7e1c142a99031096922662ea81c8861b0c3440a47df8fbe2262916c00d050948ae2d683b4900f201c0a0509183824242886d10d0e9d115e22b8814a1ef179c1f250a79166429c87b83950df6130a8c8c705202145d60a3914b2321443626783dea1ef179c3ab50cf914a1562853d1f71166179c1ef84cf0ea942262078458a0e717740f4506984d20b02822c04b076940e6340834f0f6110ee21d853c922316b41d849058e821db247fc3c9080123f60218045097d23d609888f380c213ca476c6fb11cf18dc3ca48e5825e00b2471c64111bb10bc22c888110f112f625284bc828b141c0a2416f834e05ba469c53f20e523462809174919f153481c48c9835241120d7c5a7035d23162cb910c9177069c87b48b9833e433a0d1c1a3211122be0d090a690c70674834411b8a22046a0dbc19f036d09960d1826484c7068c13142678346099a130c1a304c106ee0cf81ba8373067c0dc41f1834207c20f6c1a103d9) (ReplayFast.packedGroup 6 0x4fce03c802ca5f3175497c53f18a16159a9f7c40103ba100a9f6c5010aa94da63079368a7d715042a953e981aa377a9f3c50300ea15648a69258a7cb22a480153e389264f8637284690db94f7e0d281e2a3fb16142c58696a37315e434b513f9166452c8fe44418a1a44fc22086fb01f646e29c5d38b114d477e28485e700ea051c8ef83e4a7bb14240a153db82fa06328fec50923fa404296bc54925ad4f662938458a3fb47f40a152d78eea1904285840f255a244c43d90b1085e4b5c3ca487f881e19fc21a887f0f5546e639a91b8a7af40543d253d58eea4f4e3a9918b0f554f4620d802ca79f143422053cd8c4e107a9e5c0f9005938f61128e3ca793011c02484bea78f1de43cb53c5813203229e1cf6101ae36fa9e0c5eb277f228c41053bd8efe45c29ddc4df09de101a922c06f24894ee62ce8fff213e06ea9dbc73b23794ed639d829ca76706cc15053b18cd21e929d7c469092d4eb6207845ca75719843d253a98f0a0ca29d3c3d709614e963458ddaa33b1c148ce53a38c821de43cc519da33a12c26eec0d51bb94e8639a9372a73f41b43f7539d841e414410c539b8cc20862078c0f102654e669cc8a47069a29729ccc34f069629229cbc5e7211528962808a24a72b19841085393809642da9c8c5230aa94e3e8b787b0944b13ec2848a2487f7151425a43ed87f60fb4279538d8b9a172c2794b958a7e12d2513ca270a062e529c5c87b08694d262d59348a71311f42265387834206ba86bd0d70671453e8a79002a70b049c0a153838e664dca9c0c3970965481e903880ca41b1dd490687aca6ff1d4c4118552a6fb1424459914b0eaa134c0a1537b890e15a29bcc20b02914dde12a8218a6eb07dc2c9537389f64dc6382854725a546e609391b8a6df12342b4536d8a26159a9b5d18b23e5360e1ee8e989a4b360c69280d71b994da61e4848508114d9e04282e7025a40ca2ecc3af023e17629b2c93908014d8e83f81f0a6c30b943a089fca6bf197c2254ecd86a23b329aec7050ea54d6e28c860b08014d662e781c8a6af004c04353558d021ec29a9c24f0d021aba9a8c0a300594d3e03e802ca69b0d441c353498b521ea2468c64108692276234849880af28d40cb8057146a234444e49f78efe0d343d649f593ee1ea2468c8d113ea28fc51e9345148628cc399877f201a2294877934891a328fc4ec8a3d0a7e27d49a68a4314622344519534d948628c452087bd201a450c45492698df622cc8085251813a08024fac9f5148127de365876893eb1ee438f82f1265924e602290b6926b0e4c29e489d93ee015c4fa926913b228fc51e8a45126a24e4521849f0a7e1c1492387330eea40348cc91bd114a229c45490ef0be242c445987ab096a1e543a9874f01f6167c30b81390b724d3444a8a3307ae0c0c2f5889d24a14d3651a82d9268709a4141526993b228fc4fa89f700ae28f45228a43146214fc09388d10a7e127c80688a5114e22a48778a43216222cc38292470e661dd43d5880d112a1d3c2e083330b360f5c2f588c310a13b361708ecc93eb276451a89f700ae27d493482e5147e28f45228a37148214fc3ba807522a61f0c45288a921de47dc766833b06ee46f43d78a2f099e19dc34583e107c628ec1cb85dd14721204371533391621ffc0705269946a28fc5228a3114821cec3e182fb237a0cec766c25b070d27d651a805713ea0b943a08a4113fb1f0c88249f593ee28fc5228a310e763b348de4057946a065c02b8a3e873717ec8fd405793b2015c4fe8a3d0a7e28d402b839b13ea27dc80688a5114e22c487785f10ffe28dc03a926914661dfc9a6526985ca1ee48a191e102fa0d440c78387015a092407149f593b227d44feca3d201a22a49348a4293eb1ee480288a521de28c48f991dd146521363dc91dc8c7b181c3b4439b873628fa1e3c70524e90e6e1cd89d8877f1774357439b946a015c1e3851f073628f4172900d114a43bc52287750c7a4d3a1cdca3d00ae27dc24f853f201a229445388a921de42c48fb914b146e01d45228935127228c409391f30eea1cec90a8895237a1eac1df828f0cf20e6c380870922ae226c350884d06661e621e3c9f7078e4ccc4fa89fd0a7e403438288a5114e22a487790b11166467a999ca3d00ae40344549269916647dc8a59269146d0f1e02b89f713b24ccc51e8a350a7e403445288a7115243bc2f891f72296291449b893b148628dc3ba82e50e8201d41e384b501f64d0c9a7ca33269b28bc9a5c34d22354d0e172817d06a209a419482c1050e1e240e19128a667401445290ef148a28c4998c7750e761eb4766c34f145d0e6e24f90b10be212c43cb889d07364c9419943c78df648e48ab4057946a015c1e389f7147e27641768519148628f428c900d114a43bc766863d0e6628cc3bf93309d9b403445488b3114a43bc51891f320223b3451986fb0706450a434c633015208021e3ca3f13b227dc02b8519078d18f626f84dd06a221a21e3d005114a229c45490ef216222cc51e853f14862914382919e80af28fc51a863d05da27dc4ec8a35269a28f49a18057268a401445290ef0e3e290c51987332695015e9998a43200a22a445988a70be214fc25a80fb269e12c41c6849f11621ffc45283d5050e097c877893514661ccc3bf874f0ea6227c3d585e10bbe04f409c86790cfe)))) (q (q (ReplayFast.packedGroup 6 0x112486683b5095a2f1c1108bba978f2e9c1fc8c88977707c40058102805f16942ce85a70ade15b42ca802f00060014019803b178e08840f8882f107e2eec6688c1919f609fc65d830904cd2eee22483b5173e1f84685941917752e7e5cf83f918392f460ce8839106a41b483f81af21e606b40018033007616542b6859d0b4a16845e2820b178e08840f84bc79902304c64a844909764e4a5e2cc1f1a0d09ae11a8249116a08645ea820f17a22f1434f939b178e20e483690f304d606b25e3c54b04a62fa41af83670f9a2f4c5e38bd785ee066a5e2cbc5035a207c87e8bd697b70c641ab4bd78a9a152c5ef8499092e110c1ea842117b600fc1d04bd1844e08b45e5944b17852f162a5859d0b4a2f845f28be90ebe1e843e4426b8b4a2f942ce8be10b4e2f6c019803b1736313c5e24235916a139c274854b09d6136411a826b19f2205c8568bd1040e2f5c60a8bcb17d20de41ad82b305560a146108c258f9e1c7c3e84c218db22f7a60ac2070a9a514c5e1805517b22f8ca32869917c20964874922897b3015411f8c4897a322d41358cf9102e41fc11a854d17a231f45ec8cef037e032c5fe4bd98a9a1a643618cf497a322d467c881720fe15345e7825906ee0de40659163193206fc6074bcf98420d6a135c8b50a9a2f44135821118e22f3c40b90ad20fe2f6465881bf17ea02640678065009e31741198c4897b315348278c5d105a46ea135c23517a222d41058caf0b4206b440b883b194a30545ec8cb718ee29c44ad826b06b530561af835b06b20a3418083191936068c60a818918492f661808bd884d70a341354c7786f630925ecc359175330941bd8cb684d70b6c04e81a709d213ac180831919360b1c14182610382011c072802c846b22d4297852d067608d4180832b065209a41358bd1041632bc2d081ad103a214c5d48a4719420d141994ba9869e1534532868b068e32c452f946528da0bb40f0426b8412081c135834f26ee0d1c52f426b948e0d145d44235846a09ac104820717b229241a3937714e12f661a6834117534ddc525426b846a22d45e88ca1041632bc2d081ad102e2074856884b013a069c102869b0b02162c6588bd918ba09ac0e0939884d70cec27484eb03920a3416d82c5193e09ac1b082d5005a01040238ba9027a30525ecc54d0b8608f40dd804f00aa033c5fa4235916a153411a8bd1194208446388bcf102e41fc8008cb10d321ad465b4bcf833a139c27484eb09b206bc87990e117b200ec65984490fc2305211ac8b50a9a08d467c8817104242b483f88cd11462f3c63b9001037e34460658bfa98ef16842a58c7719121a842dc88c50bd21e343a48c990f9a323612c87c898ef07640e78c7703fa316a5e7d04320022f3c1068c8c99f306740d790f3035a00cc01d859d0b4a16848428c1f041a2f6c5cd8bc5189e2f9260fcbb7183e344467c8c4f897650a211ac8b5189e08d42a682570d314216683820d17c1410e66d820d17a931460658c0e846b15345f18c911a123374106859d060a343c0d6861d102e41fc0f782350196302a627c8b5189e2f8c6488cdd041a0c14687861d0b4206b440b907f2812073c6344c4f8a9a1afc34c4c498b8606ea621c54d0d661a62610d45906b122d645a8c21188615346278c490196410c5f6945906b2312c1828235149130862a58c5103363082821c52f0a5a410c1ad832b273131466108c4906be310c2a680cb17da024ca288c4518a2087c1808333210a07b2a28c38318ad31462a680cb17da311410f8a49060a31446254c538d3e50ba628c37b18ad313e089819328a1313632b8592979319843e848b5916a2f22623c055174316fc0dd48b5840e31142a688b528c615342a580d5174231341ff84990da6315a45ac20704163124a35944b17da51b46278c530b7231141168c510c2e165c353854d0a9603545d08c4d03a2311c1b38253107220dc46188b50bd6191c1ea8421092551b62a69454a8d7081c2a58c2103c251a6176946785e6066aa2ac62f28a951962a6862f0b921a72a31c0cb17d951863608698a8bf028c34d545d9786028c99354598a5e14b4a2c545b8196300aa2cc2690659515e39d84f7237951562ea869ca8a715340654829914620a2a28c52f0315513e2a6944d8d3e1a62a25c54d0146512603280cea88f145c2b354458a3a1dba0a6c34d146503c60a680f0a8870a1425d8282a88300cc7ff50ab8c520824855543f8b4250e4a1ed06f0c8d50ee2dc859d278250e601b8ffea86f15ac2b88646a86b023c10d81f0a867064c0c854318d161eba0ccc517033205a2a17c6230cd550b6287871d226d50ae34883cf08e550a61fc85ad008a0edaa13c1952589509627f921ea84713fc2ac50c38b2e430a94ac4ff077a1a2c2ac929511494d2e3bf934aa84302f40c753158a0a179c98a52df8cfe507c3d584c7099e154c96f8458a83f245c48c8887115a11642628552a83b07fc102809d0431506e303876ca83301142d683f907693a9e7568e5f0d4e3a9a9e9c73327a5505e08a84bea82b0814107541391b622aaa08c3d50c25503e2d885b30f515036145940b81e609e2a04c22f03dd028605080c4a80f064c02b5405939a179c4d85403888e125aa00c2ed04aa0e1a9ffc85120da3ffa9fec3091e414fee3ff88b0a7f311fc2b153f7833245b29fac1a71d85) (q (ReplayFast.packedGroup 6 0x1b543b64bf7881e1dd496f4bf590a220fc1314bf3817202d40164bc98f462f243d34bef978e2fb65d58bc714bd2fae30e81f0979713a427582c9058e2f2c5e74be381ca20ec1304be1904223343224b7596221a2c5ba4bd78cfe2c825c9c68b17252ea65cd8ba9176f0d345254baf8c3e08cc9b14ba994e22e6e1a38b9a974f185c3234b9d868a291a5cdc341149109ae29693aa805f09ac5db802f015a0954176820f17ae2e6c5d3837b17d52e6e0698ba884d72edc01780ad26ee0954176820f17362f5c5ce826b188a034c5f64b9d97ee32c2135c02f21ea206441b8817215a2edc12a80ad26ee083c1768b9b17ae09ac1af8baf28022e7487a80d3103e1fcc01b8be317c12f5e0518bf2973b2fe45fa8bd703fa2fbc06b81d517392ebe6528baf0146034c5fe4baf8a9a034c5fe80d7018e016c5d74bf781a6302a5f9c54d28964c9c0ef4be38d9a32b25f0c08b0a9a152c65690a9092d2f5e5fa8c0518161a94129449187aa12425ead09f17b12f465eb8ca106c2327a5e5c31906b10c361b08c2684d709ac1864b9b988651b40f0426b84d608ac5cd426b84d63292186cc0b19de08a4658430b86160c325dbc02f015a2f145db4bc7868a0d0452e4bc58a5e063c5e1c54b1773044c0cd4bb7805e14bc056818c975b071c1634bab869629c25cfc05318912e6e120823d17ea512c62e426b845a089c5fe944b18c508d62bc8204805f08d4017826b0a9a03545e980cb18161a643608c0e916b014c0de426b805e08d412488b504d608441078b9b28a615345cf904f17562fcc10d8bee9757087c1128c5a973f324410f8c0a97372e6c6488cdd1772514c605882d18d215342a581d51a1216740d68817103241fc41b910306020c241828cbd19de0acc1ab835f04a61a7ca018d02973715345cd8bab01962e7a5d5c54d0a96111c35b8496973f3214601882d18cd2e6e2a6904e84d700bc11a88b504d6082c5f18b9b18862f842ce81ad102e42b45cf8bab28da2f2a5d5c54d0b7e06ec027805517862e8e05180ce973f15348278bcb044a5172135c02f046a092445a854d0a96086404e8bc5102e2064856883b106e09ac5d58ba31772343c5d68c0b044a08a46348cef176e2f1c34f8b9e978f08a4677822518d209242a680c3150e30e40ea837b0dba2ac25dbc35f06ce0d6c1558cc6974702742a6946d176e2e8c11280cb17392ede34d862f0a9a1a742db869928da2eb45db8c6d0d82319a5dbc301044a088c5fe831917ee2edc0de800904c12ede146829106b60bb45fc4bad8a9a4c9a5d5c54d19ba2eb4a368c61044a4c9c5fd426b8a9a152c13582530d3e513c5dc8d0f173f1a9c6848d0307fe1262135c54d06be2e7c1358cdb19ba333c2d0862f28da1a741ad81ad18c216dc1468817215a06e2135c35f09d213ac1b3826b06b20d6c18c8bab28da0b6c1634bab8a96331c2738c38973f0d7c2a5836317ae2e7c5d6402f8a9a032c0174b9f976e30aa273c2dd033509ae2a58c31175e2edc660402f916a08d41358bd1005e082c5cf8bd50a962eac5e384e704a60d7c60d8367178a205c8568bd9180d2f160ce81af21e606b4870803b0b3a16845e24c1b99b62fec2d08bd91833427c0d64c0797d62fe45dbc15f0335139e11a88b504d62f44017820b173e2f545d58bc709ce094c630835f06c60d9c6318be518bd2eae5d68bb70d46094c1af836306ce2ebc5d58be585b60d6a273c8b5046a09ac5e8802f04162e7c5ea8bc709ce094a5e3c54d0a961a7c35186a5178e12641ff8d0689cf22d411a826b005e0d7c0ea81d117ae139c1b38cc1184e0d6418c81890505139e66b8cd518260f542734bd786c60d9465f4bd5813a069c124852f044e08b41158bd528a62e746038bfb17de2ff402085a100be06b440e8853181e0ccc180941d06b2162c1bd802d021a062a5cfc20b0a9a2e7c11680cb006643cc41088cd0a9a152c60386a30b42185c3238c0f17a61084249849707aa1b4c6098c0497ab0d7ca298bfb17de2ff41b3835b05562fe25e9c54d28b52e7e2a68b9f01aa516a5e3c6a31a012e7e1058bd109ce0f5460980bd006643cc41088cd0a9a152c24b869f04a603545cf85a10c2e19143c68d1106be152c1b38ba70f9a1b4c61b8bd719892e9e2a68c50973f341c3698d1689cf02f42a6854b092500be45a823504d60924108802f102e207c856907f21fa2e7c5d384e717ca15345e980d518060264063804f00ca31246334bbb8c3e07c2273c06f0a9a139c2a584d90806101c22386c9092d2e9e5dd803f0b4e18dc5e383d518262e9a5e3cbe5178e2f4e2a6854b088e124a5e3c54d190a2ed430f81bf03e2300c0449326974f2eec1ea83a30742127c2a28be5174e187c0f781f1012e025421a88790efe20525d3cba719120ffc6424bbb97a6187c6404b9f805e012422485b1219a0ed41ea8bbb18262e7a017d0f3005e06b25cfcbe50b62012422483b517aa187c8668817103a41fc40181f100062f1c0908b9e97770f546098bd50c3e00cc5dd8c1586e243ca609c59d0d4a16e49e081ac97770f545f2803321e62074410880311462eec2ce8bff8d4a2fa62dc85ea97cb15341108227045a316c5f98bdf80ca4f125ddcbbb17ab32241f88c84977712b45dd8121183a0fc460d4bd38a9a320411081bf03e22ffc0448007189251246324bc78092) (ReplayFast.packedGroup 6 0x2a04a4fc9f714b52f465e88a8ca92f0b9c0b54bd197a2525ca4f8abea943140447c88ad27d545de0c9811322ed527e280896f12da064c2a4842102260bbca1981650082526c55c870520624c7c54d549d8b624e4a610cc210709526e089949aa91f42c42f8854909f61c14258948f0ead40c61cb9030a93714449e890d526d640d2a4bd49713d95266399937ea92f2afc5e8878d0e921f243998509237a0ceca008a40a92b11dc23d83c90935524e877923ea9230e54261548f88461e52625c05f03912f465638c4b291e064c171896f12da044c86d943302ca05e40bd8bd0a91f064c089918f21b60bbca46c1791295312e55f854113da14242aa88a5115243bc459914b189629f4399948c9897312c9a28a6a98971e140be812705a240449ee86fb01f6450c3d3918d031e0dec62544bd8a1a12f2a46c9f714ad522e37f87dea9130484395828a83cf07040f35487a8c64bd2a2ed30b28ba0ecaa42c34723fe48fa444c8890d59520e12687330d020d1c61b54818d065204444923aa9031a0c9d6547f8a920cc468591c3a3860daaa3ec01100260312a3dc513090642ca7c0ce790ac23e4a737ce6f0ac23e02a36cfe71ec93946a368e50a3ab0db48ea829c9ef73dec736546b9ed239842b08f5e9fcf39742b08f5a9c4f3f9c71384af1f9d39cea358e72a8df51bc73f547991aa235c877887b0f5a4c5e2919316a69f144c24183c908021024022934ea8ef18fc31c8896a8eb0d048ff90faa8e7394ca38cf490ac23d12a37cfad0ac23e82a36cf3d0ac23d02a35cf8d0ac23e1aa33c50b1a2d519628482d30ea93dee7bd85611efd4c7e089931ea8c702e4a2ec11d0321516e0bd80b50319516616d81dea8a70e4425384f2a26b320428892352269489626f92249b533e147c6842d1b515146137944b825203e2a23c4d709ca05a2983c4dd260d505e095806ca81305ec20d80aaa80b06a40d282c6a8070f3403653f78812100c9eac5ad216d4f460898c810a2244d42d983b5279206429e0c17902260bcc4a553a382f206a413c858f20691d5e24f854510251d463a884c70ead42662f39098a7171ec49c0d17d2759334627d8cd092970a2c14186f104f1251e4a3894b00594de64bd897f00594dae095807b02cd4c7e042931ea5474bdc9518190a6b70d04198935a8357062c08681ab03194d8e0be935f8242062a964c7330efe19fc964535b8e6615143829048a64f144c2418564a5cf1904520519d8a920e5c8ce52df8df64b36285927582424502931c5452701496639993d4a4ab142493a41b18a1206c284cc4f9213131963148c6498c30bb46304bd381aa2f4a5d5c345175540e639d9038a48f16740d64a27944a289a8f7c4f7248d227e28491ee8947142492c40ef894603ba250c4a1113d1bae25086ea989f16cc627522f8eea437a078c05d01e106be0ce81aea17713dc29f90baa377142c25f5163832a511a89cc51727ed43ee3bf834124c90666171812d033143a633f93d90f5d433623c847707a24f42854d153210b22ac831c8db0d61413e25290faa087029493142c38e660b0c40648dd881e2372471c40f0a92238a809c28b05061bc43974d33871e345e09084be9a23103c92a4d0f8efe4b7a685c3312745342689c836106c63942683c7b91a031c7c3d44cfb8f860e2a67cc0ad032133d6287913699df044c88c4ce9a1621e5266ec50b226d335e1c78c8099ab1e2c29e4cd18e0a316a667c1210e564bda662c54d193133060898190997f3f7c7ac86a31fc132f634a847a997714ec3d24cb3a80a272a658c53f22e132be1c783910a36101a652c25b07150c7e18f853c994350741084c9b8a360e3c1c8860f202532661c984a7192b05f43c2853c99231204644c38f07264d7a640c511282d31f62a0840f2716403263bc6610f5131c61c7839126b531b628e913298d3143c25f4c678a3a129c1c88741025a13ca632c2090cdd318e60b832c98c309540f44c5f85a64f7262ed1e910e61ac262dc547259a12d2628c48511fd313e25d83b6988b17ec9734c398a0248ba615c50926d647ba5e7c0490b6243325e5c06f01c52f1636186989787030c55a44e9861a00bc51a430d805e0d7c5e284e9187231145e1830d06b62f3c1348bcb0382027410082830b16011c086802c861b0c346154c4b982e0caa622c52f0a5a310e0d481a70659305e04e9378978713a461c835f178a2f0c14182690352310c017852f0a5a0d6c195809d0402162c60b419f833e418a621c52f09d609bc07c4c3989d20bcc16d835f0a5e14b42a5835b065209ec0cd818a986f0db440d87b089d30d7c1ac84e88407069c101858b0059309e0cd8c3e982f2f141af854b09d613645e1819b02d62f4602093f289d30d7c2748ba9199d13a62748bd1061b0c346184bd189d20d7c5e88c3089d30d7c2a5946709d12f4616d8bee89d30d7c274854b09d613645e8819b178604d40b58c1717de30860e682c8982f2f4427484eb039a076c1648ce9182e312c145828300761bc413c859d01ca3ffc60fcd3302012f465e88c1e980b30147ff4c1f999e32941b38cc085570aac1ad41ef8c3e07ba60ec6e904cd306e13d8bfb86b60ca23b8c77110412f165e28bfa981709a41ad4c07820234cc87a4bc586be2f12602c7e9103d2ff62c0866e97f714bc0c64bf989d2152c26c87cd0f9e))) (q (ReplayFast.packedGroup 6 0x105c05556158cd2085a49ac4a71269584e0568bcaac2303ecab845d38ba61a5ab07c5e70d51583626b84ab005a582e03c9496ac1357d40c7560783520a0ab02c41308ed580e229844f09764b52b00c53f096157fe1b380e2a037246445685588cb7183c200464f8a9a104c240942b2036196c3279166abc7104c23e95e2a2eb01d48ba537d8a02179c2ac88a926fa429aafec33b280157ee1c181e8abf319a48fc9420abef19dc35655f58a72061422855f389da01b2427c84f104948de0869236abe30b64a82515f80ea457aaf7c41308fa57ac227867724cd57b605e86670431488e911818eabd7104c23e931aabd301d407055e78a9a50ac8b355e58a6e113c245853b0a6e573c0c751678b2640fc8b355e3874e4f3c0c4844cabc30484ab855df896212d41ca80fb2bbb54e422655db8e5604848bc87a90a764c72aecc5e721514596272812b22c9575e2ee86a8abab16c485b55d382fa310aae5d5cb1ced57462d081acab9f1144627c04b189d57360e0806cab97398c1b38e82ab931d4ca28c8ef28a223e2ae3c4bf246a4502844c3bd284622944409088a6434c8442f55c58cbe40720bfc10902fd570e280885710be514687788ad28a15706395955aa5db1c5497654038382500aadfc1a9034e0c92aded40f216d5426090872b2a12333a826c3df209a45aaaddc3bd07c156e62d885af226d56de0899432ab6b2454459874eab6748fc81091b4a44714e49119034ab6314e40c655af86760e12474c06711d156b636a87d2ab571ccc8e855a980b600b29aec4fb26b9569e382910ca33b14148ce5451a72249920bfc17f28a14bee97d844cab4b491c84f9228ab47111498555a18a8e1c14891559f817a06429bec0fb26f95676430836aab3709441b54af985ba2be2accc1f50659565e2d38ffeab2b026c20f5059885e41643ca55938a02487a8dac54723695646270853cab1f151c891558d86621de48e18796ab17441c90f558988fe1592ac3c17d0a79561605e818ca6ff198c05e844e90ab215441051d18a024dfa47dd1d111f54a76264929cab07320489a8115008a0592ac0c3972af544362a283970bce4432abfc2f3051555f60ca918eaaf713ec2a284b0aa1b320489a81152a1955e66d28d5901a237c28d0c11323412ca61288b28aaef1f848a1557591fa05aaab9c5b107614436282910caae305f40c7556f822a525e0969496aadb1ca438b85929207240c12252a381f61bec951556b8a26120c2b1510d896222442f8904b11e244323f2c7e50ea555a61258deca8ff0944a3f556786565596319841eaac709a4142548584965212ab0c39528cd557e07d818eaa9705f4aa5555d8bce227a153c2a709e5556e2859140aab3133c84455578a260f242418402aaab1eec9d552c190f642c496055539c2e383c2b08ddaaaa318dc219554f8f0a05f41348c62aa970484aa5554d85b64242aa5c18f2a93142c9e49500aa8f0974a36536589060f24289936528f555162d885a908014a8e438887b2545550e133954190b60db2a9fc0b511c9132e2658812a0b30e5437d8cdc98bf198480e416fa0b205ba14ec735059e1d4a133c2d31166452c422889f2022317c19a829d05421ba40758266a0fb4e7c879426784ce41f40cf5535824254d2a9ec28b0b5e404aa9dc7050f2d302e1968c0b065554e629c818eaa6f066c9b155358e5a4502a99c7270cca1e9aa98c69b29f254be0bd853caa5b14ec0c7552b8a6211eaa73c57729cd33562c7858b07263352a94c57d0b0a184aa93d38d0c25514e0bd8535025a5014a2988f5020d32f62c283910b160e4c65e52d389f64b4aa92c47b0d8211d2a91c0992a3d54861048670aa3f016c06242f9822a32040c982f902ca02140229134aa3b0bb412a838aaa370fcc1f881e8aa330ecc1d880450b5a07a2a8bc2ed29f5545603a8d4a90db20444365513a81e0ec2a7dc1970f7e0e2a99fc17d0f0a53ec1c08373267e450aa7dc17d231a4f6c13d94faaa2305e413c540da81a0a12a87c5790af61e2aa86c049031d4c762619079299e4c72a85c7450e864052a84c4c320f20644a6792d0aa0f4b6403e81e8aa0b048414554f38bce53caa81c1212a03142c8a09235237553fe0908190a9fb0fcc47e83b4a9f71e141968329182e0dd43d254f98152081221bc1a7041d10ce2198521086d53de2f38fe2a9eb137426f82c6a9e7093c8455063a0c62422a78d4ed0b6214f43c4866aa4570fc491551b589f646d2a77c69f0f9153b62d886270cd553ae01f85a7265e0e8aa74c6290cd5539e2c0866aa9cb18a410253e99a964fa473154e38f8e538612c838aa9bf1e447f854dd89be137416394052961536e3208eaea9b315e42c4872ea9af078462581e8a9ab081ca5f54d38b6652ee02490b6a9275334a5d42b5856e0ad4279525da926240492e54d1841a19c226cc4d90a79533e2d785b1098553362bd85890cd5532e34580c3275953261e68408a98f0d3c4ed54c5869a294aa61c5dd00de3182a60c1f5296152fe04e80bea97b07d419554bb8b5e1cbaa5cc2d10e6a22cc4229011053a1bec12f8286a96f0f4423d54b586e63a0aa59c2110f065072a58c1c10059527e5408733293d4b6696c81e8a95f09641c354ad869a45c2a55c6430f2952a63288592a94f318496cd2d9010d48de0bc9236a94b0a0c1918210a947) (q (ReplayFast.packedGroup 6 0x48426191792bb61ea4224952cae5b474c09f571b8c225c6a3d9c68b0f6549c693880fb027e05043a6813aae570e74217530b87aa0e5c6c9930b1d255ca603f816aae4f1c948c253fba7f6155ab92c07501c50e6e38f87a90f465aec1cd87688c5b22cc9ae441f8c5a107aaa0d14b2a815c8e0c48218ae431f2c8b152098a32482288fc129223d5c7e912816cae3b0d34345877f0f654bce33492f2ae371464204571988d21a62b30d5b108a10b060d481a5058109962cd96608017002c003829104ca5c5e2b981bcad57170c30f82332d5522e6856907f019a15c445c4e059c0a382ab8ac7330f61381669683dd1c095c4e79183dd1aa55c46785823f1c215c3e2d4866aad933ebc78e82331e01466e2a387052335570605e95e4821304a408496c8829b053451741238e561efcae0928f19ba1ea43d181230b62110c3c183b5230219bab86c71f2e170bd49964c2183263082b84d483145d0cbe0d481a7065d4dce9b980ad0a8a19049ae8705258223c29b9d37301f606429e8c19527a10f7e21786a107bd5c1e0be9584ae0b093c5254d8d9b1a034469c57039e9a3d443508f4ea0ef41dc0595701825623cab7fc70514f1174e279903b0ba55bf60968352a2cb04a48b256fba076118c20f56f98d021a2c57056f782fa0c840b756f58a0e4e12b79c7c122c5308609682ef22ba45dc26e8c20ad035a048c656f182260a0aa6fd4df1fed5bbe99783a0a97b00b487894bca1030e5c84056ed8d1e4c6a0b1c16302a213ca002c00504c15bae01988b52dd3427c7ff56e78b4250e2b72c2270d194b2e34580c325961eaab71c67f0eea48ec46a9559910243bcaac56e1899e1eaab6fc50323795b760fa802cad031ee43c2966b228609fcb405629ac52242ab6dc7c726dd446e3ba911aadb319843da8d00a4af140492b56d785ea31140f056d58f6e4772b69c24d272d43b63a090ecada312a42795101832656dcb659463016a4402b67c2ff07715b3628b8564ad97044cb64c2f7223d5b1e280916f21f55b163da91dcad831e140be96c127b544ce28a87b722655b0e3d187690ed6172c8fd5033825601ec81956c1a21e59aa0a1c12705a2050a85ec2cd2179432e39982d321955afe16991aca41f145490756bd91fa5402b5dc7230b521da2b33d3eb2cce2292872d0e51171533ea6784c32282112428692d09c8b5ae473c830306263912a5dc5ad29755ae618183091c8d5ade30e81f29c7b41bc7ff4bd597aa3ffa6e5cdcb1cbe38f46ed4dcb9b9608b411f8e389b9737341138dcaad6b398c6ef80d31b2d5ace2d08fff102e41fc30e88b8ad631a8c5d356af8dda1bd414456ad8b4a00ec7ff56ab8376001c0f856a99f763a342b08fcaa70b0b349c256a78a26158a8bdc50722f55a9645290ef26955a8e21084ad072e517469f537b8f764deab50c11d0172063ab4fc44503215a768c28c810b660454288819502ca53f433a569b822a064c8c6569981d60402b4bcd6707ba3e72b4ac41908f55a4e35286a71ff15a46216943ead1f08443d3901d0f060812b46d00b27f74fec06f568b915a4032b44c77f19615a1e7b1874d1ed15a167b086a51fc54dfe209848126fd5a0e40c8ffe90eb028c10244c9899213441f1413b8a0e134409d83e28e5b094443a41fb86a209a419282c105060a140e181c1228a1cb438c81fb0b255a060be8c6327b559feb3d967da1f243ea487c4d3121d59ee2808558a52722048779292a36f1424169875285c7064c17191b68bff1cfc39e8593105617fab3cd0ef11021a2caacd5590f5559de28a8562aceb18a4312832aace711cc23b83d1018959c628e876aacdf015411281baacdb1cec150566b8f0a1e92b34d52d0f4923fe23e88fe898b235446f8881115a155c2ac8521098a1162b33c541261959961a39354a24f0d0c893529388be11742679292986f1a2c1a3824b186d099e45290ef21f622c4430884311520b4c3998127068a0a843d8836d044e099ab31c1970acd59861ee83a0acbf024c0f6565d86321a6ab2dd3112071596617d8ca4a3630cf48d856578cfe397ab2ac30106b946663829198a95f1ef4a575651825a1d04b2856538cd21e9ab28c2eb2809593e2a18556ac9b007c01280c4a74705f49d150438a72410a5cac4f71729580627b9600a9db10fca76526389f2498a9b5c51b26d553e631994f8a27f0b4489f51578a0e455a853c505214d4a9e1ea92a687b3049c1ec444185a211021e3c4fb078d420627c9080900f13f44034d0b8a92342ab25c5f90ecd5926a9687a2ac8f3eec7dc86a11f6d589605e8669089d193e20987851886193a32fc5d50439193e32f84812c4a193c3d385b32bcd5916051906aac8704548e45641822655c2aced59d116158fe3318450ac7b1d0497f563b822658e61759342ac6f05f4a1056358c1a1dba487c90f10ad44f6877913cac670ba43b65631988a07a2b17c5f90edd58b61c9838f08a11e663ba8798ac57361406b8deca1d31ec426790e8ac5322b490f5627879e11d2a5bc413296d4c469888918ac4b1e243479590ac4700840138391018a11d22ffc5ff0ed15886281921eab23153420984812b22464a9ddc085277551462809450aaa302b4aa8561f8ba21d1a924c049249143de1cb90f6a777146c9dd816aac3b03446b5561b85b607a2b0cc12b02d54df6169937cac2f) (ReplayFast.packedGroup 6 0x4c448f94c03861a256c571830112ca162c013858500425e8463387412f46031c102869d190a12646014c85810a18446574c039a06300c642867f0472295abd1c7c325fd5bce1c780190056009c0108967285a4de222bcbbd1a62115c6bf4ae3861a1f144ad430d92ca0c344b58ae312465bcc4b78021004e0064015854b18ce251c19e835f0602162c2c2869306ae19fcb54430d92ca5e8c186838f12fe50b44b3900d114a43bcbd2896f06825e62bd2c0190056009c01087b523e631b44a3430d803200ac01380212c9e229487791f3061a251abd1cae312455e7617a9104af37412cadd5285891e31c2571c9652f360cc43bc90bd2f422b8c3bc834112d6140cbce921e95c75e6c4b2833115c61524942946112dd2b8ebcd8ae312c95e8600c802b004e00844a34ae392c22b8cbcfc5150f824562571c96f0cfe0944571579b92fe0d043bf8965071e50b44b3979b12d64034bcec8a521de50c44a1579b803200ac01380212266251c16691c712de5b640914d839b063aaabccc77f0cfe1ebabcbc0d11acd112e1c7839308955e562a5817d12695e4e1cb8d6eaf230b4c399935caf1f1e442174c89891a3222bc6d35d0e0a23c4858958e861b0c34633578b8a963262bc4c7052b57150cad557878f8e0e22bc2c34f276d5e0e3d0866aaf0314cc29684f2a3d313fc8f4577f8c2e1684322906f288152a632e94a8aefb1d043e8577b8b320f7401e48e3877a0e5c47154358c3a50d2bbcd1a72eaf43e480252efa5de47a28f5c0d31a3d116e1de8397081e56ec8f5845aa29b049c16893dd229a4fb2b84c77f24ca43e49f655438676495a8e6d1cd071e50b24fac7c305e227d2aa0d21f098e48f28e6c50f23994fd619d93b685df0bbcbb44ecb83523b2c76b830927e94dee27b9170a6b3077c9ac81e8a60319fcaac52a9849a4b9a865c77f2195483e48b888726011f9e09387e6a3b70b3416789faa3a7474c8bd47e780ea141c16684d5aa82051a091c4d50246291451887e7032e28d40ca89d900ea049c28382cd028e452c42d91db148209441a2836ca3b706544ec8075059a141c0938147100a43bc49d89370f76476c9078a42a3b7495437d914323e628ca3f3c4d5148a476c51b87e71486492c241819714761edc34f8a3504a228bc065825d2551471e128834521d2471a3f3c4d50fce47d60ca89d88fcf13540918a45032e28c48ed8a3504a21cb616881270e6a0d14a4194752a851356522812309aa28c428b91f5227228d457083d5104e290c52097770a0a0b3c1a2872c89ab291409189d915c20f54413850700ea290c5188127094606c439a87e72eee1eec9bd8c3b09aa28ea9ecc3bd0cfe4f6493f56f980ea179c8b588f711f2412c07b9744abb70b4c1289474a5cb1c5caed412382464b929cbc3971ead4b968d789d8824728bc5228123068e4e5c284873305a6520c52087bb049651d43f292e514654e5e52291331485048e5228135145e28d43df812305b2015c1c5838915c2209c124833b14864e5c12d8a40ada715847a55663a0761a72a30c74105d25182b2bc7410c1a0ba43b75635868e5b4aa41c2d32905570e12583472b85149629290deaa8f145c3e3966283f70b640fd512b872e44aaa30c5150f8258d2860c6ad0ef61df486050e9a1de220433f90e895c32b8498f8a36a5af0944b7152858c821dd43cc867f2ab22402265d2c90996244a570cae1146d33a619891ac95cb092c5174ae38eea0cc41a092e695c32764570851319d24db4993856515ca209c51a92d7250a2b8a96bca3504a25182572c69f23ca19c4289932726da28d41288a3925ae28d4128856515ca518634f946104ba595a973d1a90f5d4b5e3209546a50b0b4cb844ae199d24b149938ae1146a28bc12e96f90186092cbab4ce999d228da8b6d2ad081e19fc43f96e3122e034c9424ce98a2645b48f28a4514721f149628549264e290c52092e714764b5c9568775147a244c3828ce8a2ab141c8aa57779482290c2f38a36a3b729048ed8a36aeeb06940f049398b6624e2bb9c3ff09355dc622780992ce55dae2a3976a8be71cfc2f9876eaedf1cfc39e86e526761b8abb6c0fb19f127d638f89f4a3cf0d441c449f593ea0e2a132c03504c9117e03a83bd018603848f3845eaed713e425a57698226581a8e6d42d0e3a503c8e65767a31a0d72bb2c485263542062a2908098c705f46319570aec745349c244d5877a1352bb0d673019548ae222922aaebf11d434e575d8b5a4b42018c13d006201dabadc3b3246a556cae3849b0926136c362847a8fab068404980510fa95d661808278aeaf373472f97191cb1442e45185ea807b00f4885575587e65d0c0434c1d81d63072ba9c5ad20f301241da9079216d01ae365806aaea30114995574f89da1d9aba6ceab0e9a39daba5c3d5010d026e338866f0f06026aba4c6612cd53e067c08f96ae8f01d416985e706da216c8fb914b2e8b13248bd513f824e44fa7e8cd7507ba3f42ba1d13507655b360ca96cca67314643a082e926715d0643581aeae7f0b4ca3a53ab8f7a4eaab9ec1150a2205aab9bc51d2e6d5cee1de845ea4871a2c92157398efe1ebab9bc2ff02d95cd628087330a4e14848b8573384960b3cae1d5c306d95cc629f96c6ab170cc4ac5836aa41b13ec382873324195cbe3999664abb71e0494b51798e56))))) (q (q (q (ReplayFast.packedGroup 6 0x3352135cc9904d624ea349c94712ca25844b5896f0b160bc428080cf12a61614349867f1a3632644bf854322de4ab24a3c96512c20bc44a3896f12d60e3c6408967201a229487788810e921f449ec8193263e25724a3c0cf12a625944b0896f05e21d248fe87d10f9219fc9a28c991246006401580270042251c168933f198d2586067895312c25e2c4bf496192520bc44b0895b019e254c4b289670e0a13ec3c6858f0e9215f439797950ee6260465793d293030064015802700420b3c16989472342248a4b0c54b019e254c1788929032e32644b3918d12fe13ec07d95b30e66223419d937112de0b2cbc342f192ee0bc43e280cf12a60bc42a5896512ee162c73385850d2632644bf896f12b619fc1c78393004e008406382512dc6258449d80bd2e0e11342b089811c2d399e942895d2f3e25843e0838f003200848b18923010e01d46b783972a96259a178c2f112d50f7e16691c6877f4a4c89d42f185e225dc4b283bf12fe1dd44b083df195f1a2c4a143df8a82103ca0f95590f5622942638552877f0efc0108027018e033c4b2898107be254a638c8b10ffe036a1efc7b5181e32621dfc9650a9e0e3c1c884971cce31c43c6896112de256cb79825107be40344ae88ab0cfe146420088db077d31c6733857d0b1619ac2a7849718e232bc3e7921b12dd399e4b28e6712c225bc225897e9ccf1ee42a78e6712dd35d62cd9252995f1f3c73389d298e326f43e78e6697ef14642034bcb849613161a19130889715045fb42f192ee35d4178896518e225bc33f819312ca153c4b784c5071e0e4c4ad825119021abc35689670bba18dc806844b08a222c424c80ad0ffe2f2c6574c7198e2257427f898112861a2cb9d8881114a403490f96f285e325944a189810042009c06382f09aeb248c4bb908925de457400c8021010e009c06389650a9e066c4ae80751aea1f0c4c08d309aeb25942c585850d2612644b7867f1ae94bbe281896518e225bc2ac867f114a2604949515dae0e24ea844c0cf12a531c62458c709fe70b2c3b44d2f914a43bc9174cd589d23262178c58b0b0a1a749d240cf85e2033c4bb4c9b893e13dcb3349f58efe4a6a4c4c70513851efe39985010efe52b222bc9c50e0a274a17ec7051371033e17e8457019e0e3c64089672a8e25ac29f84fb0efe1ccc8b8834d1285033e22b82fd12ca1efc06789230a12545c4b58559114a43bc4fa8942819f248c4bf89430e66115c17e89650b16009c2c28021069a033c34e868b01865b7c70b87c712d51efe17e82591275115e17882fd08ae24a44b2858b0b1e16142be896f12ce1efc4bf872f0e0a26244ae95290bce1a4c33f8ff29313065c8f290888f7f25bc17882fd08ae065c4b28019004e008489c87bf12464db44ae95290bce031c04380751a5e2606061894288af260422b8922930325bc17e82f103264c7c4ae95290932179c74d445792ca25ac4b7877f0cfe5d5c93f42fd99360bf44c0845712b626242898cd512de0944a3a82d322ba248a844c96112de162c2c7857d125225fc397866b12ce1c14a6d4cd593120bf44c0895b032a25bcaed8922931326244b54c9b803200ac0138021128e0bf44b7895b13020b3c8e38964991309441b6498d859e0db217ec2fd1313256cb3f898085fb26044ad898d08ae0bf449782d312ca1ccc61b8988931b326c22b465b8e0a196a4c0c2f112ed221e090838f0e56130a1efd00d115247dc453887b0a7e13fc1de840f072e0f7c844448d859a45ea22bc48d12de0bc44bb895b12ca257487d867f122a245c8fb888711b6115a246c95b13022574178848d0f7624a44c18977003200ac013802126f225849ad896693070c3449d448d8a960c041c780190726129c0109163010e260c644848d089a4dbc0c28cd49307260c8b18922930725841c780751ade0e5ca3389669303256c1788983136e26c428090fb123222b49f589ad061a26024c1c96b130625944ad82f109fe4fac45288811a224bbc061898ca5df13fcb3e93eaa40743bc87d498392d6256c17889832cfe26fa4c1c96b12b60c34178967f1305300e09084c2978314346994ae38e0a268a4fac77f0e661a2c3d549298a1634ca32dc7972162480a22bc5050bce0ef4977430d871e0e4c05e963e85fb0e3c1c88513091e196a178c2fd061a0bc44bf8961127619a468342fd85e225841868ae305fa300c2a1858f0602162c3c6878b0efe006401580270042248c2a88d03114a251c877845726c225bc9a5894288af25944918551115247dc4528021004e031c1c780190726129c043895d00ea47a449487c31a9635e422b8bc10a79115e0b884570d6e57d2494c95d12ca0e3c2c585850d2625bc24c867f1fa10c36186895a85e3300c4b2854105fa0c3417889290aa222943bf967913090bc660189650a82103c687896f05e21f0c99682fd18061bec39289f5262140c627b903093eb0bf41868c0313ea5ae42c587c30b0a182c12d869d0db95ae63e182f10842162c2be867304b20e1c19d932d0df61c94491897f26225b7c398979ca6231504491896712ba140c81849f5871e50b4b6c805713e9399e4b2858b0b0a1a7c33f8693092e3faa658ce792d72399a601cae312d50bf665882fd060200ac2c78c03051a09e4b784cb198062b8c186838f134a1dfc39d834b1902268c27b8cb09a07) (q (ReplayFast.packedGroup 6 0x119e1bb8bb885470264835416386ee0d6a0acc37706b60a8c0628099004a0ddc065854d17ca11940b1874902b20d64273848708ce44ec662947d2e42588c83d42a382b2032c2a68be508ca139c1bb893502c61d241ac848704ba119c0be853d09c6139489d855d00ca016cb90962329c60a8c0f2513b894a561a233c93517ca46ac065846706ee139c24392b704ba05641ac8465198a1534b359481094a44ec29e9015003e0282a40c37701962f94273848704ba0d64b35820d032a588cab85197894a14f2273d19706ee139a8cbc37717ca05640cd812d06b205f406584650a9a14f426b95809aff0ddc1ac415981962f9423389351afe0564b3e81e5057a0afcbc0415997ca0ddc26e84df0aba066c17381592a360d626bfcbe528fa0ddc065805b1afe0584065837728fa2f9402d8d7f02aa04b40eb95309aff066c2418086863b0ddca3e8c0b21565354b1f42b789f2465a0b1c93506ee032c124833b01820d641ad81630e62514c15b948115921dd43d6891712321fec45680e12c9e01bc560947b032a2a7403a89ee82c70ddc1ac817d06b6032c5f28465126a15340b1831d0336121c2ae825d0a7a1394252962329c655c415982a32a46079218ec16306ee0d6c1ac80cb17ca119423391ab126a15340ca91f1025a2b0452c831d09e6129468c8abb0d02403456288a709021214b3c85f115522a7407d9262863b05f4065854d09ae14f20b1c37706b60d640658be508ce46ac49a947d0a9a14cc18e8d7f025a058ca9497809aff14cc1ad854d0336121c241855d2cfa13cc3b7813113de29645628a9d010e01d43408d7eacfb0ab41579780acf30ddc1ad80cb17ca121c0cd812d06b211942a682e72a6205f426b84dd2a3614f2b11cbe506ee066c2ae80cb08fe0d641ad8935031209a416d8285290258fcb119492ac7f0ddc12e82172c8a58fab33d31b2166106ca8f56598a360214859563f86ee097449a821726de0792648c09903120614648853cac47514c3b750538b5e085a5f2c3770196092419d80c106b20d6c5f296230336158c26d84dd09be09a416381b320d6029482984730ee61e2433b85d50d2a095c51782471066245c3d7551ba8fa0c74a8d5565aaca3f4ab11c37706b60d64134962288db1534270846d0a79588e1bb835b17ca54a4b06c12d2b03044ca9855659fd210b46df5531a8fa05aca8b951eaa5304b4a3e84dd02b2546e163951720d5546605180c4a9c758dc0be947d2ae2545ca6a80c5065a019cbc0548182fa1e14b3590ab06592f961bb8be498d70db440d87ae96f347fcb8a493586ee24d436b86d5039e2de41ac835b0ac6137426f826903b20b1a5bcc0cb06ee24d436586d70d7e2de4a3e8c6b0a6e14e41ac819b2c825016a6a8c0a98d70ddc0cd89350dae1afc0659673013259041ac4b7988265dc25b5cb6b072e2de249ac37706b254640c1837703b209740e780cb0a9a0d6c63581a701460c8418c81f7018a24d403182c729024452635c37706b6546ca8c8183031207640ed825d039e032c2a682170b5254a4a98819b029631ac29e9507063a538c27682c698d7138c27084a7095250142398c6b2aca18446228657093555963e88c97011e2f9a635d565093618443e88c6aaacb19a43e78c6b977e346464b823318d554c60c1818906ee54c42998c0aaa630ddc12e82170b52153429e950708fe538c8ae9673079e009481f552986ee060c29b8c0aa9030764a40551baa3206241bb825d0b920d5634a821d06a954661bb81d906b24d0c1ad551780360094013809920f5541e29e90a30f0a0d62a71d5eb06ee09742a6847308fe066c0ac814b09e64e34a29905ea9b7170cb7554b987aa4caaa56c819294f00cc87954818b560a12847c617287d08ce30f8233211d514e3a0835aa11f2e7c84781f0863f0c8418f54498fa21f3c3af87a6a22b1d0c88a4b2984962ca2a0fc5430a0245bc9405403819e4f66243924ca7a71c14ac053a587ba35ca65eccbd198b009c01080c49317331406749859316269c127898493170944125898aa1af435c7ff5379813211a4a2452878b2e16e446292870bd54dc636293aea2eb141c8ba51fd849e47f2844c03f2111050e2848142a6df028ca8f51cd8f6a47329b6c19729c54cfe28596bca63f1f0cb2c50318a8240c2432c02710c9446e2d3911a8b471064b76403d8b4600f28aec39322b944ee3c3913aa26304c48984cbd997a033a821c53120854c460549564a2bf14148af52ef824e52e2976c255294d49be283926ea1270b0484952ad8a5e514a953c62f2a6143de27d90f69923129cb06464f9922193a8a7c503229d4a160089506a3fb030ca4051c788424a9a8bed51b2a3121960128864a2bb588c067513b8e864bb2898c07d2805446e01f83a4a12b45f4b9d50898b4e5bba800c5a11ffd3a9e10f809317d5399e74e842d1d2538a62d094409a373a9c68d86a30d4a3a9268dce5d0d42396a66ac5a117a9331e1299095037132be55b8ac30e0a2b0264cca9115121c1454749af8b3a40041b8944093130d1c88d49819312273a4b7cfe31fd21a847f549659c1a158470a49618f0a55524a3cffb1fb212bc71446938e0a496217ed1bb05023372178c735024e2252135c2fd135d033e34982f112c225ac28080cf12a62594135897f0a86154c45290ef195e4a02135c26b0f7a) (ReplayFast.packedGroup 6 0x4eec01684b7011202ca01ec00118b206941238189182200f41ea8c83088e056464b403d88de31bc2ce81ad103e43f40008c59034a12a42538c13007a323c64985d526751fb623782cb00de07a22b7c6230d2d15b60c48c1089cf1b64641446f88de325c27382cb09c6135c6118c830db215843e892dd0f9d11be2378c2289cf00040e78c5889b30f541ee8c7f2b46320a25bc421085a320c64585610d9a126a122c163008a1294981924f076e324c21085b10e9a322c35394370bd1058e1f98c8282b314c427085610926549424d4001800212940ac85a70b42167463f8c8b190e2f3ca1484e717990566000816302b20014611415984c205641488c7309520a34255827918f20c0440e88530489058e611826102b20a4463984a9051a12ac13c8c79060220744298163048b42bc63741638ada098425b8c7f007e2fc40008c7909b22f341bb8245041a322c0b181db190d15b613084b718fe00fc5f88bd5191e000426c8bcd03660b2c2998ba501aa320c6118c6f06ee1b1412e820d03ca15b464b415998f2308c26c8bcd04c220744258817215a15bc16a81891822056409e8ba5048e2fc402a9229036e321c11281db18dd15be13084b718fe00fc40b90ad000214cc29884e106be0d9c6378c97000a2fc402a8bd52452323c64386bf21b21a6431184750adb1584a2444d984c212dc63f803f103a212c40b90ad000202b426c8c790fda324c2b6828d184615bc25282d705aa1d3409a8c8700ae076c107456d89b200041308817215a207463c82cb0fda12ac254856d18e609e41808c9310a6138c26b8333066e0d7c1b3878d0f2231bc64b8c8b0d9e076c3b687ca8fdb00041308817215a136463c856d18e602b429a827f031d15be1af836718de00145f8805517aa09140de8c8f042e16dc35c909a8adb0a442b68c11015a14d4252818d022615bc1078c6f06ce015a2b7c00517e201540ed9229190d15b605685352abd13662738000896f12dc5e6856d1042228c2528c8309b22e94a1483f3249e321c98183b7088616fc64985770af2322c3a685e90d3e1a8434a8c8e89b31364000456d80020114273cba509b3034406b8bf11846001463744b79042228c6418049094a48ac2228c8729a60ecc2df8c9307aa1d342f6426184c2129426c4001894a00044128819096e13662d385a118fe322c5e790f5179912de0008825103209867ff803b006e30445e680098312308a000cc7b05261294004883b102e000491481bd190e15ac7ff803f006631fca148ba48003129400080531ffe23ac5d285a7190e50a463f400998f231ec14984e3059613940d982c90a6a14cc25484ab065609e4639830304c2098c004971682c7058c237c383192d058e0d982cb0a6a14cc25484ab09c613940b1800506560b2463d827906c20a4c63983031665058e2ee85a1035a205c8568637059612a427184d717e2058c02a8bd9182248a4647828d052231cca05827f203a1db464b84678d861f2a123c041094e12ac04c95a882c700ec2d080fb059614c42708bf117aa058c647828b192e1a6423a85611849091612e81db190e058e2ce8bd5191e1b0c64b41598596581a06cc4d709b10286340923a800b056449a80cb06ee092419d80c102c60f541e480a10842104caf1847d2bd6596433b86c303360974233971b06b20d6c2af80bd2ae21d24913806f26de547c0e6830102fa0a3447f844f01f61bec044835504d20e5431b8c0b0b6e1dcc122846f096e1aac00280d9048e1fd225bc7af122617c425b84fd13d911be46a8247a1de1eba002c2470bda22fc46084e7107620643f681ad0166001475d42478ada15bc2ce846f104a091c0598001037a3aec75c8263218a07ca123c7ef0fd620fc83f824688df20f4846824784c607cc75e42458f5e245c3fd883311b603645298ab9048e091435584e70bda15b40f9882f10621f6c3f9846e89cf22fc46090ad0fda11be91480010165028606581630792056449a854d06ee139c0cd848328f6157c200966700b6548c0eb846f0d8602841ac95712c7e5514a4e84a52a0d139e06581630792056449a947d0a9a0ddc0ca851b2cb21b642738085080e32448279781216e57542d996cf0f4e1f4a648d4530fa1193e36c849a89cf04b41ad431d885a33da0b1c163063911b68068abc82c70564065837702c611b41ac87d10f9a05f4327446d8196104c0ac837708fe119c36786c32ee1119e12e96250f95058e065841302b224d41bb945302c611fc2af979f06b20d6c12e9637017a0ba42268c4f0ed9058e1bb835906ee066c28e945302b224d40b182eb2ca204b43b684670f0a546c3e781890d9e5792233c17d06ee066c065841328fa15348cb84672356324497d446786ee05f4065841302b2564412e87cf017a19a4ae79636863b0ddc1ad815901960cec6bf817d08ce1584273954b063a1b3c36187bb08da14dc190967320a6026407d8217148a290cad98a3c88db05640be831d0d86032c1bb846d181611cc12b8868863b05641bb87cb05b61e1418e5053a8fa545cb3944e7a8fa065495781590abe24d41bb87c128a60ba4814876d09ce0af40f244e786ee09740be84e706392f962bb85790d29139e66280cb06425e04a8d83cf0312414c81f446782b20ddc0cd84670f9a1474175960c88cf51f41bb8d7f02fa1e1423394052ae1))) (q (ReplayFast.packedGroup 6 0x1da287cc2d90f721c7c8e790f8a3ab111410c51a9868a140c1b490e3217944eeb529004a237140c80d90dea1f30b643dc87410e3e1da41c381cf0591438e2919320a1bb064c74150c58ab2441c644508d84a25672831d0df059a47fa82cd311063d414e33f87750a921904207955910f2240482c4bd78d022f5a265c9f5081e132a828d74122353af60cb96da9d771bb43a34eb989b613742ed4e67ad0e3d02732c7850659391607a81329c870e441c98473019d38f613790dc8d3b18bc34e4d7f89b65d3a67bc5f70b250ade2a282b699631984a5993aa992f1b842e486e48e2b1e0438a87a2905729ec1a68a548bff14742f9882b0bfe59c23b8c39708651c3e3b8870e99271d041644c91a78635e2647c24901aa58aa645c57724f1321e12a8384990705f4195416982d204a44a54c7fa666401263dc5432bb131e6141894b031600749d14c75a1f240e2612c681184931ce29d93b098e3160c8714c6f91aa1ab262cc17d0f0a0634620c207065515b66588e450ada0c147214c25a3ae48ea611c6cd2f051be613886f89823030c9214bfd8aca15a428a87ca97e3150c9898d0a979b31c48064bb1a1de22b4aa04ba784960d0c8ea4ba5a2964bbc07d81429747092c1a391a9247d21a62f386ae83ff080443481ff030214f20b1c16323b62b62599c2f32e510bee17d8c450ed12ba628e82f724012b7628391f722964af41f04adb80b611a45d14a2b8d422e9a513c59f00720e82512c6a1251127e672c8d4101ae364a4f9c6bf0d8a102249ac347149923fe3f7906d11d522762bb8bfc9133023c119483f8e221be21f4c5ad07d213cc309883d8a1e0eda139c2730df120c628784f2855b0ab427947ed9cce364a3ebca27144a13dc27e8a2a8adb391473243139f2e3db41898f1c89cf2ec43ca44d994fe0cfc52c44b7a5f23c02237c64120c6342a1ecc25114810c7618e8cfe86ff168471e864685e31684a1e886285ab0bd4a0d428f85161e84a9e4245860241420d1c3f3249d058e16991db13e5040e159889881d716947ff403d84422eea004c28f06061f5c0d140019882000463a80eb03ae040c608803d0012083a081c0eb000231d40eb800118ea03ac0b18bf10076040c6438c6f21e6205c8568245048f16fcb3741638076040c643859d01d600f40008c7509c2135c0b18c2302be0dfc63790f31042228c1078041048e4abc0d283d527de31645ff82f102b2323c34f82d5275d0dfe0008c7503ae03aa0b1c00118ea03ac01d81d701d6000463a90f302c609160e88c5884270114aea41638206321c2df80eb008a205c856803d094a31bcb378bf10426058c1db42138afe16c4123821282b316742df85ea820703ac00081dd18e903ae075824518de00040ec8c7481d72e9401e8c87020603ac6418159042d0df63a486d90fa1040e6438ba5006643cc41088a30b3a09146378103000231d4641837d191e16e42f585ed0d3e1d2464b837f0fa10df65d2803321e6207c3f4824518de040c0008c7507b22fc40288077184604d41be819a87b3091463786c5020600f427084d708d24ebc24c82f1080e110c10b424599062e9412280d517e109165d2824908de0f6464382450d7a0f54081889c848b2e94124846f07b20912237cba508de035c5e6446f974a03545f8810308de321c1788245093b1af49d74245990e2e9401990f3102e42b40008c75191e0984122446f806643cc06a8bf11042228c40b90ad0b3a2ffc647937918b216fc0cf824f0bd50f6601e80eb02b2084a178c421088a422463f42d58ac2325a130c227173d09160e98c588207320c0818c9682b312941ea83dd18fe110cab941038ac2308a075c4a509b100f664b803d09ce00f412e803d000231d41be8c2280af14d40c7403d98de000463a82f518f2000463a82ed192e14cc02b8c8f007a324c075878d0f4e048c35a87d081d7325c52287cb0f221ad4645403d98f2325c252800118ea00f464382ed146a015c2ce81ad103a200c40b883b184614d429984a909c2135c37d8103148a1cbc3e683310b660a0413e856118fe4fbc6088c73065a00fc56d80eb15b9040e6478c7505da325c3c681230fa21b046414057807a321c2ce8c79000231d41768a35035a208445188cd103a200c40b883b192e1a942dc8c130bd20b6c17981590df60a0413e8c1118e600ec02b80eb81d6291419896990206068c1ec925482b3325c63c84a51926091452287910e0a322c0ac8ae8848b141464b8533093a12943c687a7024605644fc8ae914d62bac093900d242a22941ed82f082b31b3464140578f1a1e844628c8a807b325c0008c750ec600f462c81dd05da2e940198057191e089c5cf8825103243ca02bc6bb0f961f443c68122807b00040e98c748003000462c846f007a098440e884b184631bc0ac805717e1056606a81d51749015e63c8c6f06ce01942e781c903aa0a345d282d501ae04f42b68bcc807b11bc6378c7906ce321c2ce81ad103220dc01e8c8b04221a9c51a8253192e015c5f88c2319060dec63d91ab0456323a02bc22918460dec63d403d80ae00f46114057894a00fc01b8c7f179e2f3201ec7ed174a11bc6378c870b3a06b441088a3119a09140008c590fda2e9402f846f18de31e4643859d035a207c3f98367034a0b2c25384a5095631fc01e8bcd041e015c64b807f02aa) (q (ReplayFast.packedGroup 6 0x4d841728a991d060ddcb788fa30a1e45f41c142e1ae2e0dbc4158f9706ba2a945608a7b234e244c8588f9719c2338c1708377147e1e64b7d81852e391e6631b86610f322b0a170c2e1194915ae11c8f1c8707564455b436f8ad643741c1908306de206c8998bc691f70cecbb8481ba2662eaa1b7c56b21ba0e0c841978306de5d044f68a7d21962b121b7c36f09b25cca1b7c81b05a6142439991ad04a25be41b788fb14e6215c37d956b21de1e8c53b87732535206e4ef834121f6206cacd541b9552506c55d51a9a35229e2bc3c35914920d047cb578394e20d64525834d1f2d2eae1ab8a5f17563e5abb8d59b10ba236c31b82510d590e0eb8b8e8310560e0cbb7cabf049e2952babc21b043e088425b574f8c524476a7c911d040943768b190dd2dc12b7e3388adf1f595d1e4f289e9072e278ab82ca9f072e2af2b74c59d2dd1323624a8fa28ad732342b58f492e665d04128856b1e925cccb8297408f3315243cc52a981ae359a582ca850c822a422b5cb051f5a19c4a73820d2a423c746d7808f1dae00dc1ac972906aa3e5c1468faf046e187c0f8882f20da1f6c7ff856b0b3a06e47d381cf1e012c1658297412e652c161ac8f9725522c1454852a98c822a149548a4eae832a34b9dc34114f95cce1ac8f96ae530d645f78f96991b3234b8bc1971d053236b7097171d0632347a48abf2e665ca46d7573381a6035c7d18dff1ace126c9d783ff1f5e1a947d357298ce2338467180b5030a428ca8785a90a7a3e9c3528faf298a3e8ab8ec21119424346a7c90d0ae2f3eb4b86cac3157e19045524c8d84923232b7dcdaf042a3d2406980d71bfe4dbc6b34adf95be2912841c19b1d052bae841803c95bf2bac3208adeadc30d64b7d54b5950247cc537526d8c621e2a32dc7330eea196a441c40f0cfe1162409c0750a0e47dc8a5926c88b3204c44189132dc21162921c04125b12c7e33f8b1e9ef30d3c9744c8d90560e0a1bac3751ef10e26646838886eb490c1ba94b49ef339b47bf837b1ef145663e39158adf720ac7cb4d7180ea35c2b79c6810cfe2c22a83c24f2a0d490e9218f96acfb40fcb3e56f18f86595a936d26d22a95bbe1a6920eaddb245c46d9352a7171a2c061938aac7b1f0cb1e56e584b21f0c1c356db8186344267dc25919f55b3e12b81e2896f3ebc25b8dfe8eab1cd41678754ad7b09a48f050c5859e43121f6c3ed0c255ae639a82cf0fc94b4e37d80fb25a55a961258a5aad4752a412b81f5042123ee47d8752ad0f3f0c7db85611d1159f69ba832aacf30d1453547e386d21f8c8db52878d424a1aae0c6632b8158c62e196e4a98b14c4b7d415d82b60572866ce4321990b5639182d49457165c51553c1806623aa513c42d144d1be63c386f890cb006c432522b809248aa2d1c4850b45410e2959042a4e31414938409b816a026a985c4ad26154e061ea96a2a5db5314b1852ad85da4bb21cdc2f5073545961a3973289d713ac8b251eb82fa4f020aec15d255936361289746944b16e45124d259a4a363406a91eaa51b09449c047438e8a13b43a1928cace3060420b9166accf034c6985659949e030c55053a394b2030c55952019ea6034c7014cf78d1e07dc9d1432f865e078c3018cf6a27b0e441c99200848744f491741b38366090ab1fc3a708a558ce09881c1058d5896877903914b5588e1a38a56ac1b1a045804bc786ae2f1c7cb50638ebe40a2592c25104962c925c9c34520c52cbe5c98b2eabcb1ed4b8655e38df64502ae7c347241d56a681c881b224d2c161a38b04a41f1a2c9079430ab471d04b19559d894a56e4851559988ea033aa0ac6572829116e27c845aa9671984aaa8257296556461cb8f9caac70b6cab14bc98a762f225d6c1f703ea164c01687451759561e3948284ab03092c59555458e7e1cf4a545531868e29525cec347173954a612b933aaa37182c62855178c161464628468985d24cb2342c6850d1222f2a83c6811ecd45463b991509ebf12bc7af483f8f0a1cf4138883ea35329cc1cb8a749e2b0b348d44f139e2a15847894c6f8cfe43a463751e1850a478414154e388fe464a91cd2390d612c161a08b04a98b06940ef5481af020cb2a32c13111ca43c4acc5207a40e12d2a24c1c303c14aa634083470eea4aa2a1ec681068e4aa2626c6671899506e1cb8a9ca81715dc30194d686cb3e5c1b28f7e9667045c599540588fe484a420c2571081472e8e58e628d2f160c34b53818496295a944c6fb251104ee09d91548d2f162434b4c1da5fa29325d3d2e52ada193480e48418cba180c37245998f1a258409141b5849614241698343024e1cd43f3836d174e1f9442b885b108622cc8a582a128ca4e140da859910823072885c68b270121068858840a7df0d143f35381a7024a029e1c68301865cea265c77f09954eee2a0850127794e8e20c8634858b1d0c162533b8c1a535a999ceb1041a365a556d16d155905b6095816ca64322b48055313a8f248ea8b6c7330c821dd42a4916c971f1a9c74d4b1da6262e3c3408b1ca6271a2c33f8b24a5bb14dc29c8328a57b183c6305095ae3a1a2c061909487070e0c7a483771f2d0e0e1bd8382a18b1404862528985d61d04b38508da11a155a93cc53708994956a629708a4870e0473c438387063d0a411c8230539480623d80cea3ff030c6f751dbaede) (ReplayFast.packedGroup 6 0xf9c1d08faf0d8a4dc424b8dff11723c042ea8e83030a233c34a41639f46153c91a849b09263ec434f86c508aa40647d785430f1e16e41d090170bd213fc11b874b22e1056e7ce838d1f4616846b380330a9e06bc40b881f10421fa4451815b09360f54a758263002602e40238e2306e63e9c1d08faf26e241946ff81631e390e863508be886e7073c0ec8f011efe014c01842639f3a3e8c2a78d670b4206bc41088a302b6126c1ea94eb103e1fa440b838d00663e8ca6a8f1d201a22c43ff854f09360f5412480ad01be058e02887d500ee03f4131415b8d3e1b5c3628fa71f5e0f745f4406d80da056c7ce84d91b5e359c1b983a11dae36bc0b18d6686e7056c7ce806d06e613661f98fa286e73eb40ad8f9d1b5e01b46b383a11dae359c1ea816f0a9e3e8c1f88fa701a237fc9b88faf0d4250ea0adc15b1b5e01b41ea816f0a9e3b5c2d384d91f5a0dcc7a48fa307fe3e9c81e88211146034c3cccbff1bfe3ebc374c6b7275d0dce6d7806d02b613647d68ed702de153c6708ce31f461b441b98f1d0b8e3ebc0d78817215a41fc346d6ab039a3c022e3d371039a37fc780856b9172205c0d7437384120dcca90408d8072023226cced70b4e00e41ea932f144d056e6d78d6702b60e8606b8f4882b7359c6d7806d07aa3b5c0ad8fad02c7058c7d14373a54a22ea0b1c22b02de153c0b18fa72782205c83f80d11bfe4dc48558e831f5e3c74002861f1f2e08dc0f841638da205bc2a785a918ca3c7406884971bfe11a40e7837282b73b5c216908880db36bc0368f4902b6058c7ce924f008a44d406992af1bfd058e26c81631b5e056c0368f490566205c40f907f0fe63e8c35b8faf01a637fc2b580af007a0e822b5c03907b7034c6ff80b3011e0e869b78f1c85673b5c2d380391ffd058e26c8daf00da05bc76b8fad085a3d2434f8fa30a9e124c0698dff08d2423c7d7415b80da3d249548dae80db1364159806c811b41dc1d0406d89b21a7c046816f0a9e3eb47d186c509263ebc30b8ed702b63e740229743246a4abc959825704b6075c0368a351efe4cb40b1415bad2236ba076c15f02b60642046cdaf09b215ac34f816f0a9e3e8c36b86c51f5e023422a8492811b185c7d385b90b2e359c0b78cdf1dae38a4a1f977f2876205c40f88210a82109ca1284ff07b6228445188a511521a342f487330eea1efc408881501da0234400422b811e022c1158f1c89b305bc2a7849b1f4512de2d892d086e73ebc44c8f0086df3ebc56d8dfe86cb0a4c91442b181aa37fa131ce2303123a0a118c0d71b5d05be0b782b10462098a15fc0991bfd08c611882bf06ca0dbc51a4365857e08c41b942bf857e3a0c0cb84d90dd10afe1188f491d060afc1b282db096d0afe18082bf0cba171c78e8f4923023b5c10792d11f3a4e1c40b907f220637fc26c80ca8b8f338467184d920b10afe1af821106320d6c16d82be8463095c12d8a3504ae3a0c11891c51f2d08c612b830119c2338c00296f71bfe3c74118856b9f5a0ace3688fa28463024c51796b7046220bc780906d039e07347d38ed71ace165ca20426382de098c159836f832e4152159c2631e920acc9468f48857f5c8c14142b39496093c546426382de5c5c159880d056205bcb8b85c71d061e6412e836f04c50ace158816f2e2e09742e3817d1d0615ac1ea85132ad6158c34c80cb1f5e37fc1318ce119c6416478e81bf1dae20bc83687db035e2f647ce8f0107ce0acc15f82bd290115ae3cc8f97126a0dbe146836f2ac641a49a187e10ad51e66b8b825d22c61e6242cc46109e515ae0e781cd0ad51e66646800500da37fc146836f02fa5a849a1808703121e62036c28d009e04c40e083d11e0201b40ed8fa72b4a3b5a2e3c4b70b8d2036ab586e981960e0c6ff45c786b63e5c52f834f149512de1af835b173a3e5a131c28d02fa0c0413491251eda0ca410482071f5a3b5c6d7952d0b4200dc7ff8817103e20ec87e8263144e1ba47ce87e11f610dd61ea849286e72b947a4436f83ae07640e58d671dae3e9c780859d0b7e5baa1b5c0d11b5d01662e38059037508ae8558dfe82df0ac40b7836e844701040c7416f82de3d241118a5504962a2a111c16f1d9a29547a4836b1f2e08a4111822b096d0dae52a8f492eae3c74534833b06323a0c0c9837306ea27ac1688ac126760a0c30685f3023a146496c416f8492096c74188fb000a2dec6ff833b210605f46708ce3154a2954545836b10b242c44068ac30f0a59acba4816f0d723c7411c8fae901b15245d1880d25122b025bdc35b11f52ca62348ca6963f00147414adf8b425baa1b7c2b115be0dbc7a48b2916f6093c586436f95be23ec741800506de37fa47dcf972a622a2a1b7cadf11f62afc52a8a8b06de3eb4b35970c95bf2b7cbb78f4895bf095447dcce119c64a9456f481b8e4642da3ccd7971b5d15aeb4b8fa686df23ec104856a85c31a0458f42b186de0b8474196e105625ca226cc4871f450ac68b191812f060d647cb8fa3090e032c3cc8dff0e8240dc26c82d31efe0ac4780823b2f0d1e66a3080cb1bfe40dc6708ce327460b4c7bf87990186293403a8fa31ace157447a81d7010e3d2402080d31b5d1e660658dff206e294454a824b00ea3d240eb8d6687072a1c0618a4a85cb049c16691d306d10b861b782e10f8a2a944158f9706ba)))) (q (q (ReplayFast.packedGroup 6 0x25478080cd1b5e172435f8fad084200dcb73881f0fe604040598f1d0116329c6ff815b88d23e8a066c0cd1f59056601f815a819b3b5c0748f1d0b4205646ff88b9102e38a4066415981d23c7476b81d91efe0564a918d6682b3510440b90ad00a63a0c0028f97045e0a4c0db40e98c5e039a04dc03717a9025e76b809700d610840ac8fa70b3a03a478e809b1b5e0526080939f287103a676b815901d2025c76b8fa700d6108460b81491b5e022401b816391fe02ca0acced7012e016403581591e3a3ebc0ed81cf1ace3c04b648899173e36bc4128449103206bc7ce415980b2076c0ac415ba0da565a0acc09700b242ac6ff8d6706d6025c04d806a81d3025c7d7805900d6108410682091b5e3c74115861f02021fbc3f5906d20fe07c4b6481cf207a3e9a04bcfad012e3e9c7d7806b084228ac465906d118e41fc85680591dae4f046b380e90d1a3c72080c03720e903a603584211456232c8368ed72782359c46188c7215a1a840d380e91e020564b73900117b206bc1ea8daf007637fc7ce809d1c46016c1c78107256503a676b93c11ace073402c40e7840e494204bc0591f5a025c066c1db1acd025e76b85a11f5e025c04a8f00812f0164a208817215a2e7c5ec823d1bfe2c7c7cb4095839e016602c8fa280db023c57580b280b3016403584471b5e110c7ce803900da3d2421082b3103e1fcc1ed40599f463eb47a48ed700d6108402c8daf043200dc04a8f01012e3e9c353903d287e207c30b861d0fe63ebc78e80b30112419204ac0371e921684036806b0842400440b882120fe2334a1a8094812f0754036409581a65ac41b78f1c80b33eb47a48ed70b4201b4035842119be01042228f9d007e01647d386a7200242248288817103a20841ea90ad100623344518a2b286e192c3238faf0bd2151c30e86190c363c74a9d8adb1202242c6ff88151126091c8da8f0101d2040402f8135010d016676b803f1f5a3d242d08cdf0bba075478090012112414440b882109f242b483f88cd2d623ebc04b8f1d04362fac02c81dd000e02547bf409780de337c04e8adb1bfe089402a966f00b206dc2e283e310de225414d82991f2e59747b640958c3a167c40b881f104242b483f90fd119a06dc5f588af074a192414b8295012a025c2a3877910d901b66b38f4900d601b4118809b888e3e8a036cd671e9208c47d1806b08423d247d68ed70b42359c019900110422334b588faf102e41fc036809b1bfe3a9c18a8f1c81373d2493b93791e3a3c0410d8a2e80db02f4035c16f00da039c76b8fa302b608340358041017e02646ff94d51e3a153c6708ce30da2058c04d94d11f4e503c7ce81cd007e3c042df96e90199056e035815b1f45087e01e80031ffd056e76b8f49008218dc056854f056252fc05f8f1d011202640ad8dff1f5e087c35b92db093619c4a0783d504c50ac62a78637015a082c78e815b1f5e1adc9d7849b1bfe0f541f9821f0126098e7ce938729d6422440b853f201a41fc45381f110f6188421a415b82b63e9c2ce826307aa0fcc5ff8f9d118220649c342638442056c7d386a509265d4422a8f9d202e21549c3415b8d925dca04dc20d0da2026c05f406b9f463b5c0ad820d0a9e1b4424b889d213601aa11bd41327d501ae6b394d100d63e9c10682370b5e503c7d887a31f3a14dca4a8099017e011c71196ad10d65dea11bc20d19c2338c11b866e80d708346708ce300d608de85081851d05056e7d18d671e923b5c2a7815b1f4e08dc1ea93c10b3a208445180d50f3108de76b859d1e92126c35b8faf096e3e74b4b8bff118220640d7415b9dae3d249158f9d0b4e153c364849b07aa18dc056944129d6422440b853f201a41fc45380d510f637fc21a86e908223ebc01e8c171e39039e036816f02b6039c76b8fad0a9e3e8c02094d51e3a168430e81631f4e08dc1ea83f31f3a171c0d78faf1042228c1d0423782c63e9c24d86c51f5e16e402094d51e3a073412b8f01017e439415f41638dae5dca073cfad1e923b5c0ad806d02de058c7d183d50b42337c1f983ff1f3a3e9c01f81af29d61a9c40e882109ee403440188cd1146229445485eb0bde22cc2b885bb0b7a191444a8c3926ba04e4073810082c73e8c7d68f491dae01042a7849b0926115411b81631bfe098ca5f926b1e3a5d0c640821f1f3a2b445668397159d098e2a7849b09263eb40208f491dae115411b86dd0d1e118c0b18ca104c63e74ba192d905da420a131cdff1f4e3d2476b81af102e42b41238f0103a205f46708ce31d060624a52853c846f1a7ca0c86bd1f3a3ebc0d78617102e2284b1881d51e01058e9f1849a82b7359c7d6806d02de3b5c2d0815b1e9238a441088a302c60f5406a8dff046e3e9c3538bff02b23ebc78093791f4508de7d180d51bfe02642a7849d1f5e38a406a8dff102e42b4130906b1e01058e6b3816f00da056c2a78fa302c63d2424d849327c20ac20b1c16f00da3b5c7a48fad1c523e8c40b90ad0a9e5d747ce816329d612b424d869f0d7a3ebc130977f1e021e3430681d31d06062497041639dae3eb47d1806d2eba3e747148821119a207440185a102de153c24d869f0d7a3ebc30b8647072e00cc03a8e8303120414711415b9f5a3b5c2d08d670a9e33847d18e2902b6205c410922b0092228446688a31f4e535478e816307aa) (q (ReplayFast.packedGroup 6 0x45417c80bd28654dae54f8ac714b653cc56450d1a1a20812934c2bf041d43c603e94c884ef40fc878802d065209dcb3e416d80f205b25cac3cf20552b9e1c88393019e3314a924a25851603cc14248118e6a22a49348ae687af140c90f88a521de4a0439988a91166229c85885f10a861dd424f91990e0a2e548f7935d060e1e543a78139291e20441eb8a24974b2e9448a5357891658fa9a6c2ed26994cfe39f85192c5d479e17691e6a6771a049a991d725414cbe1a78a54a65b2f9423d438987120e12985c35d07094bfe8198a98a5eb1ccc38295b5247d47462a091d0a5b7150429f8aa2a5a3195480a91472c9512ee33480bd2cc256140c884bb23f14ad65e88aa6a55702e40889432a5531ccc9dd529b94f629fcbc48a788bb304542ec929a971b2f445c652a5828a2a5a94dd36b20693dc6456967a9ebf4ff47b84e1f9eaa3d7c70f469389f61a4a8eac44323a903c607884f2a53338543508e12a52f13f425a528995822b0c9068ab69b8f370c3c88dc68c5b564c454862d14cd49fea6389dca4ef009c00d8013004649c2939d78514b134ee69d8d490f223512938d5bf2979490e2a787c9248549465d188a8a48729fc51995fd24ad482e40988a8a40f121454e4c6d94fe36f45364ae998da1c7c574873d281948164ef89db269627b28edca59077e2aca4fec48513f923b614588ed042147663d792e90d02291a8e9c2d92d794706021828aa35b27b44ee903913b527f63e189fd0c16476a8cac1a923c1462e4ee978513b545f63df8a2e8e0f0e743839600a2df1c249394b338a22046c59993f2822f045c145516b8e460a2a8afc68125411ece340938e88bb030c345900d114a2204877845d0a4e1eca1dfc0c3077d455e0d48284a26b1ef4a70512b8d423d72885c1a90afe1644397828487030e04afd43bf8d160efa860d3530d02093c2f085df218249fa3d9c73b069e1eca881c2f50e3e0a14a0686f50771439617a828aa1bb08b406d42c584da0b12865c5790cba3282342c7030dfa1a1285cc0fb2921425ea059012a12b0f5415f508f8df64d02573c8a911660b445735083808a5d524b0c9612965411e2719046834753f40d148bb85a222ea3a5c4ab0e950e862cb83a0a10304c4ae64cf78f1233da83bc52b298941d612d8a34975b069c5d64c79a31a31e2832c0252ce105a657c8168a0ab0bd4a9445ff8f6a17fa823c4d7253100261b08008a033108498550178186442a7cfc6f9188a1db278ec66926ed3b361278ecc9e0318446304ecd8d5e1ab42ee863703d2584c10c4ea7a6962b2a597cbd7165d38a656e88a888bf1a2c22f4dbda2de47ca6d0d0ef1ef1363eb638a4299c717543714cdf8f865c2a5d8c9011762242a5dbc341176d240e34589032861329ea1e8a2e88db1304456846c994b495c5624c8d80ea455a31ec2f50e4618f2632c33d067e2bd25f4c54317d12fae389929697d358a49e34bc780fe01325d5cac714de557454f4ba380ea22cc8fb914b24e2457a5bdc1d70edd2c7e1278b0a8dcb2444ab986e495d7177437d908095cb1bec15b4adbacce348a568c50722552b3e0698e10959b093c341845e94571ccc84a4a2780ea35e247fc061195123ee8f98a6a906b151c41a48f380ba018482348678a120b4cad0978d1216134c433465b8a9646ec99f83eb209d0b0e24f854705861c14418880d0cb604e4480890b112a224c9d348cf8a0a4702465c77f2ddd05162f38075028a45aa463c075153922ee39a920a915f0bac90248a1a5be27a244ec07504ba355a437ca5d21f629b2156c2af055921b616985e700ea5d12435c73b255648ba42ad0fb1073462c8db48358a922a8a418c4fb0e0a151c9034829a5be29e2406c5472a75200623c84db0ac90b0e2a3870509f60b0a3f5ce0f01a236f23cccda101a237a23c7c0b5206a06249e54647a5fe441415f420b8416191a3a5c1790a791ba6b0391288d1b3e7c6b183dd1f3119c61c883932b31192e00d93568c9311949884647813a4652129c19b0321088605b810725e9087e1108253107220d4836907f043d17162e28d3a8bdf1af42f7462b89e257ca053c0a70d35188603a8d3a8437086c729461d845e00147ca461b87aa126a30ccf95000a39fa2f7c5c91651171e45c88171c5117166c780d11ba116f6351822a8b7701744794571844a425c12344d9a5721e9225bd70728b61a6a24ec62b0d2912562528830892718bc8ec408d885a023222ac5c9043910462e485d125310f6e432963704090e9618f92a686e75654035436fa8be18bca7c975e862b07842ea94d68437086c6e842c78312552215fd24303d10ace1f883b685630ba495a429b9052067a14cc8e5058d0a5ea7184db27f1098e0638263217109962a68465063e21d2131c063018d08c683f96aa8457098411390968437035469d41ff87aa1252066c2271891025e1ea83b4812b4efc5ff406b830a14f202cced71f46025404b805900d610846708ce30886111c7ce8daf019a3c740b7c101273e06ba066c6230d72082445d81ff0f0a2f9433640959dae01ac02c80971f5a02547d380cd1b5e00dc21096e7103e1fcc059808b1bfe056c7d140cd819a3b5a0adc6c52e3103360668d67039a3c042df80e91e3a18748728dff00b6056c9e240cd88424f0440f90fd04ca3e742228fa2812b3b5c0358059012e) (ReplayFast.packedGroup 6 0x2f4af048c9955a0bbc2a180bd11921de44fe9254955b02f43a4810906a250049bb86630f9128b64ef8a73174629f2514d34122a927f6280921f114e42c42f885430e0a0e261c491b491931404177921f114e17c42a181930e920bb44ef8a790e0a4a5c9bb80fb2a790e26258879501f60e5431b960885df0424176835f11920bbc1c48ac3171a09648b489fd114a402c55549fda1de527a1c4c2ef11920424176835f071227f45148259071645a44158a7b0e6648fc48989150be222cc51689eb0a122a6452a8aa511964f4ca3190cb155e2adc1da8121051612fc0c581910df6136c29c874f2a4a1774a918c60945b04244fe82ed06be23241778a2904b245a4415923f122617c41c482e315322a949e98ab694532f445c4438985de232408482ed0e920d7c1c4833b06a24ad412c838b15ce27f44b48a55154a152480b802f21962abc24283c90b461d0c50f8121209e04c4a434a1f8e9232bc92e8637194127f63a4954307110bbe05e82ef13ab0964331821891931a7c177c7490f925472084c10905de1f1453682ef14de0424176936d05de29ac4fe80fb111a0484533489585da093c12a8f3e881719041a7824f0d021cec98942ef881604243e28ac905de102c176810926da065c39a82d1112a2b1c5d58a9f11de051487780fb231a52d244ac735032e47949938aab156a296c3ecc34f27150bbe2058109032e516c17687c505de27544eb8a2d2556145c0b681070fb10bbe2058109032e516c176936d158e25ec4bf89f12556145c177971f15565a740378abd112a2a7c84c910d01f6176637d957e881704242ec82ed26da1f140cb8a2911921dd42058aa914fe2a74562854923e61904489887b0be242c43ca86fb259a1dc455d440b8e760bb49b687c5032e4f6c0568aa9158a102c52c48c99452042446482ed032e2ab48c68a1e955b0b4439a82ed26da03ec9d08121254a2ae2514c1090bb20bb49b687c5032e4c9c5148aa9158a2acc8fe8a58945304240cb932711921764176936d05a228a407d93a102422a8c5568ab894530bb408488c9032e4c9c50f82d105da4db40cb918d0d3203ec9d08121163a39d250fd48d0315232608487c51192287c4f747718ee25db49314a1f82120bb49b688c913da287c07d888d024227a250fc10913fb065c0c58179231a0bb44a548c9822604248f59110912b0bb49558197264e40cc06781130fb34444b0390348bb3065cb83813885df02f4adb413985da095498540a1849e0282084c2ef14de0bbc534854305de04e43a482ed0eea04242818555114a43bc2ec8a6b0f865b9419d91bd0f5e1cc426787390e6e441452385030aaa22a48fb868712922514530807507c635d41f045d98bb2291a355c0ff01fa1f622ecc5430a06155445588db1152452c45290ef2276093c34083bf24764a8452e8a6514c6134c05e96372bde03ec8aa8a60821304244ee42ef85de2b0c4fe81390bb204d417696e50f860964a94860d267e3184942889524d2192c93e88c90505176609c84c113fa04d417782ed197a4cbc39d877514aa25a455f85d9156e093c34080bd0a8e4a8448989172162236c12a9377041e18dc33386570f2a1aac8a383db0df6177408e83b9255927f6177813905da27f467d819313d527f617789fd027204249978a05143e28a422e92e893fb02f4adb89ea8bb31dd452a8abf154a476422ec24f18490be686a85d92b050bbe17c82ef02722b6c52d84c1157a09644bf897b05da117455a8cdf26fe27f437d8aab20622a7a56dcac7200a589445242f985de04e417689f1032633ec5638adb296a2464456900d05f22af256dc1930e765a6cb838abd25b6296c27b908e85df04e439d90970a06049c56d96df06760d3c90f88a7115217c48a593990a0604d426085432316227c1768cbd14a6293ca0091e1070209bc1778a4ca31758dc07d814122aa01bc780cf011499425e39d87750a86130408489e924fe4dea847c681069e4e3a56dc2ed15b5102e1a7840a990f176486a4adba7ea5b92205c24f0c8251e40504381856e423c97e42ef84aa0bb428c861103c20e04a6b92850816175c04181332f0249c2084c2ed03264aacadb96cb05de042467d80b5025632f4016489f85da321a44ac01d002a021c9ac462daaf2110656d80d501ae361a09cc1391582425c09c8ac913de140c9398a6c82731104534844102720bb43168ac3265e48fc48a812125dd18b6220909713d51106280813905da0d7c220862d14de1ccc3ba96df243e229445388a921de42c445992a1273204842a1894512921404180963714c60a2c37d8d770f2a1d3c19986170c8616e442888b70506097c250462da12e2772220c139112a18b49f38a9f0a1a110489f93e5155522562809097231518b6280889e827304e4560813914d204e484b89eb05a24cbc94443d78c6e4dda09cc139212e1f5c5369273159104e684b87d706be4e1c9b88a6f14ce25244a28733237a1dd42a1921f0c5a127c61c91ef0e0a466445288a702720024877889521620f5c25092810f2a0ccc2e0859f0c2e4c929b8c2ed113e4dc455e489fa43e22a4459914b113d4e1e84b87d72317462c4f8438985da0e229b8d00d10230954408489f913e530c251509783264aacadb82ef017a425c66b949aa12f0954089819305da0e2c84b87c889cf190427393ea85f3))) (q (ReplayFast.packedGroup 6 0x518c0ae9169070a0cec017923f122617c41bd9327061a2a9c54d93d32a062ae2186c3a50a92190492e86fb0e0a4b3453c830d14a50e9652794f315250dee065869906f6295c553901715610dee1bd916d14ee0c34528437b949e2a84127868123fd057612a815c85df0e5c593415d8012065c176838b0212518c8d7936d197a516c3e2854b017a4794ac2959f086e14d429c812111ca57b497d855b2a4e4ab2017ca5914fe2aa41868ac4801300bc4bf897b00122b24880815d0f86190a0aec02f1586002456482ef150225ec4bf910113e22b1c89d8a5a805f0574017800915821f0c4b589692202190a0aec2ed005e057467d87c30326190a0aec15d0a8604240048a5915521dd41bd89ef0a06400c45288a7115243bc2f890b122960424176802f00121dd44ba8971051a0d7c1d28a7f069a27dc3d784d30e721cdc34383d700de4af446343d7828e050416b80fb108e0a2c44d86fb29550e964bb897323a607ec55d437b83260b8c610811322ee2be455d833b00de13d428d900d22e22a74a0d92c31151057601780bd13a900be1eb8647005e0bbc53d8abf154a0c3452a402f84aa0f5c55f864709822adc2a3815d09fa2954127868105de29ec9a589130be2245c46d86e9005e02f425c837b196a541c34c8c710826083c93683a48dd302f40c880fb09660e54933966089732afc52a8681049e20ac01780bd19463d446389377041e49b4ba743d782ba140c2a181090c8e1d041768cbd07ae155445288a721de17c485884b914ae2a9c3ba83bf156213041778ab914fa0d343d7867704aa47841c08a9b07920ee430892b704fe1ba463088ed03f2547cb4a44b98a06150c2aa88a7216217c408482ed09821c1c5278a530eea19043ca86fb09720e04526470785de140c2a185551156236c89d80a114e90f5e0ae85030a86191c2aa88a5114e22a487790b123ee452c26082ef07ae295c55c877514fa0efc1a689f715621ebc26984cf0cee57ac54d807522aa0f8407d8395095e567ca1088e72be90f5e323815d05de130428185430aaa229c858800902120a341af83d71492294c3ba916f0f920cec12a87068f931dd449e89410a06150c2aa88a92296229487796df0f5e5e6426987390e6e19dc33c8a51112e57ac4248a4d05ae45ea383c10909820f5c52982ef0a06150c2aa88a70be202f465e813505da1c1c9bb91e1041e195c13682050c964bb2383c4c114a624fc28185430aaa229c2f880bd0e820bb41ea8f01010642441dc907b04fe47821ebc5030a86155445588db017a093c34083d682bb191c0ae896912d644044f5415d8c8e05740848cbd0e0e5944880470793da27944ed86810142235446f90ef115a4a8426393ea8dd7293c60e8a5282bb04240ae89ed13b61a0412780bd2c9e22ac46d83d787ae1ab2323c00902122b04562864713de1f2452c913b14fe09549a64647958a2b040c982e31576296480688a521de1f249a591e714fd190e084936104b21d04176860d19be5dd495681e10c8e1c4c9bb8019038652a22d1c0b90312571a22ec0b92a7d0c9e03a8d6c861b11749a5415d8e82064c88c832702ba5612177c10905da0d441608109246e0bb41a8817d2dca43b48928cbd02625a84b6e400980122b0c00482ef032604244bd897f13e21ccc1868aab2006229487785a3157a07eca5145a380120424177819313e20c345559003114e17c445290ef0a821ccc28091d329450c360048733084202f418685a30cc64dfc9ab8ab5153e4a5452d45a392f225f42808ac70ab222944558a5b21de236c860430d80121ccc3a48abd201a229418690ef2945002608488c900120bbc321819313d61c1caf886fb0dd6096453d8aa50a921ccc28482ed14aa20ac4fb901724ba2454557863711661d3c2ee93771942168c15f47078e922a942a482ed195e1bac12c8ab70e9220ac50f95b329b24d02375caa50a920d7c95a864110564972321c109001248dc4b5896905da0d440be9069224a5a84a60400985de064c08482ed06be14042a1921f114e22a485888b300121de432186eb024257c4b0386fb0f2a18dc3208bd104b21ccc3df874f0bba042491b82ed12864ddc9428bf28dd7190c00487790a02487c453854324ae1efc5158a528c87002446485430f7e293a004c2ef032623244fe8501243e22a445988a72162229487785430e920424176835f14ea490c3ba873325021a7c12c80092be21bec3cb87950e9e0ccc31b86430bba16e442888c326ee42542f540098a02487c45290ef2502495c399877512a2253445488b3114e42c42f888ad0a861d2453c929b0e0a1c1c61c91990f2a1d3c00483330c7616e43759324945742c4a478307101927f608482ed06a205f4160923720d24d0c89296a101f604840fa8c3912ce52c2464c2ef032602f446489fd2bc204849e789eb14f62a64516937f155e28ac52a4a2d957e2e8c2f38a5511b24d4a4fec8c9017a0bbc0c987490fae2adc3ba838912260c34415923e861b042491b82ed06a205f489282692d4207dc0fa83290f0e27f412c830d2bda424a4fec10906a205f413483290f0e44940fa81f72d4248dc05e82ed0f9232f49a6909304124ae414283a926050e2638285470be242c41c448c9817a14042a1921f114a22a487788c913fa27541778193240a4a7c51687bf149a2e8c52b49fd9192) (q (ReplayFast.packedGroup 6 0xe1483a8a40833328fc12e8a35032e463425c852d07b22b841ea87c5024628cc25d954703325ddc518834b25e912ee51f825d146a065c8c68123097214b41ec8ae107aa1f1425d9777029a4bd225dca3f04ba28d40cb8ae113b201d40c884b9097614b41ea8ebd0f8e51749359793147112e651f825d146a1f1452143d9947e097451a819715c21f1427c85050a0e28f425c89fa84bb28fc09187750dd20f640ca91f5148609743108a3302fa1c1c3e0979f230249ac51b818f28c203ec51896f524f6437a383ca41147e0f648fa86e91486130451e84fd0246151c3ba8251172628c416f8621146609a45178989122617c48f04621947e0f643748a4323ea048c3ba8331217a28c4a308ca71481097628a91f5024609743e0924d090e460451d8a37077a141c03a8bbd10d6595c518425da3ea048c3ba8a4104a22e4c5188a4104a247d41af825d0c42158444e8a370c22586a310cd5900ea4ce451b43d9947e1ba41ec862102460cc45708a43108e28cc28a93db231a4d8c05680fb147a151c4ec850700ea094407193ef0fee1ffc51885f111c21d0416f8707096918861ec8a3f15c20f5409187750dd2152c426818b032214d44ec8a430a2a42f43108a3100822124043484d87b228fc57083d502461dd4374854b13b2290c28a90bd18521884518927d10931d0447a43d9947e21241ec8a2e9093048c1988113222205f451943d9868e28fc374835f235e0d6c521902304ba0f647a148479486408c52046e98dd20b4c51f81230a5a471490646e9947e1ba4abe89d88dd328fc519812306820cc4374429b853617aa415c2eb0226130451e828b0df61c7cac78a44902301d407d8cf901c51f262f891d28f7338643c88e148f670bd47cf47078df61e4491c46eb8a064edc09382cd1e2a59b48f9836d028e0cdc42782608dd3048c8cd852c8c8f140c94990ce8a430d1c1df85230a42304426792ca8c8701d471494228b3f0cc4b5f452d947a12ee25d84b999ae24dc0ca8115190e12e40c844bb897628d4091852d13b112ee25d819715c112ee25d89d9024629042cf850b02461f1c8ac85631472121c51d9017145d167e51a852d85a6521451744bb8246179c399933b145d12e6aa486752d3e46ea1bbc24906ee32fa1ebc0bd2c290e960d39374870f5a147f5437b9eb244ac7ad43778d4a3f921a8c1c329e90d3e20a844e861b144408c957485f71dd46bb42f984fe58ca168c5430eea2ec43ca4181830207d47324259a60219fc46a86a884ab005401580f305310576a0a8218821331cca10408d9bee37cc1488de4805f167c0464009801204243dc802f05da057412a83770e3e43e41864255821200243dc82ed070e095438f96d91a0e4b948ab8cbd0caa0bea12ac15d06b9064e299852d271a47ea0aec009109a04260178197021104e68fd93d6821304e45608139005e064c004810902ba09649a28a7f13de296489d8ac482bb04e40178193001204249a289ef14b225dc4b98a7f22762b143de86610cb231dc9d5917923f61becae08abb25b6325c5549031240e476a09cc00902120bb412a815d268a20ac53d91a714aa245c3fd88db027232c455f415d84aa00240849345196200241a7934505da522491b850104aa0d7c65e92b50ab2229445388b1115643bc2f887ff11b61ccc09c8a49127e294c527877f13ea0e043d58a51149a19dc1e4815d017202d4168415d84aa4ddc107939d0caa40ac10241398d023b32084c2f902ba042400489dd14d20bb4523813914d6401434088b111561ffc46d82551d990c368b0940c82bb057417cc197005d0576004815d02720c345628ac114b2140c17c430d801204e40ae82ed061a295455f932f174a40e21a7c0bd1e390c360ae82ed0a1220442ac42f998ea15620aec109001227bc4f5850102ba04e63de813882bb406c8d6413985da52bcba4835c8213064c017c009005e1ee4a8e402f85da002409c8109005e2b02084c00902720bb489a8109005e2afa084c00905da00bc004813928b625ac4b4815d0212295441594f31532095491b946305a300b40e0807d28b105760ae89eb14d20b4444f825528b60bb452a835d049e1a040be97070f0a327c64e88950a7a41dc79e415da27205740848a55105653cc9b38a9882bb516c176889f22720cec4b4896b14aa5d9ca7992ff020d04e61768009226a32f409c8a59158a057445290ef20724d2c536810914fd05764b99005201a27bc55d84bb05f104e62a782ed226a0d7c39981390212057495a8a5714fa12ec4fb8ab92d1624620aec109061a227c19d815d14925de44ed415d8e6605749aa8919115a40141d284bb13d10c3608487330a020b8c18692db113e0cec3d9835082731ccc280854f05da44d41af8139256a295c53584bb2e0e0d3c55c968914f904e61bd81390e664634b8380fb113e0cec1d29005114a22a4877914b26aa050c52343a58e6614044ed89e50a821eca1bdc7330a02516c176889f06765d9c1ae80fb022a05f4b83878525b6310c3d9810720661baa1a8d3bd1491057639985010a7e05743d9430d817a3302084c2ed27b60d440be91690f0a3102017c25529f5002601782ed0012065c9b687c502124c9c9b5815d8676227a084c02f00120bb49b68ac714b61a041278ab501961a6406182551bdd00be12a81090012065c3e282ed26da) (ReplayFast.packedGroup 6 0x12e497d806d017e0e2c4e840bf8b1e08042be80090e5e161430982170fa63fdc12d83d90a02154c45385f1216202fc4d389d3138a26d4ad0976b2c22266205fc38f1fba179c8448ef480db15f42c282010c26085c00487d304b60f64067838f0b16129c05f838b0a02080c1358fa71fae370401c8553215222ac46d960f0cee01b489e8f3104ca3f0c1b18ae313550f66004853f0a8627221c5c25b0402002410b858f0afa1cbc4e389a9136e0f6449881132afd096e12d838b08af12ec091438b8402002410b89a50716272c12889cd1302163c2be872f0fa63da412d858b0b0a19b410682090972417c6598ff68717260c12d4287a6fe048a12dc2010012085c4e189cd1302163c2be872f1376096c3e680cf071e3f741cb8fed090a26c212dc9bb040227340048981139e085c2c7857d0e5e162c4e5866b0fa64522101c0090bce09aa05fc0090402115c4e8402b9d2a15847eb4009819e002465e8027890e4572004c009131608044bb895b12ce254cb98896a8013262c00c802b004e008400482030716002400c858b004e15f405f825b050e19ba12dc25b04290a1e067839307220a1a100c5e909ce154410b8cbd0a5a26c410080190042021c310819b2a2918864d280750c421b644a1824b033634e2310ce431af21b0c4a1824b1aad17a6a018cbc8aa3085c2a782010032008465e852d010e139c2a8819b2a2a25722a8cae7197914b6067838f2a2d139e1008922897702f4b1644b9819e0e3c1c980bd27111206877898887b301d412880cf07260e448068c7f1156030446d95f708f50ee63ba8b92850f4574662847b0d6e1b1410a425b84b632f2100c20107723302100c0cf0a9a319c2c7802b0402262c13c8286840345740ca82010902044c1ec84b9190a126a25cc257077208621ecc2f70b16009c2be866b0d6e1b34364913d2a3e0f62240c11305ee033c2a68c67005658dc4a5420187720e3c06783930b1615f4100962d089a120433642018772162c2be86730b16009c10081fa87b314749784215842a048a143c2f702261c7c14343b9819e15346338019004e161465e838b20aa02fa1c5c0cf197a12048ae42d9930a085e004812283f7085c09141978a02208cac9414da9a60a2a091c197147a13040918a430a020e2c51a83b9148a487c45290ef029a5a6c1719335146505360918197147a130452185010772291490f88a924ae0e2c51a812113b207ec286913f14620b649a1814c83f727640cb8a3d0982290c1dc8a450246495c1c58a35126e24ec51b93e7146207ec0a643b9871628d40cb8a3d0982290c09191e322f2497c4ec87bd146e290492894228717065c51e81210246153c1af838b148a478c39582530336533c97b438b8246065c51e84c11486471492b434ba416508a12ed11b04ce4e420cbc197146a048c1dc89d9201a0974522838b05da28c445488b32f22290c16f84f7114e17c429f96bc84bb048c0cb8a35077227641768a31071609748c693db01f6234c37d834a87730e2c12e918e871728cc1c58197146a048c29f8d8e8717065c51a812309ee14fc2aa88a5114e43bc8588a3323e60e2c4158a30871728cc0cb8a350682048c27b853f0aaa2294877877f0f5a1cc481391f311621ffc454914b04ba2764518838b05be29040918251211a0cc4522871f077228dc408915487171a7c0cb8a350682048c27b853f0aaa2294877877f0f5a1ce445390b10e920974af2860d148a0cc4ac78e7d0e1217a44608819035a38b21a5d54f2039097612e834b024613dc29f8555115222cc45385f1032e28d437d838b1b1e290c51987330ea60b2cb5e438b8e3e0e2c12ec34b04ba048c27b853f0aaa229c8588197146a4684519882b1b1d0e2e0918197146a291412e834b09ee14fc2aa88a7216217c437d958f146609a416e91e086970974089834b1466065c51a812309ee14fc2aa88a91166229c43d88a521de28c486f922f148a55c41c586fb0e3e0a74521438b815a1dcc49b893b09d205f4091854f0f46407431b93171472443c32995c509ae138c3d987d0870b55c4aa8901c8697048c27b853f0aaa2294877933485db13dc29f855511622184454914b114a43bc42183450e761bac3d8425d82464aec0cbc4ad06be501c0cb419989ee14fc27341978332048c27b853f032e29042a988a5114e17c48e9825c832f06640cb8a3726c2290c09184f70a7e0bb445385f123a645f4519419985da22a48a588a521de28c40cc834b266229121a5c17d2d02463452180fb21b6050c4ec42eda01a048a0ccca3303320bb40918a6b15a640343bf819715aa12b445290ef159627dc1a694310e661ebc56b8ad90cee12143e185190c16546caf586db042642ca176c12309ee14fc1768ad30aa622948778ea685db28cc0ccc73b024613dc29f9172832f0bb4091853f032e454c45290ef033228ba176c2ed024613dc29f91530f92229a176c1230a7e065c8a988a504bb28bc877934b1465066681c8a30832f06640cb89d883330974520835f024614fc2a888a521de41d4176838b03321ef4522425d94824c7c5214197832e29020ccd5af247d065e091853f09ee154c45290ef032e28c48f9918f1465065e091853f09ee154c45385f123a6048c519963d22fa290a091ca3f0246097451a8197097214b40cc80fb2b6622349c1833b0596)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x176c273499f872a266e8339600933305f4336498d8e460a124c5d12503ea184a44ec915108a22724c2c71f20390b8e1718abf235e27b2171c985157227b417181152e4e0b745638ca526865d024c2c10913d9221e8bc84c10fa1042610b8a8d110e04224c1c73d0e7e26062c984f50f4d04268b1897f157e04244c08983228659ac56296412a9e29ac16785010df6468ca508aa693070424562898316be43ec48c9179115a403455149838a825d04b848a7c93032dbc5e88b808213044c084497fa3ba0bdc57448c38e661404ae444bd8f6e12f2091c8c3024506060c0812282130424091497798b2048a4b5d533024500260048122874b0e9409145a38b46048a0aec15d024509de13b812292cf4e740914961a3aa048a4aed27702451f163e281228f1f1e3c09144b7896e048a1edc3db0245256e67b812292a75b3c09149519792048a4a6cc5f02451ef63de81228f631ec4091494392c2048a3b8c77102451d863b081228ea71d4c091493fa666048a420c841024524ee9d88122926f5a840914933ab0a048a1aac35502451b6e36d812292633284091492fa5e6048a494d7070245248eb47812291db594c09148e7ac6e048a472d5f902451f26aaa81228cc7198c0914727a8c6048a38ed42102451c569cd812289eb13d409146578cae048a32ac655024508361068122817302e409142098412048a103c207024507de0fb812283f307e409140b5816a048a328c6510245095e12b81228433086409146678cce048a332c6650245197632e8122841f083c09141f583ea048a334c669024512f6947850b23921c74a1687150e4e1e8c3d4804b0f06110c99587c9097904e609c81228e4f503c3938cdc9193103429b91ed0869231e0d4811305ee0a0a461c1f5041e44940029408913f09a4415489d868a4ed214dc5bf05350f5e1eb812284435c843e940bb8176088244dc3431319221e443835f113633bc8d787d09137221c8f590da912f05f48c6878527b60cac9d48c1704fe407244ad38b099e3042443c19506be1f3c42487d0909f17a4426c6eb0ed9212608988478e3e55fa118d0ad046120ae16d8282904712bc7d54811827a1f66602807688bb18bc2734009801211720c9c009032504e60048138874b00241d247c980124b4213bc00904ed1f1e0048b328f8b002493847b380121eca3c7c0090f1d088600482208f870024911429980120a623a1c0090e851ef600496a2865f002419747b180122eb23b8c0092a891d860048c4c8ea70024a32470780122e9a2ffc0090bfd1bae00491468dd3002488a46db801252a2326c0090c990e6e004839a8d2b0024b8f4673801255b2275c00909d519c600496d68cdf00248b3466d8012579a331c0092a15198600494dc8ca70024912462180124d3a0d5c0090355184e00488e48bd300246224593801247ea2c7c0092251041e00481068b1700248a245858012424a2bec00920f5154e00490348aa3002481f452d8012410227ac0092029139e0048592805b002401644c590f617c43b844bb8012419225cc37103d9129e28e876c890324d454144578a1e31a4ae383eb092910de330812287b34e54091439398e6048a1c8c6d103f50e3e3b087cc871710dc09142118422048a16cc7852ba5096ea2d812284031cec3ec40cf8a0613148718b92804f15dc8dc40218012069c9a8401980121ea4b5d85152d850026013821700120e3c6408929033600640108d330a1a021c067892312ba2b9ca8a40cf80120e3c6408009125215f412d8217019e002410085850fa60b64699850d0716184c24d89b929ee274a1c5c00904020e3c00c85850afa008427a850d010e184c24d8fe31fa635e47218cb307ba19dc4d689b504a208da16cc201042e1f4c2be825b0b1619ac00489ab1342269c90d8bc10935096e10b80cf001224a44c182d9017a58b431b839104b626ac4d28c7b134d096e004892919ae250c12d838a8723085c0048d331252335c4a1850d133e096c4dc438b93060024699850d1252335c06789331372273c9be89d284b7033c12d9593125e0996169948484b70e2c06740bd817a048a101c2170f99033e100802713ae00241c78c811a6624a427a89cd0a86300c37d82171352487c45390b1224654dc4cd4027910e002665e80cf004e002205fc663024501b681093d28013002410080cf0726085c12d806d017e26ac4d489a313421c14818899f04060994bb242038012085c05f89ab040226a44d1870500da26842c7857d0e5e162c33587d32292269a05fc94300da0024067838f07260e4410180bf139227041258cc508f619c4a9292610d8a4e5c4dc40bf817e096c280921f07172294877826b868e48fa132c677283e096a11bc2372475080e2c585850d2a096c05f850107b200242a988a521de080cb9789d284070804004821704b60f6405f85010aa6229487787d30afa01b42c5866b0b1e1cbc4c2820313122712101c5010aa62294877838f0e0a3f747fd8203131226f2101d13d018210b49fd40bf80da096c1008009138e275c4df84f7017e27449f58481114902fe12d8201138e13dc03689bf0012275c2c7857d0e5e033c1c9824b243e229445890ef0ffe02fc89e9765018226dc97e95e901f655fc49840bf8cee1dd41a387ae80db260c2c5857d0012115c33686370842080400c8393017a) (q (ReplayFast.packedGroup 6 0x51c40291510f910246048800f2302458c54f89f100ea141c0bb93d928c22ad4537873b024e0b340a3880521de14948c44177801e458c04889f123022a7c0bb8a6f068a5a943f34177801e458c04889f115920b4c399866d155605dca3a8a8104ca2af42a287e284cb0244007916315924a3c243883282ef5a94048c091001e46043a489c927b2458c3368177149e092c4f2845f154105de048800f0a2a05dcb2b8b9c82ef003c8c080910e9227249ec877522c605dc4ed920f13cd05de0488775001e46043a489c90a2a4f641af850702ee29441de946106b6291c678886a82ef092c9078b932cae2992048c775001e460433680911392296455483470496483c559848704ae3d82048c00f2302458c336809113c6276c4f2826b202e244c13285f1090e4f4c94789e881231ccc1698ce9290a29245278a4d2a964674529400f90721dd441481b30f820bc40078ab31356573c52c400f907220a40d987bb06ae0bc445087330a921dd40d3817d0602405c0fa8941127a55f449b89db13a60b4c47788f111ee23e444090ef2ab242c43fd80f7245e48f45239237005a013c4e884cd024a4c3400784d1012248c2007c5490eea05dc3ee8685001e1e5c058807306c6038a4e8d3dd01f6227a41cc82903661f043dd82f115922ad452d8733068e4e2a414c35f06ae05f460583570a6e1e1c12b8829090e50ac41c8829090e14dc12b89d091432ad4abe826490531eec1ab88a10ee655f44149265122a22cc4e989d504ca2ad24eac73327160bc24e9c73313b6296cbc891b725be294a4e7c24b1499228612b87c11142121c2b080cb2746274c6e648a18f82095c45089ce93a7092c52c48a186ae095c3c385371142274623b86b504212286a158839ac9a1b6c1084829867644945ce43578f821eec1788357173620a41af8a7f15920cc41ac8f8090531ccc41489f113be1524198935b11424122414c2d3105233a4b52947490530b4c5408839241a20a21abc2f10f761f0433696cd284e1b3436c819527a251741af91af17de0d5c4e98e8f1cf23a144e88e8a93a7536449849d18f225c1241cc733107248fa3f1c89f25a6558a178c35f0d3e1f8cb6681950d821b3408991af2afa2fbc1ab8e8b1d1a386c30b82f11c5d1f8e33687e315461eec3e08aa915562794169920d068e293a3f1c7c10cda2aa43dd866d15561f8ca13866d13ca0b4ca428a4e8fc71eec3e0866d27a2293caa592cd0df62aa41a387331556279453a82d306621f8a4d5c9c9091e4934a1385130eea19b44f789d1036629641258347172629b4307936904ae31444e992e70cee26ac1fa49d3866229fc16d82692ac6083ca2194d293a3123c12b89cf94b2032c9d19568939319b44e48a9d27b214545498a952cae29841a2873b271629324e4c7c1153920c6ad9883106c24e0a161c7330eea141c1614833956a20cc52d48418df6558a419c733186e0b4c4f846e59786296a132c9e704ca2942336c0bf017a18ce12b82188c43173c67146038dda4902191cd671b021e446be42879cb2375406a8d4080db01b491f41b38366028c1af8487034e0a1c19185370a7218cc82194f92a3e591412b8603182e1884138945917f5188636f85f71391180e19194f90366028cab882572c8a547c29b853906be516460d81de8647121c0d980a32ec2095c19184870366069c317945f02fa19b4235c65d04310c8e24381b30146069ca9196452ce618bca2f817d0cda210435d81e283d7142c2d18674836706cc1e884db090e069c2b181eb0d86081c19141eb890e06cc26d856307a2069c0f58c170d6a0c8e23b8539083627340c741eb8366136c2438563079e0f441af81a703d61aec23b841b29f20dbc30190cd04ee48dc1ad41eb890e136c2b283d109c213bc36f846b0c5e152c0d3836f0aa614f4a0e81a706de0c8c3c782188367121c654847508f21a440d985630d861ad435d81ea86df02e410c41eb890e14e420d94f90aca14dc1af81a7126e07ac10c8189113e0d6ca6b92dd1c7a09c413e862126120e92155c34722fd07ae96695350e320e920d9c48708ea493423c867729f232a41b785130a16145c0d9855f05564f6c4ed80ad03d62c6458b9019164d0aae243847903661b0c2af834706be3a1c72c8e7b1baa0d9c1128e71055638ea0d9c487249a11e433b8ca906de1b940d983471f791b9628b89db0a16144c0f58b19162e2c9c03a8397250635e20f5c2d314b61a4c52941b3890e11e423a841b2cba0d7c1ad833b06de145c33b81eb0dca27c412587750f5e31ac48b82cb106606cca7a46e5890e32a423c924d0cee095c19d850b0a261b944e889cf04962de24e8c2d3139f506c1258f5686df121c3dd8563138a136c348859906dd088e93e8223010d273608e810d0059272e2c595008043043408e8020938f0f3c4e349c98db6139c30186de938f17dc95b49c588f2270e26d8562938319a422949bf81320194016445d8b9211724dec5010e9a42149f549bb8e3e43924dcc26905ba0a0a4dbc741094d107e231841e91ff016c47f49b59fd21a8c7f549b185d251224d6cba9186126aea8f80cb08365d9432549a98222041cb808694934f39646c980d31ba9042e085802c85f7140417d49a58f0a320a4d1cc8f2c5603446d1484f8d62504c2ac437b89ae12a4427437786f60ddc3538cbe9343) (ReplayFast.packedGroup 6 0x3daa066ce7f019a35940df80311dfe3df402980991f5203a478d8ed5033e3e9411e8dfd000a3e541178293036e0986a568824847b15ac7cd922b1f4106fe0ec80cd1aca3b5473f80991f5203a478d80311dfe3e940cfd3c1102e42b445c819f0c3a37f20dcc19513d9033673f80991f5203a478d80311dfe3b540ed81d71f4a16fc2ce80cd1f2a00144168dfc819b3df476a822f052630640dc403181323ea40e68d651f421b140668dfd01a236b473f80991f5207346b286c5019a37f40288ed5039e3e949e0881f0fd2072c7be80b5017a02e40c4843d1c4200c41ea83dd2eb63e6a066c5d526f22ca40fd4099847a3bfc04c8219019a548c0df8d64847b033404c82a3043106fe04c82191e8e3e8476a8261213e2ba204cc0990b8616e430c4099813236b476a823d1f4a073c0ec8eff037e209440c90f4837f3df406681bf1da908f610b80cd013207ec3ed8d651f423b542ce93c1102e208485688a306fa17b41ea83dd1f5a3e6ca37864f0872028c66c8cdb2a3241ac0278eff189248a411e828d1f2a0c7c1a9437d842e51bc7d0837d1f5902663ed8d651f42033476a821715d2081c40b88211e36228c1188eff034a01940e78fa50b3a16e412b8fad013217b43a4946f0fa1026604c83d507ba3e6c22280490766272c24d47db83b63e9476a859d019a06b440b81cd1dfe08c49b78f1a8c333e940e78efe83fb43cc76a41bf83fa1862066cdfd037e3d1c06680d51ac903360df8f4715ce3b547d087db009e017c77f80cd104a20640d78f9b2456491c7d247db9f422b845738041037e3d1c76a8add1f4a1f6c0438a1f00823b54108809d005a039409a81071c4200ec475803b183d2b867d08ae7037e3d1c76a8af903aa017c7d2859d017a420c7cd81af1042228c5ff83d515c12be657381bf1e8e37f476a8eff00aa03344128819035e3e6c22283f315c351bc24d47db87aa0fcc2ce8bff1f36230401f9682837f2b9c6fe8af91aca081c78d81bf105e1f6c0e68ae095f301bc6fe8ae71daa35947d082071e3606fc417906d15d34f047d2922b035e3e6a573cdfd1b5a2b9c10c81db1b5a2b9c10c81cd1daa3e946d680371dfe5ba45ec4ae781a23592571c3d5189d2b865ec8efe95bb1b4c7d649a189c626823dacc17181511b63e087b515861ed4a5a846d123128be144828b0dee28ba56dc511279213aa56ccd6d085a35ca56bc25703d12b561ee8f3095a70f548224acb95963fd47f886a31ec510f621e841e95975a4c7b286a10d4e3d9a556c2df0b1e09b41424aa18afe16343358a1e921f1354487836c94ef3be477d85611c712916b3582091349290e30385b49483096c2c589dc947f1be42734a3d81a2384251dcd691f660f747db435d8c5e43620b6c17d06b9042e085851102d91416b8185050d4e1a8c7e045058a0a3efa4d0c4e109522682323c0c30c8d28e66eb8ddb0d42376251bd2db2e1126de17589b68a0b1a947e241198bce1414826410b8232042a51ad2e103d109663ba864104b108560518099042928ce2a58c26936b26d47b0493b927619a495c4a318c4a1e2a517c2db04f128b6107974f043128ae2d285a71fa923e63c88b2e8fb300cc3ec419585e6065236bcce719da1a846754195aed2044c0ca85170a9606440c59447260e059436b88f8943f069c10849fdaace14f242fc2892d5e09e208fc07f0aa50446008811f13b902ee05d885f022206424fdc51522b527d697284f493bb06440c593c90aa527663dd87a893af0b7c64949d5a142443c1b949d38e8214543b749d180662f524e4d52d210d271e0c48e368ecf1dbc1408766937f038c3fd88ab201526c60ed8b7a935724c431786230421256e05e845092a3076cad1494182421c7249ec53511f316ec2a9439b8e3e455c1cd48f780f200b218ec31d17b923d629a853301ce0cb2478cb25163e2dda477c0b5005902ae055802c805f023c01748cb94aa030c55748a1a5ca161244dc1132a79221e0c8818d0086154a42fc0bb0aa606321c8c391041d1b5e020804702c91a2e36b86c90431191e345864684cb0bac132485586c23d2a0bbc7a302ee1ea2426c34506da215c42f90ef115a4e4486f45ff8df625322f9c5032ec658822c4c7212309099628e87b50bfe17cc2bc858904c920e698893cd04210b9619e82e490670b348c34829877611e23f3d593220e226a3f1d72d06d91f76aa7898483d702f40f5437ba2ae0dea3e4d291110d168e05e85a288cf455c42640198f6e006212ac02304a90de61bc84668f7b17ec4d84797842e0d6a3c7c1a5137d11760d3845c8d0b19444ad467385e6045a326c1a90de2139a292c2db2d79133605c878e86c7085c4a8435f804a1ef21abc39710f2222cbc782b685e32244bcd889110fa222c44083970a8a40b40688d1084471a444e341778f021932048c0910b32003c8c0916302ee278c0488a732bca2a7416989cf28e905de048800f22f2003c8b1866d230205dc4f280912a265d1c7e9848713ce1f243c289df1196276a0bbc0910f92003c8c0866d012205dc8bc95e5086e1e0c3c2853b0a66544c03a91630a961ea437d82f11ade3a64111801f1fa6157447a87450ce50bc6a0d91a90e662152132c64d0b261e920bbc00f012245e4336809102ee298caf28a6d05a601d4533839715ba24542cc886e82ef01d42838127059a))) (q (ReplayFast.packedGroup 6 0x96c0e34169805e0b9c0b48a9f019e4d8c4d98afb130d071e16f82690e8205f447783210532071c29642e794c2085c0b48a9f019e00bc9b1817d031603ec3ba8a83245e2e4c48a88f1229613f49c242bf84ca0b9c15f8b2885cf085c067826502d21f2c9f8802f02fa062c07d8a9f15062e144188b82857f0afc1738217019e09940b487cb27e200bc0be818b01f62a7c5418b1710622c4a173ca9f0eea2a0ca41824d17262d1215fc21704ca00bc54f80cf02d21f2c9f88afb149909960b48a9f005e2a0c54c82e704ca2e144238a1d2c4222948778b3284cb033c017936304ca2a6454f8a830f9a229487782bf245e2a7c541816914d6262457842bf842e2a7c54c8265019e00bc9b187cd114e17c445290ef02d2150c3ba826905be12043d682bf098e47845c147cda01a588450d42bf842e00bc067848126c62a7c54195411312229c5008b130be222b20b4c02f02d22a0a132c02f108e2a0a0b4c09105ce2a5454e402f842e05a4067826517fa2a0c15f847f005e2a7a15fca9f042e099415f80cf02d21f2c9f88a83153a29cc549935b152d0afe0b48265153e2a6c15f8a8314e62a4c1a0947e857f14540678a832b1200ba132ca9f15060b9c15f87cd02d22a641988b5909822d5c80688a521de09923e6ca83170e0cc45ad42bf842e05a43e780cf1d0505a615f825702d10afe10b80cf1506024417387cd170e2dd45ad4169819e05a40c8811d1982183417a92d882d3033c30682f5057e14740898168939f0cc402c40cf9506273c067498b84962c52190c19b04d20b7c1908beb0ea61ec20cdc98b21d9033e52680cf1652033c0cd8a83108e278a067c19b16de2a0c26080cf15320244b6a8a9b16ee2a7c3ba8b9314c12dde54f8afb9506262448985f1152e22b627e85470a49033e541819b019e140c5b784c1152e298429f900d16ee229a132c98915f5066e0cd8195153229cc4568a97201a09944528a9b174743bc9a58a4c915b13045b7426595060d040ca8a9916de231c27b853f2b1636f454f826514c1066e10b8a8314e622b40cd8a9a915b1dfc4f18b6f15062e4c53084c1152e29349a5943d12320cc44568a9f201a44cc54c40198e3e455c00c419b8122066a5c4d48314992dbe5418b8916de2e3654182e7153906e604881b897132e2454189e3153a06541734b8997122a0c54e95db14e52e265418b8916de2e240ca89e3149a2a0ca418a9c9713085c541884703352e060c6820d1cc52dee1038c0a904b13842988c3319ca20946554b79817a2d7e05f82189507085c5414a338e3e0bd400c49358cd2113a423ca99108e28cc80688a521de24d453082e72c762a72599c989162d28ce0be8a97022a1c74a86484785ce044c4238a9c85cf2a6417385010ab22294877972f14990b9e1738b5f153d0b9e5198a9902120b9c53983412e1214fc8f18a969467085c5bc8749033629cc17387d11466085c3a482e70fa230f454c8b331d462a7cb60849a9417282ca418afa96f359fc54c4a958fce2a642608a952c76278c54f8a972c42229c2f885430a0614925bbc5f10a492b5e30682f515ad2a5654c87e709822a5c80688a521de298449ad22f153d1f9e17396c515390b9e3a482e68bff092c3f342e7842e2a7454c85ff033629348b28a6105ce044c9a145ff96662a7c0be89350bfe436c4f145ff8e6651442ff91b6913b48bc16681271139240e10b819a91df02e4477469390ae32221efc19b27b500be5bb8a9901221dd454d802f287a2932017c693153a2ddc54c8a9501222a6c33f877507be29841988a7302fa09a426082df126e2634526893501961a6412890e9076e030c7038c6f0fea037c017890296ef2a542908a4c96eb0cc474143df952a0f7c1218a9887bf06544f183df16df024454d46938d262d7e54c8b33a4ae085c24042fb8e0a495c280854305f60d84a4c4b25842e1f4c02c4693964a2a5459482d3152e0244349867f15352c965928b29832a278a007c00f0f952c9616985090a162a540488a9b0cfe496409095e2963f0b4cad54b198ac2359a246c1270919230602082188ebb1cf43ae875904f20a1245fc6f70dde0a2201ec17d2a21000e2ce90d3117e230483f8819007a000c4754af982fa14b24cfc6fb133d2ba610b8b7495cf176c84d96048f67137c27887b295c32cb40ca8a0695bb069c1eb49cb8be2577a47bc14b031d0e6e17a839a9173164c3d14353842e0d4a412c00508e9208e29d818c8fb746ac6ec42b3817a24ccb3093050b5a0aca3cdc0311f4e1a847d7464f81465d8230ecdc31c2a03446be4619882e54ba2edc4132c4d111e107844704210df60bd9616854b06a4144423d87a613cc03485da845f0cec1928bee83fb0b34ad441bf8b3a0a920cfc1912bea1c720adcbf5066503a63979241097d03360bf88f68133041ca25403181323ea40188f47019a37f40698dad1f42084404e843d1daa39fc06a8d6528de3eb4360821719b2336c074849b07aa0fcc0c4806b1f3638843e794eb0f36208a074c0311e8e03346fe80d3017a36b2066c0991f523e84a378fad0d8200c423493af093210841ea8ed5043211140664031842e00c2066d0891f3500c60188dfd01323ea40ad8fa0806303346d680311dfe01540688d651b5a3b540fd803703b6075c7d28f7d03fa205c856836524523e54146829117b6) (q (ReplayFast.packedGroup 6 0x4d410a8041090e19b412b836f0432021c957898b03d60f4433b894308ea103450e85170c9a20d4161928121de0d5a147c19506b5085602084870f6a06cc147868f058e06549ec82150df20d6c01785e500ea35346b181ad103a214c6bc83330d860c9e1808930842b08540ca82c70f6a06cc243802f1ae20d6a10ad3d9032a0b1c017828f0d221a3c10a87b50366069c02084870cda1aec35f89110ad2086449881890b320c9c1ad8075064616ac82b92e105b615443cb9086864f00bc4ff89e315220c9a163c28f042a0104243866d0792144caab93f713e6012410c428f8082121c14782570dc10a3e24387b5051e14dca7c84190a720b1c0c6818b1002039cb2281df04f6516452f42c78082121c3da828f29f2106420d853127b2069c2a5855f04ae086436f8189058e13bc1e88a9791de09bc26642c788f242742e582c70af616ac3a383f585120aa414542c7ad5e139a10ac7b5034e0104243866d0a96129433a850b251e493416383c92aae42cc1d686bb0daa17d41fa8219042a062484e82731d7641e2163c487251e1ed402082c704321b0c14795e129f10b1e24386750cda0b1a3dac04104ae084210bc2170f6908be10b822e935b085c4d64a95842e2ea21c7c217071d1f2610b87c88443085c1104a93842e2eda129c21704a52a4610b8b6a951f085c5f64a8d842e5bca545c2172e812a2610b8b048707085c1c14a87842e3262542c21717f92a0e10b945294e7085cbbe4a71842e56b2530c2172df9297e10b8bfa89d3085c2744a4d842e2fe24acc21712b1255610b895492af085c4ab4a4b842e2d0a51dc21716d9287610b8a849437085c59e4a19842e2dca50bc2171611285610b8a149417085c5434a09842e2cfa3e9c2170fa5280610b8b7e93ff085c5b849e3842e285a4f0c21716a91f2e10b87ca8f9f085c3e747d1842e1f421acc21706b1271610b8b109387085c58349b3842e2c2a4ccc2171619261e10b8aee8f83085c4ff46f9842e2a3a367c21715151ae610b8a8c8d67085c52f464d842e2a22325c21714e1188610b8a4a8a2f085c548435b842e2782197c21716f9082e10b8b4081f3460436190248083085c07c848700821b1c35989c506b60d64134820b08e614dc29c8563065a137413482db113e58cc010420b890e010436389c281f3121c02086c70d6655ac4e285a90ac6136c28b928b0416016c0ee927d0bee03e2105c0410d66121c363856309b611cc20d85390a6e4a2c4e286cb018a01941058875210e09c4197420b842e010435984870d8e158c26d84730a6e320c28b956b005e082c03a809113c1082e10b8ba91ad503e6145864d0505010610585390a6e121c07c866d008251ec9479573005e192c621862119064b7410486e30d2209c436d4621842e19b4243804128f600bc07c928f2ae6192c10585390a6e0d6c31082a30412586a310c20b0a6e14e43368487008251ec01780f9251e55cc3258c430ac6193c36d82090d22188475c464f842e302a325c21706b22ea451d42a3842e0cb4195827506b5082e24380f90ac6136c94584d70ad250ac23984750d725934105854b041e062403588bf0db5082ea2f865d133103e602084870d9e1ad407c820f0cba082c147c64f08ed082e107838b090e152c29885370a72106cad894f9031e157c0f48217126e2734086827b07a2433484e874317f503e602086cf041603e2139c0090e8613ca105c2a303c503e6243804128f61ad4367847908ee20041e883cf0a6e14e49ef84ed09de136c32e86510f821b6c2d1818911de0a3c13982810c9a03e2020c4870c96010410586b50df206544c546f98c96082c35a952307e9082e325865d0415192e243866d0cba261c94793651366192c12b838b0dc6083c348869b0db655c4021856325b2137414086f89367121c28b85629317021c95783d108f1261e367820f0d6a19444c38013008655c41024987a6de121c1fa847907a20654043420b8cda082c328820d032a121c371869100824a3c3369365010e007c273898704e22be24c3c21706b22ea42438fbc9257085c5dc491b82561f1a41ec519107923c617a8466915b489c01748479a761b346a0483385b60a2a418c405005d0a96463857f0b221cbc15247e78a6e1e923eec085005d1f368f2802e8a5b5b4c72a400f842e003a263c41309374c6c017448186e2597a205cd631ad20c0c6ad43df842e2c3a173c5e302910afe41990048533085c3ee963b22660f7a132c641006105a6477857c819f0f4403c9080805f0a640178265153205a4541819514162a0c87d891b10c20d0401780cf05a63222067c26516522a62017ca83005e033c1328a99012206e44c5973e819f099454c8169150602445ac402f805e033c1328a99104e2a0c0488b84853300bc06782651532209c54e4265842e099434f802f0f920a648068a968533099414c8ba311490a660b48a7284cb09942a78b8c84cb2a6caf2802e82d3033c8c789e3042e00bc067816904ca4f6c0be878515062a6c1288b7b1cb105a6017826502d22a6a132ca830b321f9a0b4c02f019e24a4541869f0936209c5c48a9c805f05a454f8a8304ca06e40ca802f019e05f40c682bf1252286449580ad008e28242058a00808f09a416f898d008d05a615f82e7005e09a416f898d019e05f40c68169008f05f40c5810d008e) (ReplayFast.packedGroup 6 0x13bcaef8a7d111e241cac741238d722114171854704d606544f6812314d60b3427e8345245e2274906891304be2b142f882f523c1048e91b826b032a27b40918075005e01bc17184ad02120b6c0e3889f2ac61f84aab80cb2262070c88588ef139a524c0fa81fa838709a416d8611131a0b6c814817d126e07940e18320838f042456381c70d7209ac0ca89ed158a167c53e41c78d720b8c2a38a8b04d606544f6812300ea00bc91386fb14fa4a34ac641238d7209ac0ca89ed10820b34535923705a60b2c084896d158e2a9c56287750a2a1d0416a928d14ae0d1c44a8ab1038e1aec243817d04d20f2449b96330245121e135851505c6042456385470d7229f41ac83312b1a358437d8950838f1d0491b80b9016a23bc0e3848690831ae49468840917748bc093933690831ae4135819513da0b8c27e8109158e1dd4b11890e85f70b7c4e98aeb13f50b8e17186b88247048c01642e3957213040848ac704d606544f68ac505a6521452b426b957e210442282e30a06487c45290ef0d722b141358a5685c721144208abf05f61ae456282e32cf2495a17dc6b9108a210455f82fb158921160848ac6908304243e78abf0d7221144208a7c908b042456384c11572403445290ef245e29ac45385f109ee150c29248418212273c56347b1999232d41b38ce089b302f433484d9203e1c7462787a88a774b9413495870f61042642086b9021227b43e48ab9108a0bb45358299021227b43e48ab90d72211480688a521de29f4b9d853b2e7121164b68a33157d2106562884510820cec9a38a8a90831ccc35c810913da0b4c28488bb14fa23ec42087e491f74a3435c48bb8d720b4c9469474908b1ae408489ed158a0b4c535834511f629f48d394751856245412485dd229621142519245117523ee35c810913da29ac5628301036a295a29dc8a521de29f447d88a521de29f429d913321f62b1229dc6771162218445385f12e7614ec55f896d026a0b2c1698ac509821c7c9138b55157200bc4fa838123f22a9c481893296ab160c2c085e903863ae4ad14b45849629525a1c1550af923e677a8ef311f23bc2594cb291af1042e085911e968330e407d8282967f23843574b3d89c254aa517cb130b890b2616e82c892d71844017448f891e00ba48dc01d1235033612b80cd03ea083a3a3c489005d14ee946836c887b36ccb0e8e0287ef38046d880d11ad10ed627884df0eda1e843b741bfa77e06fa154c131001215f20a6ce5f1a8e035c6ca407d80fa044c03e814d01da057c0c5853b23c649220a6c07d008a5d0c03d96070afa478c0a6407d808a01f41da9235249e25ac3c2812125660074517407d87d60fdc1f9843d2832011492f90b72b7a15dc2bd857f0e521e9c80e8533167a0aa488184e90e8e01f40eb84f3043202d447789cd01ea0a22154c045283210f41f983f707d6497c85b95bd05b62cf2153c2a9054d2cf63948285051613a43d385330af64074a0682b52b4615fc2bb83d5167a1eec481825b21e2273259ec7d10aca06240fd821d152a1e347dc9687250e3eea21ec21324be5d420bbc5830e2e05da202c405005e10f46ab4911922234f2599c4432ba92ca67f183dd1fa52c6622290b6962f3fc46be83dd1fb123de6da8d211b72168e20288f68907120c017452d9e9a1b647db40998a5a3d4a042c115031e43542d180b511de021404c80f502d52c5669885611a592c4e58c8d62962338ac69a80d51b91292e6a48ddd1cc128fe12b8930940302f40cf451b8a3600ba4f1c9e31402485c525458f8b1e1bac51f4b0f9b06352a586c2f50505000e72c8e9f1d3639240018e3096171d043e545cd8b9a172423c46a39d3a3a7c3518e5884df09bc1414b0982fa0cb2583d3a51f9d2c162a8864e95f72fdc01740cd80fe033257cc34706820cec5ce934714912bc66988e0907ba384a577c9cd0af910f67aa83dd1eb1027e04f843c9537358c54d8dfa953f13043e94a9da60a580c0c74a9b81a236aa203c407005d122e245802e953355ac0174a91843216bc35d4a5f8dd6080a4f9c6cd0f9d277610195ca931716fc9dc494d8f3a428a0f3c2db03cd250e29d818a8d1b1014346802e9223374c0688d90907350343c087a68f3b084441c879d0a79225e3cb889691ef0f740174801a01a229c43d92fd01f60e123dad143129a1f421c2d031072e1bec1c24777a91a1c72275c12b0aa613ac47b818c8e470004672830519a51b8692f802e8d7f02f433482188d770864a74820e8bcb044c473894a8b3351ec017456980fa00ba190d23704d20c8457c4513817a49e4229925b089a2fac3b086130a624e32277c26902fa151c39192370df602f4473893701f60c8494b832d03f6223c3b986372651121e1ac954c85f306340c8817b05f2273220dd06322ad0f2602393da86af1ddc3808198862f1f3c02c42c7879200ba161c1150a224c644ee42778e56333ca7f8c0308925422139ced71c463db401d9699100620748794215a41200ba0f5c513005d06ceb53802e81f350140654087817e19a43e54041842a0104043802f036608440fd952301f106ce043802f23024b1428983c9042a0104243854b034e4dbc93080f9204a0c5c29894f90432230434886bb0312100487888ef036616cc139879704ed06ce1378288810f1ed40d9808727b21be2043c3d5051e)))) (q (q (ReplayFast.packedGroup 6 0x243c4c88a331675243e4619133150123b6325810911da150404849078c9615244768641027523b6325810911da02460488a7a91db042412b88c30c1a01fc03a8507007a4fac45491f707ca13241ca83971012050416580fb2eea31a43d6c591167104ee03f80750a0e230c12886b111be21dc3d683e502760e541cb80fb18d229e201ec64b11da024401e48ed9186192c01e88ed129e28cc54048ed8c96042403f82510771230e3258a7f118629ec03f80910212520c52448e5880201f401748c394fe01fc16995c3149122be048810883671d1c0d9486f80ae063c29c817b09e611d409880c490b73ee4a688f4a8b2f0f242b48402849b093434083470f5e1deca4196650d5e1ab439c859728ee44b23d8c4130c1d1eb607b88772e891d762a392ce80ff277c03f819514f50bb61a980cb2732380214dc66d021102ee07d806f053d00762a7807b284622c43ff80110a5e018402d801d00de13a408985bb0a62015c05680e3049209443d881090e3a549412e407f93be0a6c176407980fe01e45a180ba8eab04540c7470389fe40c41cb86fb07ca17744db429b853614fc3818113246e0b7453c900d114e17c403c87dd00fe00b4432838114e91c0e28881152a6a23f4640829b0a7e04b491b87dd0f8e219404b453f85ba5da214dc54f05350bb64ef87030a9e192c01e8a5d02261ddc17687550eba108409690310a3605ac165853e8ebb044c53a866911ca267c500475585da478c53c453f94fe29d439991d085db14fc1768a788a7f1d54089864b292e0b7428d8a810eba04241288a7f0a7e57648f78a750c6e0e54500475d895a095c51a47558226403445385f1292e0b741c0851a8e07277c28e854f0536044ca4b467d825204ac4774679a2d642da2f2c1090a321f92291c903031511b60848a9506b21a64b54867f0d022bfa1c7c5dd0eb90bfe56b810885db1444ab7429f8a3a22ba14dc64b007a2972139c5b3076d097603780ad11de01ec2dd942306ea22c46698cc30ffe57fa042c3bb243a0b1a01ec085007a09744248a8084bb00f412e851123662a0212ec03d022629ec53f8a790a02403445488b30bb20a72042c03d051a097405e8273010a0bcc42d408594f61e3453f96ff010909ce089871d02f20bdc2f2425d94ea29ec697900a807b277c01e8a7b10de070c0378ad714f600f416681270a0645d40e1886f0d3e17cc07d9621114a210c45488b3116221845e58b03032f1cd40cb87550df61c0c144825f05360a7a01ec03d142629ec281911b0a461554176826716ce13045b4403d94f600f412e810910de2494493833710a21f2439d8345141e431427b853f201a28449c79171114e1c7c33c867d0a4e1dcc3bd887b11da1e9c45b8a0d0c6e5caa12ec4372bca29ec12e8a110e760d1428082cf11860bfc37d82490f4e1dcc3d686bf12324c84506425dabca29ec166812722ea1b841768a7b0a0609745b2403d94f600f478a89de810b29fc0cb8a80807b11b408a91e3230a00f413e8135071e09ca01ec46d051a1444bb491850e3204546409443129600f400e808490bb02f404b485b822a0a34a46818e88db216c53c8a7b059e13dc1469399276e29ec29f84f7051a4e641a98f97211a04242368c6c90b70a3453d8a792732442234ac85b10ba452c3fd813f0d2a038a3f2c4850f7b0b1c20045918f7a48dc17a860d03c20704477820f043218a42c886da8c13095c08442ff8e661f941b686fb10ae43bc93287730f4e1e8c21b87d0823f0bfc28e8113261e182438e811f292d23ee190840091771c7c3e7489d8bba1002447c2c708f121be084884d84a20b34281884c90d725ac42fc2e3108b0b1c0174841937603ec38f92e50e8227d44c082d514860b8c1ca834a902334bcb10480f84965ae23bbc6fb10651d761ca88308d7300bc9ea84028d2b02b4aaf461187020b8c4b5876c8c1f0b1c23a460b8a924b02304c8e70eed18160c289d485e313e4178452f8a5e24f2300ce05106117f63a0875c85471e1c151419bab7e066a2c8c59115590fd61fa885e8bf3371c6d741ab84b606aa20ec789083913663348a9c801f003c10142558a824862014c02904a90e4e1c984d886fb012458c40b7816e0df22fac3591359147e2ce8a2a8223005c08844bda39a12f224cc43713b10f561ea849888130f5428f43b187aa0ec21dbc3d5076d0ece1ea83b2805f10240174401880200ba201c403005d0ebe1d7802e88fb11f40174485890a00ba1f8c3f1005d0fce1f9802e874f0e9c01743ab875600ba1f5c3eb005d0f9e1f3802e8b3f183c01745198c1600ba041c083005d14362fe802e89df17d401743ad875a00ba1d4c3a9005d1226300802e890f1824017445f8bf200ba1ffc605005d0fe61fc802e87fb0ffc01743ef87de00ba1e6c3fd005d01ee03d802e8103020401743cb8a1a00ba1e4c3cd005d0c861e5802e85c71464017403b80762042135c86f0d65071ebb48694838758842818127059a203a091c2cd117504261358109005e048c35c82e3095a06544f680bd251a295c22f8ab108fe104c90992fb28fa2b9a084c109038629aa084c10904d6048c80f87cb09122b1c35c819513da0b8c27e849f059a22ec435806f07765c6a0e1c10904d6048c80f87cb244e048c05e810904d6407c3e58489158e1ae4171854712da06544f684fd0df6) (q (ReplayFast.packedGroup 6 0x39240fd8d930b6250e440e8803020610840a441039c6200dc04b83b1009601142568e1d1a8201d408240e58daa3a8a04ece9b1a82168c7494095813a364c04a8e3101ca08244d3896721ea207442981030d3e0c0473d83370f1a3a8c17a87ca8207027407282091cb238c44d389670602364c87a881d10a639ec8578e7081cb38c404e8d931d3a5b9c04a8e31013a08640728d411b2603446ea8e9d0b42205c85693db007a517c74f86a11d36073c71d805329b631241468349020d039604e82191d3a38c46c981db039a5b9c74d8e3b102e42b49b785bf013a375402a8c47037a0a341e04095813a02544d382091d463a740848d931c6200dc73d86c31d3e185c0728ea106fe10843f687e1032103962d0879117c203aa04ac109013a364c73d80951cb242ac74e8e3101ca3a7c30b8ea30daa3a6cb73943f0322208421087ed119a1f8446287911d4103963618ea2812b025404e82490212086435a8ea2812b0424124809d13f2028c0818e9f00b6027412489f9034e0864072810b0129040e12489f90086064204ec1b7040e396460b8e9d1c6239ec04e835106ce0c0473895d1103a214c19b87911d420a048c6409d8206548c04e8103040e06dc6a081091cb2032c06283d100ca4a2c71d81e31d4608ac86c8e9e836f081c72c8c171d3a1a7c3518455171d040e1038103013a375472c8287182e38c474e95d1102e2064856883703aa38ec02a8bd9188e06dc74f8e9b03ba39c414882931cd2597474341d59cf607440ea8e71171e439a081c09d1baa069c60b8e9d040e39641438225045a08a44608e3b1d3e3a1c71881d100be075408189ab062a57440168e6906020a345f18816878337544d38d9301a235040e68e3b04761e5c74340e59b2638c401b974b01ca07d405189a71baa07340ed8e3b1d3601544c595a504760a34083c3531d0d039609a8e311b26069c01680e50782041c70e43c1806e301a085c9a713f2016c7188d930b6201140858109017e506404b943b1d35042e022802d0d3e1a9474d8ea303ba50a4a0c83f90cea19a4ba5810b0fa50dde17a820286e3167c0844351807a39ec7188e9d06621684ae88821119a191430a8930812b38c47518e930d8e1ad40d785a71d36025474f42b383d61592136ce49061239a212ac37103dd08de1bb86df0211067e2b6813b864a00f2048c519021101fe22f88fa807b192c4a788c3012202f409d807f026a240c3d68191023a06340bc803d021209440cf8a7b046e1f3c17487410ed21d9c31e827f0e2620f41a886610ec24c8a11bc2e90e821c7c420892f0eda15dc41e4091807a042409d87ad012209440cf850f11850246048803d0212094403f813b14f6401445588db11621ffc454914b23ee2294877850300ea57a4b92861b0182022c05682370bc609541f0803901661fbc3f8906d10a63ffc7698afd13120cda12ac07f077613441de814116ba03eca9c8474846f01fc28186af23d20f8c33b882916b9067e03f803d021204ec53d90051156236c45887ff1152452c8fb85030122230c2ee896b0d6201d4af483e52e4a18dc26483e301160e341ca8039015a05041e080b301f61fbc634819f15462654355413b8f5a230c899851505d21d0401e81090122130416a813b13f6455c82e88ad050a1db41db826d0bba17ec11b89e116c22bf4b768988846f130428a854b0a261d842b082b28277230c26087ad0a2a0ba43a086fb02760ac411b80bd06b20b0417c85610c96292405e87ad118644cc01e810900fe2a0453c898909fa151c4e58912846f024453a413b807a0244461875f14ea230c28a93f908d900f612b809116f2095c01e88c3166a265c2c840918276024411b8255118625ac287c2e305620ba445d890484ab230c174896b04ae5dd42c84237827629ec048864b007a01fc576824b046e042412b83530c8e0d1c59b84851e9508de01e864b00fe04ec53d850327d622944c9898f1156236c8778091049904ee01e8a5d11860244325842128c20424128890f0c82230c4b582e905c6241489994610e82152c1ac846d152a120c163885b08021f844374091918602448a588a9284629ec3d691331502192c4618091229622a4a118a7b0f5a5184084825105d2145440588db0c821ac42ee8892812301fc283803d118623b453d93eb114e17c404884c105ea0e0459c409180fe192c28388ed14f64fac45385f104aa02440848251046e19dc03a8c7f0182108430d813b0f1a177448387cf11860ba46bc82b1039a143c1c097111601241e08487cf070d23b632582550122042409d85dd118614543d682e91127241437d88c30c8215243ba87951202242c877889313120adc2608b008f5b00f452e434b872e1bec3ae40918c96024412b813b0bba01fc283803d11864fac45385f109820bd4bba83810f59095601e88c304aa042412b95e5167626742c84255807a230c492864b04a21a7c03f80750a0e10844618a7b0c364fac63f88a9115603048fb88db11da1ab412a8397069613045b3434b80fe01d4461926f2c19095603f850727d622a48fb88a710f6150403a803d11860d2c12a842f07c203ec20683bb08ea2cdc5b1871f106523b603f8a7b04a201d44df80ad026a10b41a580fb04a504ee03f80750a0e192c47682510276241c53d93eb137e22a421692c6920f241c01e88c3124b) (ReplayFast.packedGroup 6 0x3f1a235c53927260df40c74391894a4e4c02b411baaee55c2085c10b023612dc364846b072205f4401869d0b664614414c1210a452066156879690070864ab885b115a511ae405846b07610e46364811b07221a742bc865d12610e4636484b7023608641c885b10ca21b3404b804510ea18b2373c17d0daf1d5437346c984ae046a25bc11b04ae258208dc10b07aa186c22180bd02361b24494423597ce2efc0688c0c823702f40fd823506b22a5408d80110026012c062843d0f9e26ec3e8411b817a07ec11a8a9506b2069c25b890302260f6c2be85790256046c1db44b78322063457191f90f9e3a4211ac1a7017a011403c974b00b6240c25b4111840a24ac12d410b846a16c4221869d012e0ec40088013008a012c28581112ae2158408545819b82384c0688d7a846b08d42d98ae30d3a55c411a8ae30b661a740c88561031e05eca96805703f6152c9538a9506b208142c086d700220114085c0c502151b5e2d983b7012e19b4084872528223f1cb5486a12d0d1a76024885c846b4b3440581fb046a096c9ed8727040a15e41db4235a59a202c0fd854b0ac21ea434e8359046a2a54336847f01f2042434c86d7076e011421e46d78af216b4a8782050dae186234ec5610f524b3440581fb060205f449b83b7076615dc2d6866d08fe1a74084879b1ffa558c3cb88f921c220744298333066e2e74401423587660ec400982349017012405e83b290071e447e342738e5609ca3f8c72504e51fbe28681028fdb1a847404387870e04223e9c6e51bae376c9438dd88f5b211c3c880d51bb102ae2a980aa896f12dca5b4767ac3215f2387c48502111c360be83588ba340ec2e884e68dcf240c0c646df8196042a36ec6eb0f951b26b2089028d8f25041db46c38db2042235acc950079192e32588308d570cc40f746a382425272330c48f0211192eb898f268c2f052c48145ef808614ba2cfc59f00b116fe01e831388920c4a2d2c1f50079168e9008db28b3f10f41818df51b4e03446ae4449889204ea2b6c121076d102e2058a9b07ee0c143cc456b9e720c0c7a545198e3e1f42289c2f512d60792287c7630eca101430d84068a0b1464242885e88ef2ca4418444988923d7a236cf2521123b0a22ac59d02910f960d481a72b7e00f418983e508930c141818f1687cb06a40d395bf007a3d7c18943e38bd21434204938c87c33e347c586a11f1d0f667c183051e310f06538820903b63c2c6bc8f2f1b7e22647f5437f80c603121bcc1eb0a160eda1a8ce0f1c161a84706434986a64e6434d850486431f443d4431585e60c52114c08104510c563ee81e8850f081c1eb426dadaa00f2130c40f085e237443d83bb11ae575c01742319886163a116c47508ee0eec33b83e310e61aa2115c1eb058e1ae2020c041021108a603d802c844b158c51381ea843f146c3ee816a83ab006cba541bdac7200f20ddca1706622c820dbc03d1536356c5d983090a7a53e46a9414d8fd601d40a6833114461a0c570414d942a1a0c3e0410b952a0d6421e41079c023b6478f882d1e05041616986b282070c8401740e58b4e565c5ea88171fde42b45d040d78602259a04ecacb0dba0422010cd25041e028c8358d25041e000c0f185ef029a027471c85c31c56394c10c86c90212077c16585dd0c6e008435888e110c2529c40b881d215a214c5cf88b5224e41c44b3409d9a4a083c00181e30bde053410c86c90212008406b824f1b12362c1308b9e804300846929645041d00860c88d371a72347c0018d250432083c0f18d350d9217bc084814d049e170c87a8817215a06ec0278020812b1b14001400fa11238da001cea3000602547248e7b001e0cec182803d134a2a143e7400f801e396400180e51d2602547188e49186630d474381031d3e04141eb809d1c7615ac6ea9043192a0d6204ec0e5013904161bc92330f9d040e71880e51d2602540d788171c9208c471d809d839e073404e400f8006003c082923302061f3a082c00f00061f2c081ce3101ca3a4c2d3803f1cf61e3486b400fa51a000e71880e51d26169c04a8e490d3e095c72c821107b2040c75186b51d3e000c10f8749001d040e04a825704221b1c75140e5812a040c082810b01ca041a085c2110892083a083c109012a041421081030bba38c4724824903b6073c6a08e3b006620b48798817103e08c43f9810101be1ffc59f4105812a041410881030b5a07ec02490b70cea3a8c36a92b10fa1041608185ad012a0414365820f0092025c2cf4105820650646a080951c9204141068d93039e38ec44c8e9f0b920d52082c103283235042d680951c6239ec10794a700922f3c40e92b1012e12b433a8853216a143475187d30f1a1e8419b8ea104da169438681a90dce13d2081c0951c623a6c2ce81031cb208441078bcf0b6211240248097182606b47518e9f103a1ad4a1790b500fa4f7c0834103812a04140fd85b1020653fc9c98190820f3a8c1e584ad1c623a6c2ce878d0caa1e844728ea106421c3437384e68207025474d82570212040c1eb87cd0f9e3a8a082ce9b04ae042408180951d4604141eb87cd0f9d041612b820d1d3a042474d86a11d3e3a8c5f28049020642dc33a83cb178a1f3c16388e4820738c42ce8e7b0bce040c024820d1d3a02f404b83b30b6612b475087910e1e4382081c0951c62))) (q (ReplayFast.packedGroup 6 0xfcc0648111075e07d4481429985b646cc9b183532732080c7484257898204420fcc1110982042c08883a707e60fc40f48257092e153481481e503f20ebc1d684a507ce0fbc14c8179030e154c3c7907900d242040e28ebb09e50a66085811107e603241d781f5105107e608583f3019204441d781f503ef240ca7f41f583ea07ec3aa81a702f6246c2a941f585e65da433e973c8223042c1f8811103ee095c18a411182220df42bb80b5017a07d4064810b07ce0fcc48181f905321e9c96a89230db2125c3e8849d08f6031403285128533240c0fc811106fa07d4064810b07e20fcc14c8d3b06423aa47578e352782208445183a11d661b045f2432182160fcc1f880c903ea240c0fc82990642042424286d90196086c3c887ad1cb90c8648181f906271a7c3e7429992061f3c24286c101961f4a0fcc11106fa16542bc80b503ea03247588e371d6e3a0c0d68791103a214c19b8301040a393418283591d2107de0fb811106fa15fc05a804903ea042c1f883f307de194c0b381c72e6e09ec3e883131d5507de08881f512060624abf41118192042c1f381fb0222110c0fb847d216e11ac0088013018a11ec3178c7103f107de27481110886125c21c810b019207d40fb81fb07ce0fcc1f78299031e063429e86170c625e0437981f8853305f48fc87cf0dbd0446064821904ae042c1d48579019207ec24b854d022254b402b957122390446088892b27b504460648579022207ea0fcc1f503f24e4c0c8957f120507e608580c903ea110c0fb81fb034e0fc41f983ef08fa0f6c0fc88f1064107e606581090f9e01642c0861d021e1a843728ddf181e385c0c186170ba2174a0fbc3f30a660e443d3847d0f9e032c11a41f5853203242d9837d03f6069c221810b07ce0fcc1f7862f03f207d40c8890303ee125c85b90612d2907de1d582f30ecd07d606485b306fa07ec0fb81f5152a042c1f987e108fa1114065818312210a6606485b306fa07ec221810b07e607d414c817d088a1f84ab84445831a24ac38e429990ea2a5421e85190f9d07d606485b306fa07ec0d3844302160fc41f783590f2e07d418c82992cd60ac439786ed10560b6cb1989cc85331f3c14c87d086271124064810b07ce0fbc18984450ae640741ac45738f9e1e5c62b8c55055a0a12222c31308920424064810b07e611142b983250f9e3bc435086a71de63b1cb8c8207064515ce3e78a951dbd111618984490212032408587a7203a1e0c01e8a9512623b4476d8ec90d420c2476e8ebf0d3211a410385f886271124064810b0b3a0c4c3c687a90f4e40743e88749152a0d640d6881d104242d445185ed0b6e15cc2dc849d0e163f22189c4490b0e042c1f883e707e60fbc22280cb0a9a167c1be80b5040e15e4062806503ca0c4c2eb82db06a5175e47a881886270c94189803c8b3f042c065847d0b0e03241f883f303f6028c062801100ca42dc0f28579040a05f42cf89c927b6055c481459f800a0632222c4490192042c1f985d7092e11143e785eb0b3e18ae18083588baf11242c380c90216175c01e85f9040e0d64189c7cf062517e623e83e703f653e423d869b00262f9485b45d78892161c064810b07e60c040be85d70f9e17ae02c810f222e06b22ebc10b07ce0df4103832d0a6e4cb22c3c4490192042c1f883f312c2084410c849706fa02d42bc82050512407408481890b0e11a43e78aca8b0f40743e793e88893032408583f107e6121422180cb0af216542d982890892161c2eb86d9138e0c8a2ebc21903122c422c3c2890bae161c14486c50db206b408988211206228c1d08eb48baf161c36c861d03123ac22c3c69f043206249f48a4b0d82438441088a30bd616e406a44498892086449881890602086c5258b1121c2207442983370f223a92224c69f0d8a1b647778fa729be3fc46bd977f1fe9110e064837d0c650c8e6f18d4f01a2366a087c3230bf203443dc40c98b6211241be81210192043c2d8837d0216121422190790f422a7a224c10f0216032424284490b0e240c22185d7031e1f3c0bd87a1230603140088b328baf0454a4e458788861192224c4430892240c232c6a30321112608785b10216032422183e704f2308c8c286731665043e08580c9090a110c2d883e707e60fbc0878bcf166652740088013018a09e433581910236240c54a949706a610f2087c10b0192121422185b107ce0fbc0878279236619aa13cc6232d2908f649f8d4b01a2377a087c10f041a042c0648209075e12941f980590a9a0fc41f383ef047a079436b817b0e1a05f40bc80c5089223a437a82a704f108f61068065034a29042a987551205043e08583af094a0324242854d088616c41f883f307de08f42c3846503c61e3c0bc810f2146465c3cf91408b0f12942a693e9030a46cc851423d8216032424284430b620fcc316896702361aea064c44302160fcc24b86d10d9a032459984a502160fcc22184970da21b340648b330d6e0fc41f383ef019618b49f4858709d2062400f8605117e1b6c11e85d70c55161e31693e9030a062498e84e927d218b40c48605117e161c27993df0d91161e0c48651086e13c4260878b152e161cadf9607055e3aea064c01100260124064862c81ab376c6a380d51cbd200e72a8d3d01aa374a364c67d12051a761088bcf041d12de7e18fcb0d42) (q (ReplayFast.packedGroup 6 0x46e08580bf07aa104c228866913e6046c0c880432e96016cb5a811b017e0f54209810b08a20424210820903b607e67558e371c9a0b9c6cb411b821602fc1ea841308a218dc48181f9023608f4692411b817e07e448193db1266096c08583d508261144234802104122a540628065023507e608580bf07aa104c228866913e506c621085810362178c0a48db707ba348a05fc10b017e2804089810b017e240cb3041b19e4a2b546aa41a59eae35641ee8f6282371c3408d41638b9215ba0a2c0270d2e172422e856f03f503e6298844c81e307ac20140878ec6021a046c3e309cd01fe171807e8117012c2b64029805202f40ca8421021602340609605206e01d40788d4d1a4200dc045907d016503c601480bd021601140788935056a09cc96a40f180520654022974b0036042c05e808d0182581407890370212152c11783950dca03e40b185b10b6607e40fd844f03ae0f6c10285312b6203ec2af8813050a558c2dd891506321cc4b238b9d22be1882082c0750bce06c4082814482c7007c0228237076d03e600f85ad046e50a2078c10900e6065481b967727460894a7b81db1ec102360848029017a06542a7810b01e203e4046928f052e0e4c1db80cb008a012c6fd8d2d2ae2058a07cc01f034a009400b81a7018a5d2c6f48d851c1e379444c8d2c81e316c42d680f906a102362a5810b045e019c078855f0e4e0de2033d6052326104c2708067079e031427380a302f6186425d86f7011a00f454a8320845f02f432b834e81e302f4065810b021200a46fd81950a9e03c4022804b1a5a0f6cab883d702c7053401e40f1819604246fd8c01032a152c2a783b709b21b740558d2d029a02deaf0803c815716ecba54029817a0424210810b0f9a131c0658029134602ac6f68e0f162a1a941fc8e0a8157042c06589a300e6355c6d18ec507f2022c01b81631eb101ce12782510c4100a605e810b098e032c084824901560cec03981fb0c6e00a46378962805302f403981fb0cae10fc1eb810b098e032c05581b3075207ac1d5854b00521fbc386808d8cde0d62014c1eb03ae07340ed856907d626840144073875602f408581a70412113c20b80730ad22bba039c0bd0216131c06580ab0412113ca7c8319082a105c98290c7034e0ea40f583ab032a2bbc08587ef01960f2401790810462073c0ec80731a5a356c6af8d51206e4e8c16982910d6501ce065810b0fd60ae42e180731bc2023456f8e0c80e740dc06880731b3233546dd40ab875207ac1d580bd021602ac0d38209089e431c98294f9082a54e419480f30f8a15a413887ef09cd02ae1d481b303d60eac05e810b07ae07ec05b843f0cae0c940eb81cd0ad20fac1b5803d0e4600a40d482c1045e041a014c54b01561b742be802901e10daeab895bf13990c963f7840b007a56fc2a88c8286433dbc7c983091e3d08ce4818002811f1fac3cc82b90466024c0478d84857b1f3c8e487d0857337940688d9c856b19a403e429989de0422132c6e3070d090625280630e4a23a49c686e91d7508de36e88f283f316c42d6823683cb0c942df418793a6252a08dcdb31f9635ac78288991e4101a603482b91c89042e08580c9091e042424183f107e6061c2b080cb023607942528d15046a34341be86a1004e34620f2c11b03f203240c3810b09061d1c2a583f107ce0fcc1f780cb0f2e0d6415682b520b2079481481fb21020af4266411b83f2042c0648483030e032c2b0848f0e8e152c1f983ef0482099414c811b06b10a662d8870d214507e608580c90906061c0658561091e1d1c2a583f107e60fbc0fc824104ca10f43168a95148a05f4a784265979e06240c2860522821e7cace4241894a2f3c11a41f983f2090212bc36b1bfd090606581090d32027425b824904ae2f5c94c965904825b8c528425781963fe470b96590c821b920fcc1092cd62a5434c84b6830f0324085848f0212120c3a3825b03f2061c12b8699151a0a641328321231a2a5474643218fc2248c1c88e8c85331294299853524920632132c0c90216120c3a3854b07ce0fbc3cb8359056a05f482c8e6484af061c0fc810b0192120c247874707e21a64084832104370a64372418782160fbc064856704b6123c24187470a960f9c1f993cd04ae539410d820f0d3a1294132818722821e845508a4102622a541d0413182622c2c27943a181960d4c40142998c4228748fe8a0a84cb12943ce959c8437042c064874704c907e608583ef0192159c12d8483091e1d1c2a583f303f24f3412b821b04cb0834232425782fa4f6c5e784a5192a567210dc5b10212094401e94e5041e1a74252894d030e032c8a0821b0f420cc43728dcc83f3042c064848f0212120c1f881f90d32346a0fcc10b07de03242b3848f0e8e07e427184a50a6614d40c6837d24920b543e54239866209920fcc10b0192123c0fc810909061d1c1f883f305321a64190903704ae08e41c886e50662190401e8ea51a8a3ab471993db135e081c7254391867625dc54a4239847229441c886e5104e4e8c87482d30d250e4696b8a508473152c1c886e50662190401e8ead1d16416411c8e4a8723209ca4193a28643032c51c429981960424b2c86991471095e73e87ed006107e60ca80c883eb4d8c54a8e9082230454b9e867d0ecd032612b81f902160fbc08882990216) (ReplayFast.packedGroup 6 0x14664c2803c8a27269401e44f982121a1401e4437886e042216cc2d9007906060c0803c89df25dc01e43a5874a00f2271ce3d007913664ae803c899b0c04547426b860209aa263c69f0cbd12ee180974e87db1a7c1f644b78a4a00f2247c74302110d7e01e835f0211122e41f803c890b1a7cace447fae16042223ec689021111b63a9803c88d74b7401e4469807a1c1c08444659cca00f2228d0590079112634f8a8487d31a7c1f444478d3e31c2222c30127310d5634f835488870c04a2f44418d3e428a18fc31f007910f636d810888771a7c539443998c600f220bc3011295105634f970e87e70c0453043f18cb204221f7d5e502110fae494803c87cf477401e43e3acea00f21f0d5d300790f5e80e803c87ab59ac01e43cfac8200f21e6c8e700790eae337803c87534a2c08443a1ab7e00f21c9c64f00790e46a92810887131a7ca734387aae200f21bec301254d0dae34f94ec86b30c04a7c43538d3e53321a8c69f29250d3e34f94d082ff05fc01e432da6c600f2195d3db00790ca68c6803c864b4d1c01e4323a49a0422190d12100790c661809112843b1a7c10e42b986021a6a15ac78900790a963c3803c85471e1401e42978ca2042214ac7bb02110a4636a810884eb1b4c08442718d9a0422134c6c1021108de35e8108846b1adc08442058d1e04220fcc60d021106ee3488108836317dc08441a9860208120c3c3010f1505f632e810882df1b2c0844163865600f20aec32d0079046e0be803c820b0c6401e40f784ea00f2063c269007902fe34f87ca81371a7c3e84001999a00041848cb880b3007c36e85ba8073076c10c402b821601643a38195018e005c01580bf0cae10544ad402b80b21d1c23f8195018e043c03780f70cda042408584210b2a199c0138a012cc2086407d81d7008615840ed81cd2e9616d43cd804f0df60f8408290370dca00ac7fc8ef31e223f6c7fa87932b4a0a544039050805700ac3508ef11b86026c787402b80563bbc6e08f0d00722f52082ce151c261a8470b4017803e005cba540bf80b21d1c063866d0212046c05f81db020a157411b842103f104160638059017e075c0ed811b01ee041400a804311fa239c0c39012820b01643a38195018e02fc0ed811b01ee152c08584212e960414104815d136202ac47984a900021cbc62a8be70a3e05220aec11b00b21d1c23f8195018e043c07b815d007a2a541ac8e0304ae3e5a0aec0590cda11fc34c80f70dd6138c05f8105041218dc0638747032a073408d810f0a96042c21088e702fa03ec301843b226e1dcc0ae8b2f163a13e46688c5b27461c246c38de3029237aa0aec1bb1de5041606380590e8e065405f81d703b6046c07b866d021211fc2a5810b1402256c0fd853129f202ac18086eb0c061a641f08ffd0f3623e414290e10632207425b8853217d02fe06380bf02ba041410c415d818e01643a381952e96006c2ae93db02b9041606380bf00b211fc33681090e8e0654087811b0462152c2b380ab0e621bac0b180fb030610ec37987610e8a01cc6f89037020a4e8a0b1c71d11ce1c3454a85a2817f010c05f411b818e03dc02c866d0ac2156c36e89330bde0642087c05b24425d2a063c0c701ef016408583930cd21584b3040c781ee016423f80c7019606543a3842106461874ae8881f0fe6043c81b80751a4600dc99e410f821603dc500805908fe031c065811b04324c8c8df81fb0a96256c29890d106020c8c30e95d1103a214c19b810f04fe0a043a38d8715e200dc0e781a881ef016423f80c70196042c21083230c5a046c10480f7007a095c6c38e0902de37aa07bc0c700b219b423f80cb064618b4104810b0e8e04240d881cf02c606ec22086370bba1ac446f887701ee235c2f881d9046a195ca3381950a96239c494817d01f610ec1518773163a2cbc2a384f907125dac8ca8c8d0bd227ba0ddce171e6a20b478840c780b211fc336854b021615842ad89332cc2096c29a86670cae06ec0638263003e1b720ddc0590ac24f6c01e810b2cc218dc3368109032a11fc3a384211a4a1714124820904ae06ec138829100ea34ac6948d2702de3472148ca2306622852138c68311124f0a0ddc421037609c4283807518ba34a469382e71a3909c63e08331140d095e37283310705094e0618a0a8353016423f80cb032a1d1c21083230c3a400440b881f215a20ec3f981a9206e01d499e8d22835337e46c38de71bea002c059411b84ae28ba05fc3db088d016608d890304e207ec32b8667052206a408d825300b202fc2458933052e0f34021852f0dba38da14bc0bf08fa06a40658d351b9203446c442718236240c11bc10b04e106a608d810b120659849ed825b29ca06a408d890327b600f40858291017e122c21090890f9e08da0d4c11b1206096c9ed80bf08fa032c1a981a9079215a48404291817e122c085892f0a3224ea138d66127b6096ca7242379f6a3e741828f248353016405f810b023f27345778083009901660d381fb15ba06a405f810b084227cc02c846d023e00f4765830921123dca08fc11b120624a208dc10b1902046c56e823c8237042c6408113023e280205fc10b017e0f5420984510cd2046c6408237047b044c1524237817e042c1ea841308a2046c6408113023f19a408f82f32a79046e481811a84632f9c60680d31969))))) (q (q (q (ReplayFast.packedGroup 6 0xa1c039800b074e157c02c974a803f02f400f8067041d007e05e802b0002009c01495dd000e032c2a580230086114c333925b24f208bc00f860d0a660f84079802d00c21e5c07b92b709cd019e00080070196009c2a5802900460734549862b0056041a013c001050e0c4c005c0bd003e00ac210826512de36fc7f182091dda11547974007805608bc00080bd0a9a58148c9921307a2199c062802500cd000614380010626009c00080bd000e0e2c03c8086800f00ac00f8fe3017a36fc0138421039a075c7768f0b1f1200dc2ce903d0292205c40f8f2f215a20ec3f980b30112001c00582b906ca3dd40828fbc804f009c04780bd00563bb400f84211b7e3f8c2ce81491e5e18bc1ed4027804e0004a26802b003e0b1c017851b0465009e00080bd003e0a1c0158121011a53bc0138476811b023400f808f05ea1da2047c00102c5009e02583b70b62484c013408d8002007c143802b15c60c4c5944023817a007c015845324f2113430088f70a72034c06881b7080a0034104815c8003513405e802b082650142268667011a01141bc85650046023c06b80050001023e01580bd0826113402288ff0f620654ba54001805602f4209844d011a0114a02866706f223fc01180d703ae09142b180c510ca05ec32b8667289e007c1438447017e2a4c2b98467219209fc0004023805602f4209844d280a199c046804506f215942b188ff0cae0a1c0478471032a046c0628023004a1694327820f072602fc0029781033604ca047c02b0b850236047808d005602f4209844d280a199c1e6811b00961b1a046c2870056040422480bd0bb6501406b8245000a2a4c0464101817a501432b90a4811f007c01581eb1089023601580bd003e0fdc046847103d600ba046c0bd003e00ac2108fb71b623c7c1738ed881175d641444087805608ca00fc087003e02f40ec8218810f007c04381d9017a007c0ee802b192100f63158f80803f04240ed80bd005600f454d80cb003e043a01ec0bd011a00ac087803d2426170c00fc02b017a484c2d48413089a02341178287020205bc045853502f60314008801f00c60f4432780670b920fa2045c02b017a484c2d48413089a022c38e403d819600ac117803d011a042408080bd021e05140a686070ebe0dec20d85e9039e0a1c0b784c120ba0a141db86f7011e12ec229414d850e00aca7782210a9e095c065814d1a59043e4b58101050e02fc0464101807a00ac7768421017a08bc6df803721ea207c3f9810101663cbc04481a88213023408481df054a00ac2b184db036659dc0ca80bd043216a430c85c92326043c64842a583be042401580bd0716324402d88870f86055448141df821200ac05e834882df152c1894109817a083c05e8651011a00ac084844d02de43ac014416f811a058e143831282130d6401e408d807a0234015816f017a07ec1ac844e811b02f4084403d853602f401e81df041202341f5811b00560a941f0816302ba00140e783c1089a104c04743c18b52195c375820902ba0a1c21f80d90782160c37883ab149a1daa1e0c6570bd10a961f583870cae00ac93c82a5009617a4463915712061d7c3f881b283bf00f40ef808c86933d845678dbe83bf0e2c32b85a90bf6163a046c3eb023600f40158349089a49e4209808d0412073c0b1815d000a023e01581db028a023c006408d80560d2493c83e1089a14ac07c838707d600f432b85a9078218642c185cb0b9e077c03c80430156137c05b808d0abe01cc7b043c18056496c1d383c10b160f2c2cb43c1849e09441ef8287138a00ac92d80fb1366273461c83c90ad22664201855f19210e9e01584211d8a42247aa4349870e00f432b85a9050e10fc04583a722160d2408d802b0a1a0fe41d58cad17a62ed21a4c03d21d6073c143802b00520f0201ec28700564c14229821903f6076c0c792130692032c014803d14e236fc51e8d78807b012c2d6896b007a0eda143c2870535040e28d817f0452040a143c02b0d7e0a1c334921313821964a2680288cb300ac33486bf050e113c96a871f01361f9a200c1eb0801194605e8218805702f401544938792101a02cc69f00b10d2634f849282132d7c08441458d3e0512014c69f00510af634f82bc82631a7c098403d8dce00f2180c3010691193e34f86dc82ef05dc084463386022e6a0dbc301036d186e34f861a89231a7c24841ff8d3e07fa137c26f007916462c881088a1f1a7c28745058a0a042224bc69f092d18c6582803c8a7714ec01e40cd807a033408446198d3e5042244c48902110bb618082ec812b025408446178fca04222c7c58f00791836584803c883b107401e452d8a5a0422301c69f152117f61808a3f02110e161c2803c8bf3225c01e45f7900200f22fac7b5007917be18094e48bd71a7c35d45e3860220e218bc69f062d175e42381088ba70c042fe40a78602029a24ec69f0939011e023803c8ba31a7c592419b833600f22e2c7b30079170e34f8ae6893312640844217842e00f22dfc3010be916de522803c8b3f1a7c5504587860228b22c0c301135515e64fe803c8ae70c0451843f586020fd2013c69f004d15be843803c8adb1a2c084455b937200f2111c2230211154644f803c8a8f1a7c3e4453d92a60422110c69f044114ce641803c8a5f1c540844525aac600f228fc7710211) (q (ReplayFast.packedGroup 6 0x41e0208ac301ce29bc000800b0a124b6c133855481cf0004073810300822b0c96d8777001614240208ac30aaa22a445991a481cf040c0808749001604d402089030322250c083870502125364087811b0726080c07393e92a2a000c38780ca821f002c09a804112060b4c19882db1cd9042602082031d6d041e3bb800b00822c7c55b41038202002c0838109020601d41b886092c35042600080fb00160b4c28481350082240c56192db2422155403a88a5155622048a7800309a21c3c55a86e52461041e07d81070002002c0208ac325b64534537410781f6002c1698041200e2adc2f98a668203002c03782d3020e03ec08080411586040e00582d301f6040a083c00100de002c16985090082041c56192db0aaa22a455e88b322964854251929d0eee29ba083c00b00de0b4c0839621038622a4459914b066a134c94e935d0df620cc5334107801601040378ab710ce0f1c2a88a688207002c0208101200e2ada080c00100164b6c90840f98242042c25f40cd895623ba047c00100825d2c1ba80ab00b62cf2046c60903f20bd43b78271043101b60c490e4803b182484a400b8016007407c806d011a05fc4638113019902360478041168a023c1a083310c5618247a1406d800203e40208aa50a92023c0208969158201b455b91850df6023489192031201023600085112a6a461438c8c81016e012404b808d09ce0a6402080c9016a040a046c17f094a13a415a841d15b61f1a036c041158201b404780412a6101b6036808c81f300040478041154a2b0c1f791e315822adc27d80f90bea02f437d8a552a62203c53440f9a3c6010455b808f21f6244c2f8811305e60a2c572808c81af031430740cda61e0bfc47780cc803b007400540bb80022c6a00ec0010176130400e80f901ae0404551945714c5040600e80bb0982402c45385f1020e04045334107914a43bc07c922f011d035e00e80d681f3000405d84c107de2aac55e900b114e17c4080401d81760bdc463851d011e044c0968741053e06f400e862b246e275c16284e911de015c15d843d0c12086205dc1130176035c549855a81af2e7404740bd8226154205dc0bb0a02023c08980bd01ae0cc42ec8be881af000405e80bb01ae478c9548aaa81af000451b40bd800202ec280808f0226010405e80f925b6155445288a921de22ccb8a92650ef6041c21b83d50bea1bec14e855b0f2e291c4a289490496035a083c0010a024b6c2aa88a70be22aac55e810185e60e0404640f98236010464086d723c60e5401380ad2016229c43d9735201102f692b80bb811e02f4000808f1552402c45290ef022603e405d8ac9245e29b42a880011552023c80588a72162150408985d9224502ee000808f1552402c45290ef0a8225cc21b91e307aa05dc65d87a907e204e455d8d0304d624dc37d90b70e8a40c405d40f98002023c554900b11622184453887b114a43bc4b9897512e2044c02082030f1a10dc8f18abb14b2092c1b682cb01f205fc1c383850cfa02d428d822902d503e64fb97390c561cdc06bc0d705221b0c29690c31f71035e7a78f4b218609d47a640bb800248dc16e812d022613a4020851b0176525c00e825d0af902f61a38a58811f010404786ce8123044cb65867d0321023e000804112ae287431080d70a82229445388a9110217c445980910a2e0fbc37c94cb0f7e1ccc2808a0b023617d415186fb23461d3c16585dd011e193464081150a221b5c56d807d02d5023eabd9031011d024604880bd2e4e1be205ec0bd0d6602443108001022a28742a087bf0ab502f606b88a521de3de431040918002035c45385f1143a193404886f927a6023205dc54d0c2e1c3c163848905320ea424780bc8123000406b88a923ee22948778881143a1884a658f7914161acc04892fd01761c0a048c51d0e1e024206bc00120162872045c0010a8615044ff400b86b601044f580411206002c1f7800301ae032c81b808b1ba2377c1b383771b9d035e020890300061c3ca1188a521de13fc00583ef0e9200a407b891d1242276c4f8824b237a0c6c08586091cae398c39b87390d0e0e6413a92531cb5002e02089030006002c387808b0496276a005c0012846229487780411206000c1ba80d7005203dc2a0891f001627bc91f84f9044611a44f840f78002279206bc6090082240c06b82030f2e472a06bc041120617e40008041120609dc96d800a8117010448180cb206e37343618dde8083065402081b906b501060008041115e2872020c0d7064622bc37c85090082158c14a80f70a2d010602080d7064607ac285808a81ef22bc06b83230df2010480b8620808301044578a0a81af22bc0008a1d0082282c33080d72db6188206bc88523ee19841de819506b6141c03a8ad12b76558432640bdada2139a048c001025a0b1c2a68091003e217c3a082eb120a011424a881a816701bc282408f872a146c30b408d8c120dc418a408b800228743268545072e0bc425886fb09322a1a043c00100920ecc04b85b32ab501e60f481e100be5d2a039c3950bba0f7458782691a8d019e6a582751a8500ae00094b880530d1c4ed402780022aaa011c17d0431007e17185e480175b1c4f7400782ae0b740454001853600ac05e8001004e00a4229801f04121134ad895dd000e032c2a580230086199c07c8195045e) (ReplayFast.packedGroup 6 0x5428b8067014e402c45488b3002a0fbc04786b3001604d4020890304b6019c0538073003a1bec00a89570c9a40c491b872706e200b4304856903cd029e0008015143901ce03980150a2d027e1e584be811f007437d80150016404437c401f8002010400f408d800224e2045c20b1b422662039c72b0039019e00a80410d9d007600a80410d9e007400a800b0116023403a806700e6484485c864280e7019c165950480cf01cc00e808d00ce002c03a80150a06022c2aa88a9229647dc04782cb051603ec0a084c90c1241ca047c001001601d400a88090c86049c50d8397141101ce0058135008208cc000801d011a019c0058609014e01d4020801501160324039856d03c20b2c4048643024e286c1cb8c03141101ce0008041011a0dd42a680c9001604d4304801700e6027c0dd8205046a08dc2c085b502360eaa039c001011a002c09a801d01725d2c0308041002a140c045855511621ffc03a80ad01b60304039837508f61034046800b014e00740338075002a140c04585551152452c8fb808f0bba07742648a28811f00040058503002a022c2aa80ad0c12229c43d8135008202740f08637059610d44f18a1b2f0a270a039c001008202341ba854d003a032400581350c12029c00b8075002a022c134827504e22304ba5806100b65a540f085b50596297c908808f01f61d94261840880cf023408080a700820054046800b026a240c00180c90c1201d4281801d0116155445887ff1a9600842eb80671a7234fc05689c521ba01ca080c00b026a010400a808d1206000c30480750a060074045855511621ffc08080211a6e019c69c80ad0ae2036a080c041002a023400581351206000c064860902020074081847d18062a1a081c041002a002c09a8903000609a413888c12e96016c6e586208203010400a808d001604d44818003051a01d475b8d490d8609a413a80a71cc23acc7548e3f0b72089c66340a7801604d402f81d123825d2a04ac0150705023600e808d002a1dd428b408d814e1c3c080801d002a022c04a800b0a06155445290ef011a1ccc3d58ae91416002c2818015003a022c2aa88a91166229487792650e66229c85883bf0216300c4d9919126ba326c406898705960c1c0638b408203005400e808b0e1e025400a8a0b0016140c00a801d0116155445385f1077e042c67a810f1365029e0058135008208ca04ac001002a28ec1df89c2811b005400583df0c8e286203fc27b0a45007621b87a70f0617f41eb4015801604d40208903008200541f7801d02360ca42fa82d9065606ac394871704fe4afc2328207074a07140d881e0803b005421b878d00fe007401886091c5a1684ae88821119a191430a832680ff005421b807f012a064497b820704fa023204ac07f002a10dc13d828123f204040c6407f802a096c21b807f0502248a03fc015086e01fc3c6818b25ee09f410880a70c56000c4158275088a3a2470d8e2f1d163a34462906f10c5007600e80950c56342204ac015086e4bdc394818b02f214e44a181910e4e096c04a82070c5618d44508c78803b01fc00a801d0a5e1b0c001401d821a01fc00a8437001604d43048a1f11de000c13a801d0ad207a2080c207011b18ac0cf407f802a10dc3d28cbb0f523a0c411894304fe4afc73595cb0612081c7264015802a01fc04640e7acaa067a046c00126be05e429c832d0082002c09a81f701721824001810b1a2e136c1e5807506ea0234a9183910c56472a046cd4b04ea0e443c781e280ff010400581351205007e08583750796345a00ac015157a000403f808d0016140c96d8555114e17c400a80e71592296c0808647003e2ad2046c001002a2aaa00fc0010a0a007c0418395216e42ec2d9808c820340c493180b38df6023607d90e480ff00540738041173201fc0808b5280ff0054005804100fe02345cb84fd165a00041a280411716002c09382cd0402092c5c893ef01661352046c00100fe002c09382cd0a064b6c2aa88a9229602340a3407f8002002c00a80e7026a01045cc87d725b61554458886117962cc200ac0e70016010400a807f020656041dc4103802a2044005407f802a002c4088015001601fc27e800b0246023603782fe80ff002c0208b2304960ee2011c79702750056000810309d2002c09a810703f20bd430482ff2eea078402f80230e26023400a84ab021a09bcba58679161a0cc431996550632061c00f807f0bfa181473c408d800207e417a860905fe5dd40f0805f001604d402088ef0432084c03f807912061c9a03fc1f905ea1824bba82ff03c2017c0118713043210f428f82e3011a01fa011c00b026a4174512974b11de0b8c0118219052e119a087c2ff03f20bd430481e100be5dd4872847f144a18444e6873f0e7a174c1af41078206039c005804116a22d3cb1088a7116217c443086090082080c57b800100822d445a4800b0496191c1558f61169a0b2c1c0870e8207002c09a804105b60404304890313b904060fc82df0c125dd42c840e7820e039c080800b2c4222c443082d30206092c5ce836c8207040c07381070202291c0059621115222cc452884305a6142409393e70bfe065c0e141018202041c0058041021e04cc0da8a5482671cd4005812705a60cc48d8833d05ca215c1b88843276614f2087c0e7008229a2084cc6506d1))) (q (ReplayFast.packedGroup 6 0x34e08580d3048e08ec10483671df508ee01b80c10b3a305c10480551ffe262c40b823b215a48a414682310b460c240d9965508c60c7a123c10b01a6305c1048da481a7305c0698db7035e205c856824706ce367a136c5ef066d08160c3817d040908ae7e380050c39087e241822a802b087c00a83ff08be22e210fc21f080d081610291d7057108de2d8823703ea126a10fc71f1afd02560f584830129064e2988859071105be7b08eed1af2073ca6d8f0a826f3cf442a8f44820f0f7c08582c715f5025616383da80830b1c1ef403b804e402c45888610a9e0a340c3809b00820afc1db836d059600ec3cb80ba80830a345ce403b851a27bc08991e305162aec14184170df640c407a821e804f00ec04a802700820edc04640418686019a013c027012a00ec020833d030e0afc42480f6808300ec14680410bf2212448140bb8b6e3d4a04ac08f008300ec0c38041032a03dc14f808c808300ec0c380410efe2e4c0ca8107026e28ca020c19504da041c0fe80ba807700ec02080f700e706540474041828a00ec07b80bd004e478c09e84f7025a14fc0c380730a3a0bac089871f2b4645ac0c9804080e759fc04640418a9e1e8c3d3809b0c6e147448285dd070900ee0208073012a009c1f5803b01930b8c16f871f22ae241422f83ff0b2627d43d3403b8076032204ac073012a05bc02cc7b70735002e02c800a857b0af4005421b92de002a000c00b0002086a098c131001508e611c800a881326d400543018602002a1f8c64f00150fbe00094ba849b0934005426184c2002a1f6c8d10015025e000809687d7000430d800a87d3002c000849083ff002c00081fe87c30004287800a87bf002c0008496845b08b400543dd909a002a1d9c00107650ec600083b087b7000447243cd8c32002a1e3c0010d7101f6000807c8457000411543c180024f521dfc00b0002180a1abc35700150ee600580010bd50c5e18b800a83fb07f400543b7a18a002a1d5c49d00150ea6434800a874f174400541198232002a1d0c00b0002167a12cc25900150e660008578872326f4005438980024f321c2c84f00150e0e2a3800a83330664005437b9106002a1bcc8cf00150dde8af800a814302840054375959a002a1b9d30100150dc6000883486d721b400543698002196a1b3c4c700150d96000864885c30b84005435f80022a24005435980020dca1aac3ed00150d4e546800a86a331bc005434f8016000424243498996002a1a2d72f00150cd68b6800a865b414c0054323a11a002a18dc00108a10c6689d800a862b2f5c00543138892002a109c00104250c26a27800a85ff2fc400542f186aa002a173c46f00150b96225800a858b002c00084408573262400542abadf2002a154c43b00150a96471800a8543569c005429f8e5a002a14ed37300150a6e000949c85330004ba94297a1d2002a14acd8d00150a46b1a800a850f520c0054277800210540054275adc6002a138c001262109be000841e84d759940054269ad26002a133d65b0015097687b800a84af0004924425180025752127c00b00020e22125d10d0015068e00081a2846f0dac005423580020d4c005422f80024c72113c00106a2002a111c001069e002a110d2c90015087684c800a8417343c0054205a476002a100cd0b001507e698a800a83eb002c0008c5283d321fc00541e7a3be002a0f0d3530015077e0009392838b4d2c00541c3a33e002a0ded08b001506ee853800a8373223400541b7843a002a0dac0010fc106cea26800a836319ec005419b8bc2002a0cbc5df0015061e128800a82fb1a0400541778cfe002a0b7c0011695058e31f800a82bb18e400541578d4e002a0a6c6410015052600090ff0015051e00090b6828b0004531413d80022a8a09dc001143904e6000895e826f000449641338d52002a091c6ad0015043e2f3800a820f000451041038d5e002a080c24f001502fe05f800a81ff0c4c005409b8136002a06dc6b1001503260008af2814f00045014095800244cc5554073800201ca047c001154902360008aa8808300040208073955201c6005948300cf00045274041826a000c013924b120500ee000800b0d0209445a385030ab244ec45588db0d5a18dc28c401f80021d0417489050fc202341548456803b42940054015a6921c4422f81388017005400581350082240c03380730a0600749af853903ee02b490f88b10ffe000c085801f1a2e1c3c26d807501b603041c8862b03e9007600a800b026a0104481832c802b0004033800b026a0104481801d0df6005450e864d2062000c38780950002005450e864d00e200ec19d800b00ce04d40208903003a1bec46980fb032202b481880030e1e282c63e850300e6487c45385f1114a22044218543179a5a349d69231026e04f42de84cf096e0a843594071800201cc00a8a1d0016019c09a80411206007437d864d11a603ec0c880ad2062000c3878a0b18fa18ec207899b073a03fc07e849f12b22554281921f114a220445385430ef22fa4185875702ea023c5e693ad246201c42e084cf09421f7a047c0010016019c00e86fb002a193450e9031026a010448180030e1e025201dc00b00ce007437d81350082240c46980fb128615bc13e84e3032202b44cd83a120620e7400188ef0e1e032c04a804f1b922f3401d8dce80e7) (q (ReplayFast.packedGroup 6 0x2e431080cb036617e41c980c318120c8400482ad0a7501c61c180470c9a01d437c800f072e151410e824b25460972033c4830565009e367800f026a011c1c187d7013615049f588a710f6019c05688c9187e30f401386b480cf003c023813507061f5c9f588a70be206340c8836301f61bec1fd864c808f011c001810b0f1a18ac5498e791d0a0ce4428906d035e38ba023c11b05460cac10b8518804f003c54985412e121be2007c13b001e009a01ec51b078d003e09d8047001e023c1218144801f011c01e800f017a240a023c0470276061c0ca803d098204f41b880f709fa1dd45c9814500ce0ae448985f1096d011e046804700e204ea023c19501ed00f6039800f120604ec1988195011e150c191833f00cd003e01e878d0006042c1f580ff001e3a6201ec13b007a011a039c13b007b0d04198803c808f02441958073014e04e402340a78eea04ec0c38b9302890246048832901f604f40dc808c8123142c07c867480e703dc03980e70a8604ec2ab88a521de024415c80a68123231c04840e78a9e1e34101800307d603dc09d800302163a0c198878d0a36320411e8cc1022605fc33e80b50452059a06ac56911dd0286b5d8148813f028407381070f1a0354073809f040605347c68f7f066239dc6648ccb01da09dc2d482b50c4e046c01291972a7903b63c680d5013e080c7c5809f01aa1e3410180e7029a3e34767819b035a2084451881f21fa043c0cb80ed030e3e247a0810b04463e140fb803f044e02a47c840ed81aa1e34101809f029a3e347c480ed1135027e04f80e70142041e1028b2a813f039c16782d301aa028408389eb0f1a080c5348113017a226c198809f1f45041e05080e7059e0b4c11c89eb017a29a2076c121013d039e36780a18a92039c9f688a91166229c85888a521de14040e180e70a0202843c6820301aa18840a68187070a177437d83912e9a3e347c489030216027444d40e794b2028680588ab11b6028206ac0d5029a1e3410180e70d9e03b401182cb0df219342a493ed115222cc1ab870526ba3ec439a815b1eee031c35940ed8f1a046c01180ec81cf039c37c878d01ce042401181070c990426367877902121c140cc4109895a1de43c6832f150e0662083c549059649d409083cb0d9e4fb40dd88a881cf0b2c07340d5840a0352076c121013e08bc7f440e78662080417f890d10c20b6c08440d585b6035407382f31409039e06a8af50eea061c5c940d5859615240c38557116221841b682db173903361ef80eb058e01ec0a980ed019a13ca051c04b07650006065800106a606cc707409da26e33741f583ca804b060c16240238046076401185ab05ea13a4140827d077e0094101809d0e32039c108809f08ba102204ec0250502008c2d582f519161cbc0ee82f309525abc48183bf016a16ac10184e927d20dfc1aa8002804b0efc14084e9004616ac17a82cb004a53641138c8b0e5e08441e681dd03a60b6c25496af0dde0dbc05a81eb043e0d64131856716220d7406a809d030e3f9c53b8dcd1a7216844e8409d8a2e1be432686b3014604ea012c3bf00460bd417e922b017e4a3a011c2f5017e02742a5802305ea00949478563044e135c140838703f654b41be821a804b042c04e802305ea009414091bb070e536411381a903f50096011801b00260094140857c813b008c14094690321008e14082f50046080c274827d020e0274073c5af044e05243128627182e465c38681e4813b080c108809d036e039c04f8c8a820f008c17a820304fa0b6c10381cb03ca595410181e5023618340c58537000a041c1ef83eb013e0b1c64583ab08f5041e7088eed1e5e20b4785409f87d6042c04f40238a960bd401185af044e05243128627094a01ac0d2402385ea008c0eb8107016a0b6c0e44107816a152c08d832903a202fc04e810701ce042c137946700d6322c1d540e79fd23d840ab8fe280470b6c13e82f501ce06141038022830b152c08d81d103c6084405f83670139039e05a82db04fa152c17a80e7030a06c40e481d18b5e089c25282c483930c0410841b1840e595405f81e481cf0b6c13e82f5034a53641138327040e039a0d2c2fd021619d20c9c483093505560758476820f32d468681571a2903ae1f5810681a716bc0a440a38e6a0a72032c59b0746228c1c685b90bda02a437f88bd03622ad202ac2090bba09940858f571d8e16747b385b9182e369401b8f49196a32dc02a80651df640f440b881d103e2084856885321fa228c5ec8df106ca028c12286b5077e3da419b80a92a3e0692054c3a30e0a17b202ac2091e923b1c2ee8265196a32dc60b80550026028c0548df10c5a03ac23d84db09da0b1c1f58195015501561048f491d8e17741328cb5196e305c0d385ef01a609c4ad8836508c254e46f8862d02aa010c48186130aba01540c98079055e0a9c23540d38412305c2f78cb5196e1ad41df852480cb17741048265196a32dc069836500ca09140e486b5049d034e2ee820904ca305c6f8862d01a603ac5ca8c4a81d707fc02a83de81a7082460b8da5006e18b4625824f0f1a074202ac0d3182e08240758efb00aa36947b38037047e262a075c54b01a6030460b8209046218b46d28f67006e16e407583bf0f3e1e3482d81d18b3a4ffc13640eb8b3a1774a3580eb1042228c0e88e670bd9) (ReplayFast.packedGroup 6 0x202c00640678002065403381150586435415e853f02da0f92033c0210c9a019c80688a521de07143104067832a1b3a02dc00f0a82103c1054059801e1dd42a4814d0f2a0b440458900808f003c3ba8549029a05540af8769288a1bec398902f0f290116332871b0f4d00be1f5821507bd008631080210d9e003c000854104ce02f4359400180020d6a010c001051d007e039800e801b0ec405185770b5a16c42d9952d03f61e9c0db80ff04350026017810b080d0006000813512060022000c00f011a145400680210012152c00f8507000215840ff810b008e18dc02c805b008a1dd417a96bb0772076c3b4834b0c99016e11a8135002e02e4106974b07a2016c02f82790ce1011e00780010012003400f85610216023428a8047031212fc03391c70c99019e033800e808f003c004800d003e00042b0808d0a2a011c033c14d0089011e10c800f238e00e415889b103ae1cfc39e8a830c9a07ec3b48fc70e4211141d24001801a04d4004801f0002023428a856300ce011c03588c100f101ae007808d0e9200340e68045029a00c47c38f071dce3f7c923881d1096214c16b8333052618ac7dc40678ebe01b401c4001801a04d4004801f002e0234010854b046a019c0ed85e90b520ee431286230c4e01ac00095231679019e0078637003e141c0468515001a01bc010854b026a011c02285490eea019c03886b30e82241437d80d30f2a188c313890b08e621dc2708085015623f43264071808a1dd400f808d0e76023c8778070811f003c09385490c6e2014480915501661e52023c2f50119007e04685150042007c4b5808f008e1ef4000408f801a15a4041808d12d6007c01080090a96158404782f52d75023e0a490470b1a154c1624047846e000200fc01f008b008428b401f811a25ac00f817d0c41007e007800d011a1454004808f0ac202443de8045072a0b1c4ab814d1fbe33fc67e80310e92152c7f28047081a11d400f92f91dce3c1c2ce81bf0359011e00789570eea15240a6808d0a2a152c217804710f221f43d587af102a2424398830702e21e54279903b0df61712048c00f12ae053467f8cfd0eea1524046854b1416103c0bb827508b23f9412481712cc640ec2ea85830ce1023e007808d0a2a0034010854b2cee120c1fe851706be282c2a487751a2634547f8840f02ee09d422c826902e21044b31408d81220234241808e811b003c01080bf011a00241af80910aba00348e380f90c9902460468021017e0d7c7f4408d801e008405f800d011a193410980910ac63f4c1cb81ea8123003c0478021001a02fc046864d0426089c2418397150e3f72047c6f9001e008428b83351415023611a850b251e56e40d180e9013901666348183069d003602c80210012145c1af86f90eea1454006808d011e282c4b58598811f003c2a4817704c20e3c12c408d8ac2120c0468a0a801b0d7c28b850700ea003c260864d072e1d7437d808f001a35cc6b6829b0511023e2b0810b1add0166007802100121d2405f8517044a0cd42ae810b1416120c1508d170c99008602c8383011e1be4010806f00ea18840be81010122032c0d982531c1d024604a821f0bba24dc0de834d0235008601081010c41008600780590df2023c1c1864d09fa0084293840d081e282c04880e301c2109c060860f021e08b2048c00f0e661fd43fc90ef23ee1eac12e867709350086007800900b20e0c32686f9011e1e3401080fb043a024407180e10162030c19c885120da43cc76280a71a99030e5899471014f076c310809504a50246007805900120e0c32686f9004203ec10e8189011e13f43fb87f90ffe17c48a588e107f6050c0a0813f0df61acc26882cb0e9a1494110922d01b6282c31b80390129008600780590706193437c8957011e008405680e30ff247dc8a5825d09461acc415923701aa0032010c00f00b21be404783830c9a151424f83872a72063c3bf81710a520d2482587fb141644bc010408f8012158402c83830c9a1be4399809100ea023a048c483141605dc31081b30196094c70b408f801e087412582ab01f61bec165828a802b01bc03a8014808f003c489891710f6236c2178133072a2272010c60f08ea01d41dd83788013003c00480210e9202fc0238073813e145a023c00f27e2159c28b864d054207aa010c009008e01cc0478a0b001e1dd42a4840f04ea0dcc124825b10f20e841f680ad032206340108179008615a4016408f8012145a046c00f0eea15240a682e3081e09641b985dd10f224042178795072a1bec6bf840680e7011c03983e9000501ce023800903fe0c4a033c00f14160b940bb86cf054a0cb432640478df2003c00485170eea011c033835f09821934262887112262b44267807186ee1882023c00f0a2e15241af86cf0a064fac45390b10f2a003c37d86cf01fe145c2a4800302163a6467a864d072e12bc023806f07fa3fcc90840478006009e4b580ea8013011c37c800f0706009c004864d0a8a127c0c6817106561dfc1bd819101f6282c0338075043900260078027008e0e0c056864d0a8a01c427e80670df21ccc4ac89551416103c004877f069208841b981e902e205d40b983c5078621e4445815d02c6062c81680fb073e522c1fd4009804e01c40338a0b02ee255c0f5854b023606ac1e48329021a0a8c08d8a0b12ae)))) (q (q (ReplayFast.packedGroup 6 0x20744298337060a18ac7d940078002003c0158c81000a02b40ca81870a82155cb4689bf114e22ac060806f0be2236c003839707023f4c17b809a800f000401581130062061c179884925d62aec23c867707510016018802b0a9a330408991e3070e54e4a96874b000a0ec42bd85b3000e0a2a002c02b0a9a044ca9695390e96015c1c38cc10b0e0bcc5e384172ed213ac2be80cf0382582c00284dd059100c6015800f0012065456185410aae22a40188abd230a320426086fb072a07e45644031801e00240ca8ac302261764818402b801e08cc0159291249600c403a803715760e5c0008a5912e607f457c8a6d05b600e43158d6900fa3eca01cd23702360a8c0638393126e11b429d403780022be414a40318002276c14889ee8057003c0008009046600ac0c3854d13e2296c55e8075072e00c4564851503fa0d1c53788250e820b541d88d6d1f6602ac315811b126d00c600082d30556134c0f3402b80120004a3384c10242021c4f88a5b15920e1c19f82948043003c7d98fb9085a36c200dc54d0042006c0624021802605ec052919704a1006e008825100561b8411b40098002003c1028001001e01ac0a6801b0472002405680210312061ca36820700ca016401887f710f6182c21986fb072a337402a8a52806300040c380e301be1204a534021801e0004004814d003608e40c38e5d1d3a081c0858e331c963a5c01f9597102e41fc0f7965f0fb63ab2004c001001e006c11c832b001e00040a6801b006208e4035854b00ce08640fd80650012069c2d280371a2a3fa4085855d1fb20e1c4e6804f004236a41b08fc704560c7c002803900be09bc4b280e51e1d0086007814d03b2075c58b849280130004007806b0ac2157c004814d19fe019c01882390a961e3410c81fb034e16940108e7300e20d847dc831b000a04144b2828301a22b6408e89cd021a01842dd90cd02621bb4541961e8043003c0a681d903ae00847ef40098002003c11c81fb034e16941c380b7023a273405183c10ad20f240044071801e000411c814d006201ac1428e7306c204147dc4067801e01ac0a68dbb0ac2370a032c00f00d6053477885611dcd0166007806b029a3ccc2b08f2880ab0004007806b047205341948e270ac2251a00dc78d049e019c03985af00d616c466e85a90b2a15fc03c80550412083400d856100b201947798ee31d863bd430f85b9071a0684038882f0c7a22dc37e8701164d0196007806b19ba16540328817103e208483f90fd114601c479a8f371e4a16e401f80a90c7a043c17740718002003c03883311b5e3ebc0578bba80e3003c0f781ed015e3712032d03d035e36da02cc001001e061c6e08eef05ce3cc405784b92871006e000800f00d6061c02c855f00363f847e68ee51e4e0b9c042401b800201ac66e801b1da63b847748ec11dd60cc41c6861f0b7206840f7882f116e1c04529401b80d606543c6819d011a022c00d801301125d2c3de81ad102e207c410907f21fa01c40f68f2b1e5a3c8c01f8064811b000434688310c9623dc7e8833104aa50e2045c1cd03ae000482e81ad15de205c02790ad20fe2e847848efd0d563bda02ac001001e01ac03c818700e616a42d8857f28e20cc408d8937011a205c83f808f03de022c60b80550ac2368c7ac8ec5080a02c404885a515dd0246027805f13163be202ac0551ec5023e0358f670ac23d72046c06b011a15847aa81af1d8902367ab81af1d8d022e789806a80f3000403580730b621e340c380790446305ca398e571c82397c7158331010b09540d7407980e20caa039c0710f1a052408d824f0b1a18a43184071801e00040c3833104022a4c8e1406d830e0002035c06b0f1a0c5a02cc0591fd501ae3c680ff00d5007e00f83eb001901ae00780010662027c08d806b05ee01b40078001029a1e343cb8b9d1f8e0f8c050406d800201ac19880bc80d7003c00083310236061c0a6890317023ac2033c62300390166000800f030e3d840a68fe9041a36fc05880af1dda08247978fa30662187c60a81f2804f0fac0134047838e06240b54041a016003a012c0ff1ec100862ee8b071061007e1f58040801b146c3ee80088003003c010806700020654006806b2caa1334036854d00e203fc28b801f1f7a33cc0a682f700b2042c7e386fb008e5aec01291cf00e501c60078001004201ac2669655032a01c47de810b190219342a280790df25c243674079800225fc038c001032a026c4638071021601e43ad87590e7e1cf44c184f50b6901e60388001032a026c006808507fe01e2042c0710002065404d88c700da1534006851b019a1c7c2534079918e06543af876308be26042c984a9005e045c27540718002065404d800d00da0b1c28d896b07b501b60388a0a80d70004006819500d601b407f896b23e101ce1fe92e280db00340388a0b058e01b2038c001032a008402d86ce80db0004006806b00da1d04096853f0a365e04022807109d213ca038c4a90e3e2602036c19508be26dc8f8871f01fd01ae0078001032a01ac010400d801e00040ca8021001a01ae37c86cf0e6614042a08a9327790036000806b025a0bac0068c81061a162404b400d801e00040ca83eb00421934006839700da2a4c7d9406d8c560082035c00f000206541f580212caa13347de80ff2c8619341cb8fb3001b) (q (ReplayFast.packedGroup 6 0xac16587dd2ed226a40b2401d832a000c1f5851b00da044c0c88167015a01bc063401b812e001c28e82d900da0104458886100560b2c1e7801780da02b405c80b50cfa031c037804680230b840d9862b07be3eea007c00700da1edc05d91330f2d00362418004800f0044003800d07d6001406580a701fe3842006c0170202001c012837500ea006c0028085012a007400685150216345c00f800f0ac201e2012c1950069005e0ca803500de06540808007002e0dd400d8005004a038c0568085012a0074006851505d200cc3a0891711b607842ee82b10eda158417c40338a2a0654003854b02020714039832b070e1cc42b08043136232d40554025800e1fd43fc87ff21de47dc8a588e1013e02dc00e800d0a2a1d0417481e100e61774267876d01421c9400f4007804a001c04881b30196029caa9402581fe012c01f8025000e0f7c0468f0b1fd200dc77682492ba2207c3f481b31fd6086c1fc81d902de35e47c4804f0066014c03b408d8096009400383df011a07ec5ef80a71c2102361ef9455039e086a025c03f000e0f7c2d881f501223faa01fc00707be00947768fa31a0a09247e985a7007e023431b820d041236fc797806700be0184069882f10a2035440b90ad00960c4418780d1102a3c2c46a81cd019d03567ff8eec81a7001c1ef8eed02b23f4a068c311061e20540d788d5102e2ebc091408d800e0f7c0128eed1fa600fc7d18d0504923fa4046806b00c600f41038f2f035e205c40e90ad20fe214c0258311061e20543fa88d5019e01bc0e680dd2d663c2a067c249106217740e781032d563c2a01dce8b1b2201ac7424025800e01b41ef8024800304dc0004009801200ec000402980520002007c2fb001d0336a65800e818f26fc00740c387ba000205fc5f7001d02de246800081675cfc00040b1912a003a057cda9001d02a618e800e814f002437240a58a420002051c7e300010286568800e813f0dac000409da716003a04bcb9d000102569f7800081270d14000409180120c52047cb9300010236ab2800e81170adc007408988b6003a043c29100010216143800080f34e04007407384d60002038c39d001d01ae216800e80cf02bc0074065872e003a031c423001d0186212800e80bf10ac00740598a82003a02ac361000101461698000809f0b34000404b80120cda024c0090e1500f6214800e806f058c0074035801227c2018c33f000100ae1b6800080470b3c000401f80122af200ec0091591006e0048ab48023002452d400d801229ba005c00f1f8e36cc2168fb4800f003c0088007000a120c16380ff0036093c00e820905e2002c00680af0162240c7558e371c9a3ad4475861f102e41fc0be81f080370014241801101fe001c00f801b1d61007e007801f021610b400d8e98803f006c6cb4011800e0014241801101fe007600081871cc6006e00f890280230014056800709060b1c103800b80020024007810b030e0034481802b00de03ac1d38203158624fc74c8eab187638dc726854120165a340b1838d006a108ca7593c1114a22c40288093102e1f6483f87d52d6e049407e8173061603ba003c00f001200142ee8483158615042ab88ab11b6078452d4005801200040c38005058e001c0088233056607ac0c480b9003a25ec00580230036450414c8abd078e076c70f40238016001400382330022548c2cc400b8002003c004801d12f60044002800704660acc0c481eb153202b416381870a9a223c30786770a62103420c80310b321004037839501c61fdc43d84310a8a2af48a083ad00460fc4005836911de03d4141403180120004003801d13e208cc00280110566062405682c7030e177408188df11b21ff445980e300de03c4435829915921bec1698750803b00140038233012a00c4447860f0b9a106400e4031800200140038233012a177400882b3031202b40c380c101be1ffc470810301b619dc31b849b25aa006cb0381d9143d006e00085ab000a001c11981870bba004405680c101be1ffc47081030cee126c20c80b5017207ac2a69523043e09040624011800a0044a9c818f0c1e05ec0628005002254e430780070466064c02b81eb0a9a00c40318599271a0bc2008c005000e08cc0f582c70036004401b8031800a15a200dc001000a001c11981eb058e061c2a68031012a006c20181db0a1a121c655838b041e164c82d811e803700c40038233000a0254948801a8063001c00282c70006240c0188043009603c2018c005000e000c48181eb058e00c401bc121078d00c600780010012000c0028007120607ac4bc897d13e203ec01887bd072a296c01b83ad157a151427e84b31116224487788db049900de0018005000e240c0f580310f7a04840a3403183b6121c1dc4007800a0b1c28d80070fba100a015c0010012003c0c38030800f0004004800f000a146c0ca82c7030e001c01580ad00920fbc01e83db00de00c64df8ac28057001c00282c7001a006e00285ad0782077c00880132a72035a003c005022a001ca9c952d070e126c3078443003607ea003c0010012003c0568005075e461428d8195030e001c4bd8ac3004626fc0378110800f1b84002c02b0062001405c8007101609cc8c240078002003c004802b022632040028195030e001c55b83971f3238947aa8ee1040e08347918fcf10c6) (ReplayFast.packedGroup 5 0x4c0289291002e1bec1454019801201b404c401780122a4c52c8abb0efe07140588913156617c4045800c8027001c00c8009801e004c004801701860c645234017801e004c00b804f14d1005e0048a93002e2952004c007001e0024151804505b2046c036871f070614641f3848b126e2604128801b0c1a06042b7843904120cec07d89cd050a0f4c16583e100de028a00dc00700220b64004848b0a32195400e811b04be01fc00d401d8bd2002200dc007001e004400485190caa0b6415180450e3e260c08d8937076a119c26b82e301b200bc03a80051ab607541c44017820200ac42b90ef03890026007801300da005c00480b30efe023c5a84009801e005c03680b3000e00240098a6c802f0044036809b1206005a009c011000e01b4119890307d6004c00b80c90135005e003811b17020f52009c0111206096c11983eb0c562a4c7488c2f01360aa401782e9004e017409782c1010600b2007c011001e27bc399801313ce276c014809c8027004400789ef13b6021c049800d12323dc44f5400f800e004448f801324961edc25e810b13d2003c549801713ce0034032862b1f69005e003800f1526004c03687b706a218dc680400f80260044014800e8027001c008874913d6004c4f38005021650b44f4900d114a43bc4ed802902fa071403987af02361cdc39c877d0a4603ec80688a70be213dc02c80111242247485d84b500e215d485a80488027004405289da8023001c009819523c62adc00b8005155e004403787dd11960222008c007002606548f18ab7002229a400b8005155e00744b481130036096c0b387270ca5007600981950a3a146c5608065077a008c39a811880370654009801112d2044c807811302a204a433e8417070d005e0ca801312d2044c08583eb0a361f7400d812b0cfa013400b401b832a0fac28d87dd0226403a00bc1130afa02d433e82f3008d00460ca801312d2044c91b801107d6146ca4b807b010205a2008c0bd032a004c52a8031000a0042009c00700260a8c16c80590aae2294440806d003603348f180bd022605fc1e788ef015a19f412b80c727f601bc06092e30012299c53280bf07a2146c203941703a6005a00dc013017a001c009801b0012291a009c113032a007400f976900b2155c45290ef0026058400b818f02f605e411483eb000a016c0e28a508027065400e801f002605ac28e851b152618ac1f5809b1f79007e02c85571162218403682cb00560b74222401389be04b40958151029e052c1f984452ed2005c3b38013018a0fdc085804c803b01642ab88b110c201b40ca825b000616fc1f5851b003a1394278812d088a))) (q (q (ReplayFast.packedGroup 4 0xe00b80031526001c004800f0022005c31b87b7000201b4059877f011e0d44536897315664a4408e866305b600140068abb2122158403a974b00f1000e0038009001e1edc00b80010006042c2b0825b003602e4103819f04fe03cc13d87a7003a178c3b987810f0601442c285b50bba2a4c7c08c2d1d0a3a2c723803d00c60c3c40a88d503c2296200dc009000615840858017152600ea001c007002e000400280030312006c03e8a9301960fda00dc001002e000c0c48a930041005e004800709d20004151811b09b2144c00b84ef0b6e0824103856107ae00140da80a90731005e0038019064a025a000c0070002005c1518513070e15bc60b827d07ad005e00b8a930031005e004800709d2000400d80170f4208241068191031e015c2b0855f02f605e400283f504c6075c20540178012001c007800100361edc94882cb00da2a4c01582db0396007c37d80b3002d007e0038009001e2a4c03687a725ee47e4a9685610d2a081c00282ed1f723b6478f85c71e05006e000801f003500560858014803f001c104820d03ca09f4b24401b800e0004b3487a9040e09f40f24001801201b4000801b1ca23dec00e8f8907b2042c1048207015d00760048a931cdd0006003800900da144c1c38329182e081c1ea85610001006e0078009000e) (ReplayFast.packedGroup 2 0xa5c5284005852e2aca001c62b000300240368001002e000ca39801900aa0c0c728827b1e7615ac2b08e4e8007002400884e9000e005c000806d00060f940028f811f7a3a446788cf3021615740c48fb5001636cc035805f00c21994104806703ca3c8476f80d104fe3c143d180690576164a002ca93002d)) (q (ReplayFast.packedGroup 1 0xb6408d8001067601b401588570d2a01d400681eb0016001492587b70029002e004800f00da000c000833b0056046c34a8075001a215c007833b010a) (ReplayFast.packedGroup 0 0x1c007800305b200041658051009e004c01c8a6c8003002400780070006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40319 : (runProg 6 (evenMask 217) (s40319,get4 s40319 0) p40319).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [28, 37] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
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
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6657 := (m.poolC false [39, 53] [40] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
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
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h15 h16 h22 h40 h63 h64 h78 h79 h82 h84 h87 h90 h94 h110 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s40319 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3410,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1091 u87 87),(R Z4970 u87 87),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1884,(R Z6146 u40 40),Z1884,Z1884⟩,⟨Z2666,(R Z7146 u40 40),Z2666,Z2666⟩⟩,⟨⟨Z182,Z3680,Z182,Z182⟩,⟨(R u90 Z1349 90),(R (R Z5266 u15 15) u79 79),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2078,Z6424,Z2078,Z2078⟩,⟨(R u63 Z2796 63),(R (R Z7367 u16 16) u94 94),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3873,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1466,(R Z5536 u87 87),Z1466,Z1466⟩,⟨(R u43 Z2248 43),(R Z6660 u40 40),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2952,(R (R Z7538 u64 64) u94 94),Z2952,Z2952⟩⟩,⟨⟨(R u109 Z664 109),(R Z4336 u22 22),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1670,Z5783,Z1670,Z1670⟩,⟨(R u113 Z2511 113),(R Z6883 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u109 Z3137 109),(R Z7742 u40 40),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3496,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1152,Z5034,Z1152,Z1152⟩,⟨Z1943,(R (R Z6236 u16 16) u82 82),Z1943,Z1943⟩,⟨(R u49 Z2700 49),(R Z7261 u94 94),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3738,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1385,(R (R Z5285 u15 15) u79 79),Z1385,Z1385⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6460 u94 94),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2841,(R (R Z7386 u16 16) u40 40),Z2841,Z2841⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (R Z4055 u15 15) u79 79),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1507,(R Z5570 u87 87),Z1507,Z1507⟩,⟨(R u45 Z2299 45),(R Z6725 u40 40),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2986,(R Z7611 u64 64),Z2986,Z2986⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4560,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1754,(R Z5972 u82 82),Z1754,Z1754⟩,⟨(R u49 Z2529 49),(R Z6965 u40 40),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3195,(R (R Z7783 u40 40) u94 94),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3561,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1168,(R (R (R Z5218 u15 15) u22 22) u79 79),Z1168,Z1168⟩,⟨Z1979,(R Z6298 u82 82),Z1979,Z1979⟩,⟨Z2748,(R Z7320 u16 16),Z2748,Z2748⟩⟩,⟨⟨Z300,Z3794,Z300,Z300⟩,⟨Z1407,(R (R Z5304 u15 15) u79 79),Z1407,Z1407⟩,⟨(R Z2204 u110 110),Z6540,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z2874,(R (R Z7417 u40 40) u82 82),Z2874,Z2874⟩⟩,⟨⟨(R Z587 u16 16),(R (R (R Z4199 u15 15) u79 79) u87 87),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u63 Z1576 63),Z5667,(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R u45 Z2331 45),(R (R Z6773 u16 16) u40 40),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u107 Z3035 107),(R Z7651 u64 64),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u84 Z970 84),Z4644,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u43 Z1793 43),(R Z6028 u64 64),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2587 49),(R Z7030 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3307,Z7809,Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3619,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1275 u26 26),(R (R Z5249 u15 15) u79 79),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2023,(R Z6368 u94 94),Z2023,Z2023⟩,⟨Z2775,(R Z7341 u16 16),Z2775,Z2775⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),Z3832,(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨(R u84 Z1444 84),(R Z5490 u22 22),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u107 Z2232 107),(R (R Z6598 u64 64) u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2890,(R (R Z7468 u40 40) u82 82),Z2890,Z2890⟩⟩,⟨⟨Z609,(R (R Z4224 u15 15) u79 79),Z609,Z609⟩,⟨Z1626,Z5730,Z1626,Z1626⟩,⟨Z2481,(R Z6848 u94 94),Z2481,Z2481⟩,⟨Z3091,(R (R Z7677 u40 40) u64 64),Z3091,Z3091⟩⟩,⟨⟨(R u84 (R Z1037 u82 82) 84),(R (R Z4927 u15 15) u79 79),(R u84 (R Z1037 u82 82) 84),(R u84 (R Z1037 u82 82) 84)⟩,⟨(R Z1859 u40 40),Z6084,(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨Z2639,(R (R Z7076 u40 40) u82 82),Z2639,Z2639⟩,⟨Z3328,(R Z7834 u40 40),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3434,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1125,Z4993,Z1125,Z1125⟩,⟨Z1888,Z6158,Z1888,Z1888⟩,⟨(R u84 Z2670 84),(R Z7157 u64 64),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z194,Z3686,Z194,Z194⟩,⟨(R (R u90 (R Z1358 u82 82) 90) u94 94),(R (R Z5271 u15 15) u79 79),(R (R u90 (R Z1358 u82 82) 90) u94 94),(R (R u90 (R Z1358 u82 82) 90) u94 94)⟩,⟨Z2086,Z6432,Z2086,Z2086⟩,⟨(R u63 Z2804 63),(R Z7372 u16 16),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R u90 Z488 90),Z3877,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1471,(R Z5544 u87 87),Z1471,Z1471⟩,⟨(R u43 Z2252 43),Z6680,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2963,(R Z7554 u40 40),Z2963,Z2963⟩⟩,⟨⟨(R u78 Z708 78),(R Z4404 u87 87),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R Z1674 u94 94),Z5828,(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R u113 Z2515 113),(R (R Z6917 u16 16) u82 82),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u109 Z3151 109),(R (R Z7758 u40 40) u64 64),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3506,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1156,Z5047,Z1156,Z1156⟩,⟨Z1960,(R (R Z6258 u16 16) u94 94),Z1960,Z1960⟩,⟨(R u113 Z2714 113),(R Z7289 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3760,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1390,(R (R Z5289 u15 15) u79 79),Z1390,Z1390⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6468,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R Z2861 u40 40) u64 64),(R Z7390 u16 16),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R u107 Z542 107),Z4084,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1515 u94 94),(R Z5577 u87 87),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R (R u45 Z2312 45) u47 47),Z6735,(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨(R u90 Z2990 90),(R Z7619 u40 40),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4580,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1769,Z5984,Z1769,Z1769⟩,⟨(R u113 Z2549 113),(R Z7000 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R (R Z3210 u94 94) u110 110),(R Z7791 u94 94),(R (R Z3210 u94 94) u110 110),(R (R Z3210 u94 94) u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3582,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1201,(R (R (R Z5224 u15 15) u79 79) u87 87),Z1201,Z1201⟩,⟨Z1988,(R (R Z6316 u82 82) u94 94),Z1988,Z1988⟩,⟨(R Z2759 u22 22),(R (R Z7326 u16 16) u40 40),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3811,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1411,(R (R Z5310 u15 15) u79 79),Z1411,Z1411⟩,⟨(R u43 Z2214 43),(R Z6566 u64 64),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2878,(R Z7436 u82 82),Z2878,Z2878⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4207 u15 15) u79 79),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1583,Z5684,Z1583,Z1583⟩,⟨(R u45 Z2337 45),(R Z6777 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3052,(R (R Z7659 u64 64) u94 94),Z3052,Z3052⟩⟩,⟨⟨(R Z988 u87 87),Z4688,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u107 Z1815 107),(R Z6044 u82 82),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2602 113),(R (R Z7053 u16 16) u82 82),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨(R Z3311 u127 127),Z7815,(R Z3311 u127 127),(R Z3311 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3639,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u90 Z1281 90),(R (R Z5253 u15 15) u79 79),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2032,Z6392,Z2032,Z2032⟩,⟨Z2780,(R (R Z7347 u16 16) u40 40),Z2780,Z2780⟩⟩,⟨⟨(R u1 Z411 1),Z3847,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u84 Z1448 84),(R Z5495 u22 22),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u107 Z2236 107),Z6612,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u49 Z2902 49),(R (R Z7476 u40 40) u82 82),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z614,(R (R Z4234 u15 15) u79 79),Z614,Z614⟩,⟨(R (R Z1648 u16 16) u64 64),Z5750,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R Z2485 u110 110),(R Z6857 u40 40),(R Z2485 u110 110),(R Z2485 u110 110)⟩,⟨Z3100,(R Z7687 u64 64),Z3100,Z3100⟩⟩,⟨⟨(R u84 (R Z1041 u82 82) 84),(R (R Z4931 u15 15) u79 79),(R u84 (R Z1041 u82 82) 84),(R u84 (R Z1041 u82 82) 84)⟩,⟨Z1866,(R Z6100 u64 64),Z1866,Z1866⟩,⟨(R Z2650 u20 20),(R Z7101 u40 40),(R Z2650 u20 20),(R Z2650 u20 20)⟩,⟨Z3357,(R (R Z7839 u40 40) u64 64),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3446,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1143 u82 82) u94 94),Z5009,(R (R Z1143 u82 82) u94 94),(R (R Z1143 u82 82) u94 94)⟩,⟨(R u45 Z1899 45),Z6182,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u84 Z2674 84),(R (R Z7162 u40 40) u64 64),(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R u1 Z205 1),Z3712,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1362,(R (R Z5275 u15 15) u79 79),Z1362,Z1362⟩,⟨Z2096,Z6440,Z2096,Z2096⟩,⟨Z2819,(R (R Z7376 u16 16) u64 64),Z2819,Z2819⟩⟩,⟨⟨(R u78 Z496 78),Z3881,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1475,(R Z5549 u87 87),Z1475,Z1475⟩,⟨(R u107 Z2272 107),Z6696,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2973,(R Z7565 u64 64),Z2973,Z2973⟩⟩,⟨⟨(R (R (R u78 Z723 78) u94 94) u110 110),Z4470,(R (R (R u78 Z723 78) u94 94) u110 110),(R (R (R u78 Z723 78) u94 94) u110 110)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5845,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2519 113),(R Z6924 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3176,(R Z7768 u64 64),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3524,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1160,(R (R (R Z5210 u15 15) u22 22) u79 79),Z1160,Z1160⟩,⟨(R Z1965 u40 40),(R Z6264 u16 16),(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨(R u113 Z2725 113),(R (R (R Z7301 u16 16) u40 40) u82 82),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u8 Z260 8),Z3764,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1395,(R (R Z5294 u15 15) u79 79),Z1395,Z1395⟩,⟨Z2176,Z6484,Z2176,Z2176⟩,⟨(R (R Z2866 u40 40) u64 64),(R (R Z7394 u16 16) u64 64),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R u107 Z558 107),Z4112,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1523,(R Z5584 u87 87),Z1523,Z1523⟩,⟨(R u109 Z2322 109),(R Z6747 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2999,(R Z7626 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z4604,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1778,(R Z6005 u40 40),Z1778,Z1778⟩,⟨(R u113 Z2554 113),(R Z7010 u40 40),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R (R u63 (R Z3236 u47 47) 63) u64 64),(R (R Z7796 u64 64) u94 94),(R (R u63 (R Z3236 u47 47) 63) u64 64),(R (R u63 (R Z3236 u47 47) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3601,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u8 Z1221 8),(R (R (R Z5228 u15 15) u79 79) u87 87),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R Z1994 u110 110),(R Z6336 u82 82),(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨Z2764,(R Z7333 u16 16),Z2764,Z2764⟩⟩,⟨⟨(R u8 Z354 8),Z3823,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1423,(R (R Z5425 u22 22) u87 87),Z1423,Z1423⟩,⟨(R u43 Z2223 43),(R Z6576 u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2882,(R (R Z7453 u82 82) u94 94),Z2882,Z2882⟩⟩,⟨⟨Z597,(R (R Z4211 u15 15) u79 79),Z597,Z597⟩,⟨Z1599,Z5699,Z1599,Z1599⟩,⟨(R (R (R Z2456 u40 40) u47 47) u64 64),(R Z6800 u40 40),(R (R (R Z2456 u40 40) u47 47) u64 64),(R (R (R Z2456 u40 40) u47 47) u64 64)⟩,⟨(R Z3074 u64 64),Z7664,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u84 Z1023 84),Z4712,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u107 Z1828 107),Z6056,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2612 113),(R (R Z7059 u16 16) u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨(R Z3315 u127 127),(R Z7820 u40 40),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3653,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R u90 Z1287 90),(R (R Z5258 u15 15) u79 79),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2041,Z6404,Z2041,Z2041⟩,⟨Z2784,(R (R Z7356 u16 16) u40 40),Z2784,Z2784⟩⟩,⟨⟨(R u65 Z434 65),Z3859,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1452 90),(R Z5523 u87 87),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u107 Z2240 107),(R Z6625 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u113 Z2928 113),(R (R Z7485 u64 64) u82 82),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z618,(R (R Z4241 u15 15) u79 79),Z618,Z618⟩,⟨Z1656,Z5766,Z1656,Z1656⟩,⟨(R u49 Z2495 49),(R Z6869 u40 40),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3104,(R Z7711 u64 64),Z3104,Z3104⟩⟩,⟨⟨(R Z1065 u22 22),(R (R Z4935 u15 15) u79 79),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1875,Z6118,Z1875,Z1875⟩,⟨(R Z2654 u20 20),(R Z7117 u64 64),(R Z2654 u20 20),(R Z2654 u20 20)⟩,⟨Z3376,(R Z7845 u64 64),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3489,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1147 u82 82) u94 94),Z5021,(R (R Z1147 u82 82) u94 94),(R (R Z1147 u82 82) u94 94)⟩,⟨(R u109 Z1930 109),Z6208,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2686 49),(R Z7172 u64 64),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3724,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1374,(R (R Z5280 u15 15) u79 79),Z1374,Z1374⟩,⟨(R Z2100 u72 72),(R Z6448 u64 64),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R (R Z2837 u87 87) u127 127),(R (R Z7382 u16 16) u64 64),(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨Z500,Z3885,Z500,Z500⟩,⟨Z1503,(R Z5563 u87 87),Z1503,Z1503⟩,⟨(R u107 Z2276 107),(R Z6706 u64 64),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u90 Z2982 90),(R Z7596 u64 64),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨Z822,Z4540,Z822,Z822⟩,⟨Z1743,Z5866,Z1743,Z1743⟩,⟨(R u49 Z2524 49),(R (R Z6940 u40 40) u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3182 u64 64),(R (R Z7776 u40 40) u94 94),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3547,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1164,(R (R (R Z5214 u15 15) u22 22) u79 79),Z1164,Z1164⟩,⟨Z1970,(R Z6284 u16 16),Z1970,Z1970⟩,⟨Z2737,(R Z7308 u16 16),Z2737,Z2737⟩⟩,⟨⟨(R u78 Z290 78),Z3771,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1400,(R (R Z5299 u15 15) u79 79),Z1400,Z1400⟩,⟨Z2195,Z6502,Z2195,Z2195⟩,⟨Z2870,(R Z7398 u82 82),Z2870,Z2870⟩⟩,⟨⟨Z568,(R (R (R Z4195 u15 15) u22 22) u79 79),Z568,Z568⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),Z5657,(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u109 Z2326 109),(R Z6767 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u63 (R u43 Z3016 43) 63),(R Z7637 u40 40),(R u63 (R u43 Z3016 43) 63),(R u63 (R u43 Z3016 43) 63)⟩⟩,⟨⟨(R Z958 u20 20),Z4616,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1782,Z6020,Z1782,Z1782⟩,⟨(R u49 Z2576 49),(R Z7022 u40 40),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3303,(R Z7804 u40 40),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3615,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1242,(R (R (R Z5232 u15 15) u79 79) u87 87),Z1242,Z1242⟩,⟨(R (R Z2017 u40 40) u47 47),Z6350,(R (R Z2017 u40 40) u47 47),(R (R Z2017 u40 40) u47 47)⟩,⟨Z2771,(R (R Z7337 u16 16) u40 40),Z2771,Z2771⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z3828,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨(R u90 Z1440 90),(R Z5451 u22 22),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u107 Z2227 107),(R Z6586 u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2886,(R (R Z7462 u40 40) u82 82),Z2886,Z2886⟩⟩,⟨⟨Z604,(R (R Z4215 u15 15) u79 79),Z604,Z604⟩,⟨(R (R (R Z1622 u79 79) u87 87) u127 127),Z5721,(R (R (R Z1622 u79 79) u87 87) u127 127),(R (R (R Z1622 u79 79) u87 87) u127 127)⟩,⟨(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64),(R Z6828 u64 64),(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64),(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64)⟩,⟨Z3079,(R Z7673 u40 40),Z3079,Z3079⟩⟩,⟨⟨(R u84 Z1033 84),(R (R (R Z4922 u15 15) u22 22) u79 79),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1841,Z6072,Z1841,Z1841⟩,⟨(R u113 Z2617 113),(R Z7064 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3321,(R Z7829 u64 64),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3671,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1306,(R (R Z5262 u15 15) u79 79),Z1306,Z1306⟩,⟨Z2047,(R Z6414 u94 94),Z2047,Z2047⟩,⟨(R u63 Z2789 63),(R (R Z7362 u16 16) u94 94),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨Z455,Z3863,Z455,Z455⟩,⟨(R u84 Z1456 84),(R Z5532 u87 87),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u43 Z2244 43),Z6640,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2942,(R Z7506 u40 40),Z2942,Z2942⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z4245 u15 15) u79 79),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1660,Z5777,Z1660,Z1660⟩,⟨(R u113 Z2507 113),(R (R Z6873 u40 40) u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u45 Z3115 45),(R Z7733 u94 94),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z1078,(R Z4962 u22 22),Z1078,Z1078⟩,⟨Z1879,Z6132,Z1879,Z1879⟩,⟨Z2662,(R Z7136 u64 64),Z2662,Z2662⟩,⟨Z3394,(R Z7850 u64 64),Z3394,Z3394⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3417,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1093,(R Z4971 u87 87),Z1093,Z1093⟩,⟨Z1885,(R Z6148 u40 40),Z1885,Z1885⟩,⟨(R u84 Z2667 84),(R Z7151 u64 64),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u84 Z183 84),Z3682,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R u90 (R Z1354 u82 82) 90) u94 94),(R (R Z5268 u15 15) u79 79),(R (R u90 (R Z1354 u82 82) 90) u94 94),(R (R u90 (R Z1354 u82 82) 90) u94 94)⟩,⟨Z2080,(R Z6426 u40 40),Z2080,Z2080⟩,⟨Z2797,(R (R (R Z7369 u16 16) u64 64) u94 94),Z2797,Z2797⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3874,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1467,(R Z5539 u87 87),Z1467,Z1467⟩,⟨(R u43 Z2249 43),(R Z6664 u40 40),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2957,(R Z7540 u40 40),Z2957,Z2957⟩⟩,⟨⟨(R u78 Z698 78),(R Z4360 u22 22),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1671,Z5803,Z1671,Z1671⟩,⟨(R u113 Z2512 113),(R Z6885 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u109 Z3139 109),(R Z7747 u64 64),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3498,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1153,Z5040,Z1153,Z1153⟩,⟨Z1949,(R Z6242 u16 16),Z1949,Z1949⟩,⟨(R u113 Z2708 113),(R (R Z7264 u64 64) u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3756,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1387,(R (R Z5286 u15 15) u79 79),Z1387,Z1387⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6462,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2844,(R (R (R Z7387 u16 16) u40 40) u64 64),Z2844,Z2844⟩⟩,⟨⟨(R u90 Z505 90),(R (R Z4056 u15 15) u79 79),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1510,(R Z5572 u87 87),Z1510,Z1510⟩,⟨(R u45 Z2300 45),(R Z6730 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u90 Z2987 90),(R Z7612 u40 40),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4568,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1755,Z5976,Z1755,Z1755⟩,⟨(R u49 Z2530 49),(R Z6976 u40 40),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R (R Z3207 u94 94) u110 110),(R (R (R Z7786 u40 40) u64 64) u94 94),(R (R Z3207 u94 94) u110 110),(R (R Z3207 u94 94) u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3572,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1170,(R (R (R Z5219 u15 15) u22 22) u79 79),Z1170,Z1170⟩,⟨Z1981,(R Z6300 u82 82),Z1981,Z1981⟩,⟨Z2751,(R Z7321 u16 16),Z2751,Z2751⟩⟩,⟨⟨(R u8 Z310 8),Z3795,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1408,(R (R Z5305 u15 15) u79 79),Z1408,Z1408⟩,⟨(R Z2206 u110 110),(R Z6546 u40 40),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z2875,(R (R Z7422 u64 64) u82 82),Z2875,Z2875⟩⟩,⟨⟨(R Z588 u16 16),(R (R (R Z4200 u15 15) u79 79) u87 87),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1577,Z5670,Z1577,Z1577⟩,⟨(R u45 Z2332 45),(R Z6774 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u107 Z3041 107),(R Z7652 u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u84 Z971 84),Z4676,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u43 Z1801 43),Z6032,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2588 49),(R Z7033 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3308,(R Z7811 u64 64),Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3620,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1276 u26 26),(R (R Z5250 u15 15) u79 79),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2025,Z6372,Z2025,Z2025⟩,⟨Z2776,(R (R Z7342 u16 16) u64 64),Z2776,Z2776⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),Z3833,(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨Z1445,(R Z5491 u22 22),Z1445,Z1445⟩,⟨(R u107 Z2233 107),(R (R Z6600 u64 64) u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2891,(R (R Z7473 u64 64) u82 82),Z2891,Z2891⟩⟩,⟨⟨Z610,(R (R Z4226 u15 15) u79 79),Z610,Z610⟩,⟨Z1627,Z5736,Z1627,Z1627⟩,⟨(R Z2482 u110 110),(R (R Z6850 u40 40) u94 94),(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3096,(R Z7681 u64 64),Z3096,Z3096⟩⟩,⟨⟨(R u84 (R Z1038 u82 82) 84),(R (R Z4928 u15 15) u79 79),(R u84 (R Z1038 u82 82) 84),(R u84 (R Z1038 u82 82) 84)⟩,⟨(R Z1862 u40 40),Z6092,(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨Z2640,(R (R Z7081 u64 64) u82 82),Z2640,Z2640⟩,⟨Z3335,(R (R Z7836 u40 40) u64 64),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3436,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1131,Z5003,Z1131,Z1131⟩,⟨Z1889,Z6160,Z1889,Z1889⟩,⟨Z2671,(R Z7158 u40 40),Z2671,Z2671⟩⟩,⟨⟨(R u1 Z195 1),Z3707,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R u90 (R Z1359 u82 82) 90) u94 94),(R (R Z5272 u15 15) u79 79),(R (R u90 (R Z1359 u82 82) 90) u94 94),(R (R u90 (R Z1359 u82 82) 90) u94 94)⟩,⟨Z2087,Z6434,Z2087,Z2087⟩,⟨(R u63 Z2807 63),(R Z7373 u16 16),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z489,Z3878,Z489,Z489⟩,⟨Z1472,(R Z5545 u87 87),Z1472,Z1472⟩,⟨(R u107 Z2269 107),Z6684,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z2968 u26 26),(R (R Z7556 u40 40) u64 64),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),(R Z4408 u87 87),(R (R (R u78 Z720 78) u94 94) u110 110),(R (R (R u78 Z720 78) u94 94) u110 110)⟩,⟨(R Z1677 u94 94),Z5830,(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R u113 Z2516 113),(R Z6918 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3153 u127 127),(R Z7762 u64 64),(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3517,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1157,Z5048,Z1157,Z1157⟩,⟨Z1961,(R (R Z6260 u16 16) u94 94),Z1961,Z1961⟩,⟨(R u113 Z2718 113),(R (R Z7295 u16 16) u82 82),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z244,Z3761,Z244,Z244⟩,⟨Z1391,(R (R Z5290 u15 15) u79 79),Z1391,Z1391⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6470 u40 40),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2862 u64 64),(R (R Z7391 u16 16) u64 64),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u107 Z547 107),Z4086,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1516 u94 94),(R Z5578 u87 87),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2319 109),Z6741,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u90 Z2991 90),(R Z7620 u40 40),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R (R (R Z904 u20 20) u22 22) u26 26),Z4584,(R (R (R Z904 u20 20) u22 22) u26 26),(R (R (R Z904 u20 20) u22 22) u26 26)⟩,⟨Z1770,Z5992,Z1770,Z1770⟩,⟨(R u113 Z2550 113),(R (R Z7003 u40 40) u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R (R u63 (R Z3232 u47 47) 63) u64 64),(R Z7792 u94 94),(R (R u63 (R Z3232 u47 47) 63) u64 64),(R (R u63 (R Z3232 u47 47) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3585,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u8 Z1209 8),(R (R (R Z5225 u15 15) u79 79) u87 87),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R Z1990 u110 110),(R Z6320 u82 82),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R Z2760 u22 22),(R Z7328 u16 16),(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),Z3813,(R (R (R Z350 u72 72) u79 79) u87 87),(R (R (R Z350 u72 72) u79 79) u87 87)⟩,⟨Z1413,(R (R Z5419 u22 22) u87 87),Z1413,Z1413⟩,⟨(R u43 Z2216 43),(R Z6568 u64 64),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2879,(R (R Z7443 u64 64) u82 82),Z2879,Z2879⟩⟩,⟨⟨Z592,(R (R Z4208 u15 15) u79 79),Z592,Z592⟩,⟨(R u63 Z1585 63),Z5685,(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6778 u16 16) u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3054,(R Z7661 u40 40),Z3054,Z3054⟩⟩,⟨⟨(R u84 Z1020 84),Z4696,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u107 Z1818 107),Z6048,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2603 113),(R Z7054 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨(R Z3312 u127 127),(R Z7816 u64 64),(R Z3312 u127 127),(R Z3312 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3641,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u90 Z1283 90),(R (R Z5254 u15 15) u79 79),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2034,(R Z6398 u64 64),Z2034,Z2034⟩,⟨Z2781,(R (R Z7352 u16 16) u64 64),Z2781,Z2781⟩⟩,⟨⟨(R u1 Z414 1),Z3849,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1449,(R Z5499 u22 22),Z1449,Z1449⟩,⟨(R u107 Z2237 107),Z6614,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2916,(R (R Z7477 u40 40) u82 82),Z2916,Z2916⟩⟩,⟨⟨Z615,(R (R Z4236 u15 15) u79 79),Z615,Z615⟩,⟨(R (R Z1649 u16 16) u64 64),Z5759,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u49 Z2490 49),(R Z6862 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3101,(R Z7701 u94 94),Z3101,Z3101⟩⟩,⟨⟨Z1042,(R (R Z4932 u15 15) u79 79),Z1042,Z1042⟩,⟨Z1867,(R Z6108 u16 16),Z1867,Z1867⟩,⟨(R Z2651 u20 20),(R Z7106 u64 64),(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3372,(R (R Z7841 u40 40) u64 64),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3447,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1144 u82 82),Z5010,(R Z1144 u82 82),(R Z1144 u82 82)⟩,⟨(R u109 Z1918 109),Z6184,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2675,(R Z7166 u64 64),Z2675,Z2675⟩⟩,⟨⟨(R u1 Z206 1),Z3713,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1365,(R (R Z5277 u15 15) u79 79),Z1365,Z1365⟩,⟨(R Z2097 u72 72),Z6442,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R Z2834 u127 127),(R (R Z7377 u16 16) u40 40),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z3882,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1477,(R Z5553 u87 87),Z1477,Z1477⟩,⟨(R u107 Z2273 107),(R Z6697 u64 64),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u90 Z2976 90),(R Z7572 u40 40),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u78 Z815 78),Z4471,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5848,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2521 113),(R (R Z6926 u16 16) u40 40),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3178,(R (R Z7770 u40 40) u94 94),Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3540,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1161,(R (R (R Z5211 u15 15) u22 22) u79 79),Z1161,Z1161⟩,⟨(R Z1966 u40 40),(R (R Z6270 u16 16) u40 40),(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨(R u113 Z2726 113),(R (R Z7303 u16 16) u82 82),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3765,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1397,(R (R Z5295 u15 15) u79 79),Z1397,Z1397⟩,⟨Z2177,Z6488,Z2177,Z2177⟩,⟨Z2867,(R Z7395 u16 16),Z2867,Z2867⟩⟩,⟨⟨(R Z559 u79 79),Z4116,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),Z5653,(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u109 Z2323 109),(R Z6758 u40 40),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u63 (R u43 Z3005 43) 63),(R Z7629 u64 64),(R u63 (R u43 Z3005 43) 63),(R u63 (R u43 Z3005 43) 63)⟩⟩,⟨⟨Z936,Z4606,Z936,Z936⟩,⟨Z1779,(R Z6006 u40 40),Z1779,Z1779⟩,⟨(R u113 Z2556 113),(R Z7015 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R u63 (R Z3237 u47 47) 63),(R Z7797 u40 40),(R u63 (R Z3237 u47 47) 63),(R u63 (R Z3237 u47 47) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3602,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1223 u20 20) u22 22),(R (R (R Z5229 u15 15) u79 79) u87 87),(R (R Z1223 u20 20) u22 22),(R (R Z1223 u20 20) u22 22)⟩,⟨(R Z1995 u110 110),(R Z6340 u82 82),(R Z1995 u110 110),(R Z1995 u110 110)⟩,⟨Z2768,(R (R Z7334 u16 16) u94 94),Z2768,Z2768⟩⟩,⟨⟨(R u8 Z356 8),Z3825,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1432,(R Z5443 u22 22),Z1432,Z1432⟩,⟨(R u43 Z2224 43),(R (R Z6578 u40 40) u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2883,(R (R (R Z7455 u40 40) u82 82) u94 94),Z2883,Z2883⟩⟩,⟨⟨Z599,(R (R Z4212 u15 15) u79 79),Z599,Z599⟩,⟨(R (R Z1619 u79 79) u87 87),Z5700,(R (R Z1619 u79 79) u87 87),(R (R Z1619 u79 79) u87 87)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u47 47),(R Z6812 u40 40),(R (R (R Z2457 u16 16) u40 40) u47 47),(R (R (R Z2457 u16 16) u40 40) u47 47)⟩,⟨(R Z3075 u64 64),(R Z7666 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u84 Z1024 84),Z4716,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u107 Z1830 107),Z6064,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2613 113),(R Z7060 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3316,(R (R Z7822 u40 40) u64 64),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3654,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨(R u90 Z1290 90),(R (R Z5259 u15 15) u79 79),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨Z2043,Z6406,Z2043,Z2043⟩,⟨Z2785,(R Z7358 u16 16),Z2785,Z2785⟩⟩,⟨⟨(R u65 Z440 65),Z3860,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 (R u84 Z1453 84) 90),(R Z5524 u87 87),(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,⟨(R u107 Z2241 107),(R Z6626 u64 64),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u113 Z2930 113),(R (R Z7487 u64 64) u82 82),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u45 Z637 45),(R (R Z4242 u15 15) u79 79),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1657,Z5771,Z1657,Z1657⟩,⟨(R u49 Z2496 49),(R Z6870 u40 40),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3105,(R Z7717 u64 64),Z3105,Z3105⟩⟩,⟨⟨(R Z1067 u22 22),(R Z4954 u22 22),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1876,Z6120,Z1876,Z1876⟩,⟨Z2659,(R Z7122 u40 40),Z2659,Z2659⟩,⟨Z3378,Z7846,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3491,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1149,Z5023,Z1149,Z1149⟩,⟨(R u109 Z1931 109),(R Z6212 u40 40),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2687 49),(R Z7180 u16 16),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3733,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1377,(R (R Z5281 u15 15) u79 79),Z1377,Z1377⟩,⟨(R Z2101 u72 72),Z6452,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨(R (R Z2838 u87 87) u127 127),(R (R Z7383 u16 16) u40 40),(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨(R u90 Z501 90),Z3886,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1504,(R Z5564 u87 87),Z1504,Z1504⟩,⟨(R u107 Z2277 107),(R Z6708 u64 64),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z2983,(R Z7601 u94 94),Z2983,Z2983⟩⟩,⟨⟨(R (R Z828 u72 72) u79 79),Z4544,(R (R Z828 u72 72) u79 79),(R (R Z828 u72 72) u79 79)⟩,⟨Z1745,Z5956,Z1745,Z1745⟩,⟨(R u49 Z2525 49),(R (R Z6945 u64 64) u82 82),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3185,(R Z7778 u94 94),Z3185,Z3185⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3553,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1165,(R (R (R Z5215 u15 15) u22 22) u79 79),Z1165,Z1165⟩,⟨Z1972,(R (R Z6289 u16 16) u64 64),Z1972,Z1972⟩,⟨Z2742,(R (R Z7314 u16 16) u40 40),Z2742,Z2742⟩⟩,⟨⟨(R u78 Z291 78),Z3773,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1401,(R (R Z5300 u15 15) u79 79),Z1401,Z1401⟩,⟨Z2201,Z6508,Z2201,Z2201⟩,⟨Z2871,(R Z7400 u82 82),Z2871,Z2871⟩⟩,⟨⟨Z573,(R (R (R Z4196 u15 15) u22 22) u79 79),Z573,Z573⟩,⟨Z1572,Z5661,Z1572,Z1572⟩,⟨(R u109 Z2327 109),(R (R Z6770 u16 16) u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u63 (R u43 Z3018 43) 63),(R Z7642 u64 64),(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩,⟨⟨(R Z959 u20 20),Z4632,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1784,Z6024,Z1784,Z1784⟩,⟨(R u49 Z2577 49),(R Z7023 u40 40),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3304,(R Z7805 u40 40),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3616,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1245 84),(R (R (R Z5233 u15 15) u79 79) u87 87),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R (R Z2018 u40 40) u47 47),Z6352,(R (R Z2018 u40 40) u47 47),(R (R Z2018 u40 40) u47 47)⟩,⟨Z2772,(R Z7338 u16 16),Z2772,Z2772⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z3829,(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨(R u90 (R u84 Z1441 84) 90),(R Z5455 u22 22),(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,⟨(R u107 Z2228 107),(R Z6588 u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2887,(R Z7464 u82 82),Z2887,Z2887⟩⟩,⟨⟨Z605,(R (R Z4216 u15 15) u79 79),Z605,Z605⟩,⟨(R (R (R Z1623 u79 79) u87 87) u127 127),Z5722,(R (R (R Z1623 u79 79) u87 87) u127 127),(R (R (R Z1623 u79 79) u87 87) u127 127)⟩,⟨Z2478,(R Z6833 u40 40),Z2478,Z2478⟩,⟨Z3083,(R Z7674 u40 40),Z3083,Z3083⟩⟩,⟨⟨(R u84 Z1034 84),(R (R (R Z4923 u15 15) u79 79) u87 87),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1847,Z6076,Z1847,Z1847⟩,⟨Z2626,(R Z7065 u16 16),Z2626,Z2626⟩,⟨Z3322,(R Z7831 u64 64),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z176,Z3672,Z176,Z176⟩,⟨(R u90 Z1336 90),(R (R Z5263 u15 15) u79 79),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2048,Z6418,Z2048,Z2048⟩,⟨Z2790,(R (R (R Z7364 u16 16) u40 40) u94 94),Z2790,Z2790⟩⟩,⟨⟨Z459,Z3864,Z459,Z459⟩,⟨(R u84 Z1457 84),(R Z5533 u87 87),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u43 Z2245 43),Z6648,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2946,(R Z7511 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4246 u15 15) u79 79),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1661,Z5779,Z1661,Z1661⟩,⟨(R u113 Z2508 113),(R Z6877 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u63 (R u45 Z3117 45) 63),(R (R Z7735 u40 40) u94 94),(R u63 (R u45 Z3117 45) 63),(R u63 (R u45 Z3117 45) 63)⟩⟩,⟨⟨Z1088,(R Z4963 u22 22),Z1088,Z1088⟩,⟨Z1880,(R Z6136 u94 94),Z1880,Z1880⟩,⟨(R u84 Z2663 84),(R (R Z7139 u40 40) u94 94),(R u84 Z2663 84),(R u84 Z2663 84)⟩,⟨Z3395,(R Z7851 u64 64),Z3395,Z3395⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3432,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1094 u87 87),(R Z4974 u87 87),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1886,Z6152,Z1886,Z1886⟩,⟨Z2668,(R Z7152 u40 40),Z2668,Z2668⟩⟩,⟨⟨(R u84 Z187 84),Z3683,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R (R u90 (R Z1355 u82 82) 90) u94 94),(R (R Z5269 u15 15) u79 79),(R (R u90 (R Z1355 u82 82) 90) u94 94),(R (R u90 (R Z1355 u82 82) 90) u94 94)⟩,⟨Z2081,(R Z6428 u40 40),Z2081,Z2081⟩,⟨(R u63 Z2801 63),(R Z7370 u16 16),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3875,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1468,(R Z5540 u87 87),Z1468,Z1468⟩,⟨(R u43 Z2250 43),(R (R Z6669 u40 40) u64 64),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2958,(R Z7545 u64 64),Z2958,Z2958⟩⟩,⟨⟨(R u78 Z699 78),(R Z4384 u87 87),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R Z1672 u94 94),Z5811,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u113 Z2513 113),(R Z6895 u40 40),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u109 Z3141 109),(R Z7753 u64 64),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3500,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1154,Z5042,Z1154,Z1154⟩,⟨Z1950,(R Z6248 u16 16),Z1950,Z1950⟩,⟨(R u113 Z2712 113),(R Z7272 u40 40),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3758,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1388,(R (R Z5287 u15 15) u79 79),Z1388,Z1388⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6464,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2847,(R Z7388 u16 16),Z2847,Z2847⟩⟩,⟨⟨(R u43 Z516 43),Z4077,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R Z1513 u94 94),(R Z5573 u87 87),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2307 45),(R Z6732 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u90 Z2988 90),(R Z7617 u64 64),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4572,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1756,Z5978,Z1756,Z1756⟩,⟨(R u49 Z2531 49),(R Z6981 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R (R Z3208 u94 94) u110 110),(R Z7787 u94 94),(R (R Z3208 u94 94) u110 110),(R (R Z3208 u94 94) u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3575,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1172,(R (R (R Z5220 u15 15) u22 22) u79 79),Z1172,Z1172⟩,⟨Z1982,(R Z6304 u82 82),Z1982,Z1982⟩,⟨(R Z2756 u22 22),(R (R Z7323 u16 16) u94 94),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),Z3800,(R (R (R Z347 u72 72) u79 79) u87 87),(R (R (R Z347 u72 72) u79 79) u87 87)⟩,⟨Z1409,(R (R Z5307 u15 15) u79 79),Z1409,Z1409⟩,⟨(R u43 Z2212 43),Z6552,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2876,(R (R Z7428 u40 40) u82 82),Z2876,Z2876⟩⟩,⟨⟨Z589,(R (R Z4205 u15 15) u79 79),Z589,Z589⟩,⟨(R u63 Z1579 63),Z5677,(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u45 Z2334 45),(R Z6775 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u107 Z3045 107),(R (R Z7654 u40 40) u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u84 Z972 84),Z4680,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u43 Z1802 43),Z6036,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2590 49),(R Z7035 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3309,Z7812,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3635,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1278 u26 26),(R (R Z5251 u15 15) u79 79),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2026,Z6376,Z2026,Z2026⟩,⟨Z2778,(R (R Z7344 u16 16) u94 94),Z2778,Z2778⟩⟩,⟨⟨Z406,Z3835,Z406,Z406⟩,⟨Z1446,(R Z5492 u22 22),Z1446,Z1446⟩,⟨(R u107 Z2234 107),(R Z6606 u40 40),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2892,(R (R Z7474 u40 40) u82 82),Z2892,Z2892⟩⟩,⟨⟨Z612,(R (R Z4228 u15 15) u79 79),Z612,Z612⟩,⟨Z1630,Z5740,Z1630,Z1630⟩,⟨(R Z2483 u110 110),(R Z6852 u94 94),(R Z2483 u110 110),(R Z2483 u110 110)⟩,⟨Z3097,(R Z7684 u64 64),Z3097,Z3097⟩⟩,⟨⟨(R u84 (R Z1039 u82 82) 84),(R (R Z4929 u15 15) u79 79),(R u84 (R Z1039 u82 82) 84),(R u84 (R Z1039 u82 82) 84)⟩,⟨(R Z1863 u40 40),Z6096,(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨Z2642,(R Z7089 u40 40),Z2642,Z2642⟩,⟨Z3337,(R Z7837 u40 40),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3437,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1137,Z5004,Z1137,Z1137⟩,⟨Z1890,(R Z6166 u64 64),Z1890,Z1890⟩,⟨(R u84 Z2672 84),(R Z7159 u40 40),(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨(R u1 Z199 1),Z3708,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1360,(R (R Z5273 u15 15) u79 79),Z1360,Z1360⟩,⟨Z2089,Z6436,Z2089,Z2089⟩,⟨Z2810,(R Z7374 u16 16),Z2810,Z2810⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3879,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1473,(R Z5546 u87 87),Z1473,Z1473⟩,⟨(R u107 Z2270 107),(R Z6686 u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z2971 u26 26),(R Z7560 u64 64),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R (R (R u78 Z721 78) u94 94) u110 110),(R Z4412 u87 87),(R (R (R u78 Z721 78) u94 94) u110 110),(R (R (R u78 Z721 78) u94 94) u110 110)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5833,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2517 113),(R Z6920 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3158,(R Z7765 u64 64),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3519,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1158,Z5054,Z1158,Z1158⟩,⟨Z1962,(R Z6261 u16 16),Z1962,Z1962⟩,⟨(R u113 Z2719 113),(R (R (R Z7298 u16 16) u82 82) u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z247,Z3762,Z247,Z247⟩,⟨Z1392,(R (R Z5292 u15 15) u79 79),Z1392,Z1392⟩,⟨Z2155,(R Z6472 u40 40),Z2155,Z2155⟩,⟨(R (R Z2864 u40 40) u64 64),(R Z7392 u16 16),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R u107 Z548 107),Z4090,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1517 u94 94),(R Z5579 u87 87),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2320 109),(R Z6742 u40 40),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u90 Z2992 90),(R Z7621 u40 40),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R (R (R Z905 u20 20) u22 22) u26 26),Z4592,(R (R (R Z905 u20 20) u22 22) u26 26),(R (R (R Z905 u20 20) u22 22) u26 26)⟩,⟨Z1771,(R Z5996 u94 94),Z1771,Z1771⟩,⟨(R u113 Z2551 113),(R Z7005 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R (R u63 (R Z3234 u47 47) 63) u64 64),(R (R Z7793 u64 64) u94 94),(R (R u63 (R Z3234 u47 47) 63) u64 64),(R (R u63 (R Z3234 u47 47) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3598,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1210,(R (R (R Z5226 u15 15) u79 79) u87 87),Z1210,Z1210⟩,⟨(R Z1991 u110 110),(R (R Z6328 u40 40) u82 82),(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨Z2762,(R (R Z7331 u16 16) u64 64),Z2762,Z2762⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),Z3817,(R (R (R Z351 u72 72) u79 79) u87 87),(R (R (R Z351 u72 72) u79 79) u87 87)⟩,⟨Z1419,(R (R Z5422 u22 22) u87 87),Z1419,Z1419⟩,⟨(R u43 Z2218 43),(R Z6570 u94 94),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2880,(R Z7448 u82 82),Z2880,Z2880⟩⟩,⟨⟨Z593,(R (R Z4209 u15 15) u79 79),Z593,Z593⟩,⟨(R u63 Z1587 63),Z5690,(R u63 Z1587 63),(R u63 Z1587 63)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6787 u40 40) u82 82),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3067,Z7662,Z3067,Z3067⟩⟩,⟨⟨(R u84 Z1021 84),Z4700,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u107 Z1819 107),Z6050,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2604 113),(R Z7056 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨(R Z3313 u127 127),(R Z7818 u40 40),(R Z3313 u127 127),(R Z3313 u127 127)⟩⟩⟩,⟨⟨⟨Z139,Z3644,Z139,Z139⟩,⟨(R u90 Z1284 90),(R (R Z5255 u15 15) u79 79),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2035,(R Z6400 u64 64),Z2035,Z2035⟩,⟨Z2782,(R (R Z7353 u16 16) u94 94),Z2782,Z2782⟩⟩,⟨⟨(R u1 Z417 1),Z3854,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u90 (R u84 Z1450 84) 90),(R Z5521 u87 87),(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,⟨(R u107 Z2238 107),Z6618,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u113 Z2921 113),(R (R (R Z7478 u40 40) u64 64) u82 82),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z616,(R (R Z4238 u15 15) u79 79),Z616,Z616⟩,⟨(R (R Z1650 u16 16) u64 64),Z5761,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2491 49),(R Z6863 u40 40),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3102,(R (R Z7704 u64 64) u94 94),Z3102,Z3102⟩⟩,⟨⟨(R Z1063 u22 22),(R (R Z4933 u15 15) u79 79),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1869,(R Z6112 u82 82),Z1869,Z1869⟩,⟨(R Z2652 u20 20),(R Z7112 u40 40),(R Z2652 u20 20),(R Z2652 u20 20)⟩,⟨Z3373,(R (R Z7842 u40 40) u64 64),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3449,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1145 u94 94),Z5014,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u109 Z1924 109),Z6188,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2681,(R Z7169 u64 64),Z2681,Z2681⟩⟩,⟨⟨(R u1 Z211 1),Z3716,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1368,(R (R Z5278 u15 15) u79 79),Z1368,Z1368⟩,⟨(R Z2098 u72 72),Z6444,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R (R Z2835 u87 87) u127 127),(R Z7378 u16 16),(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨(R u78 Z498 78),Z3883,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1480,(R Z5555 u87 87),Z1480,Z1480⟩,⟨(R u107 Z2274 107),(R Z6698 u64 64),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2978,(R Z7577 u64 64),Z2978,Z2978⟩⟩,⟨⟨(R u78 Z816 78),Z4521,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1731,Z5854,Z1731,Z1731⟩,⟨Z2522,(R Z6929 u16 16),Z2522,Z2522⟩,⟨(R Z3179 u64 64),(R Z7772 u94 94),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3545,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1162,(R (R (R Z5212 u15 15) u22 22) u79 79),Z1162,Z1162⟩,⟨(R Z1967 u40 40),(R (R Z6272 u16 16) u40 40),(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨Z2731,(R (R Z7305 u16 16) u82 82),Z2731,Z2731⟩⟩,⟨⟨(R u78 Z281 78),Z3767,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1398,(R (R Z5296 u15 15) u79 79),Z1398,Z1398⟩,⟨Z2178,(R Z6490 u64 64),Z2178,Z2178⟩,⟨Z2868,(R (R Z7396 u16 16) u64 64),Z2868,Z2868⟩⟩,⟨⟨Z565,(R (R (R Z4193 u15 15) u22 22) u79 79),Z565,Z565⟩,⟨(R (R Z1541 u22 22) u26 26),Z5655,(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨(R u109 Z2324 109),(R (R Z6764 u16 16) u82 82),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u43 Z3009 43),(R Z7631 u64 64),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z954,Z4608,Z954,Z954⟩,⟨Z1780,(R Z6008 u40 40),Z1780,Z1780⟩,⟨(R Z2574 u82 82),(R Z7016 u40 40),(R Z2574 u82 82),(R Z2574 u82 82)⟩,⟨Z3301,(R Z7802 u64 64),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3613,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z1238 84),(R (R (R Z5230 u15 15) u79 79) u87 87),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1996,(R (R Z6346 u64 64) u82 82),Z1996,Z1996⟩,⟨Z2769,(R Z7335 u16 16),Z2769,Z2769⟩⟩,⟨⟨(R u8 Z359 8),Z3826,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R (R Z1434 u20 20) u26 26),(R Z5445 u22 22),(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨(R (R u43 Z2225 43) u47 47),(R (R Z6580 u40 40) u94 94),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨Z2884,(R (R Z7457 u82 82) u94 94),Z2884,Z2884⟩⟩,⟨⟨Z602,(R (R Z4213 u15 15) u79 79),Z602,Z602⟩,⟨(R (R Z1620 u87 87) u127 127),Z5709,(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z6817 u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨(R Z3077 u64 64),(R Z7667 u40 40),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u84 Z1025 84),Z4722,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1837,(R Z6068 u94 94),Z1837,Z1837⟩,⟨(R u113 Z2614 113),(R (R Z7062 u16 16) u40 40),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3317,Z7825,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3656,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1293,(R (R Z5260 u15 15) u79 79),Z1293,Z1293⟩,⟨Z2044,Z6410,Z2044,Z2044⟩,⟨Z2786,(R Z7359 u16 16),Z2786,Z2786⟩⟩,⟨⟨(R u65 Z446 65),Z3861,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 (R u84 Z1454 84) 90),(R Z5527 u87 87),(R u90 (R u84 Z1454 84) 90),(R u90 (R u84 Z1454 84) 90)⟩,⟨Z2242,(R Z6628 u64 64),Z2242,Z2242⟩,⟨(R u113 Z2934 113),(R (R Z7488 u64 64) u82 82),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u45 Z638 45),(R (R Z4243 u15 15) u79 79),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1658,Z5772,Z1658,Z1658⟩,⟨(R u49 Z2505 49),(R Z6871 u40 40),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u63 (R u45 Z3108 45) 63),(R (R Z7722 u40 40) u64 64),(R u63 (R u45 Z3108 45) 63),(R u63 (R u45 Z3108 45) 63)⟩⟩,⟨⟨Z1076,(R Z4960 u22 22),Z1076,Z1076⟩,⟨Z1877,Z6124,Z1877,Z1877⟩,⟨Z2660,(R Z7127 u64 64),Z2660,Z2660⟩,⟨Z3392,(R Z7847 u64 64),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3493,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1150,Z5026,Z1150,Z1150⟩,⟨(R u109 Z1936 109),Z6216,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u49 Z2688 49),(R (R Z7182 u16 16) u40 40),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3735,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1383,(R (R Z5282 u15 15) u79 79),Z1383,Z1383⟩,⟨Z2102,Z6454,Z2102,Z2102⟩,⟨(R (R Z2839 u87 87) u127 127),(R (R Z7384 u16 16) u40 40),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R (R Z4053 u15 15) u79 79),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1505,(R Z5566 u87 87),Z1505,Z1505⟩,⟨(R u107 Z2278 107),Z6713,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z2984,(R (R Z7604 u64 64) u94 94),Z2984,Z2984⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4546,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1748,Z5960,Z1748,Z1748⟩,⟨(R u49 Z2526 49),(R Z6953 u40 40),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3186,(R (R Z7781 u64 64) u94 94),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3555,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1166,(R (R (R Z5216 u15 15) u22 22) u79 79),Z1166,Z1166⟩,⟨Z1973,(R (R Z6290 u16 16) u64 64),Z1973,Z1973⟩,⟨Z2745,(R Z7317 u16 16),Z2745,Z2745⟩⟩,⟨⟨(R u78 Z293 78),Z3774,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1403,(R (R Z5301 u15 15) u79 79),Z1403,Z1403⟩,⟨(R Z2202 u110 110),Z6524,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z2872,(R Z7412 u82 82),Z2872,Z2872⟩⟩,⟨⟨Z579,(R (R (R Z4197 u15 15) u79 79) u87 87),Z579,Z579⟩,⟨Z1573,Z5664,Z1573,Z1573⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z6771 u16 16),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨(R u107 Z3028 107),(R Z7646 u40 40),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z960 u20 20),Z4636,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u43 Z1789 43),(R Z6025 u64 64),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2578 49),(R Z7024 u40 40),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3305,(R (R Z7807 u40 40) u64 64),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3617,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1251 u72 72) u87 87),(R (R Z5247 u15 15) u79 79),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨(R (R Z2020 u40 40) u47 47),Z6356,(R (R Z2020 u40 40) u47 47),(R (R Z2020 u40 40) u47 47)⟩,⟨Z2773,(R Z7339 u16 16),Z2773,Z2773⟩⟩,⟨⟨(R (R u8 Z376 8) u40 40),Z3830,(R (R u8 Z376 8) u40 40),(R (R u8 Z376 8) u40 40)⟩,⟨(R u90 Z1442 90),(R Z5461 u22 22),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u107 Z2229 107),(R Z6592 u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2888,(R Z7465 u82 82),Z2888,Z2888⟩⟩,⟨⟨Z606,(R (R Z4220 u15 15) u79 79),Z606,Z606⟩,⟨(R (R (R Z1624 u79 79) u87 87) u127 127),Z5725,(R (R (R Z1624 u79 79) u87 87) u127 127),(R (R (R Z1624 u79 79) u87 87) u127 127)⟩,⟨Z2479,(R Z6838 u64 64),Z2479,Z2479⟩,⟨Z3085,(R Z7675 u40 40),Z3085,Z3085⟩⟩,⟨⟨(R u84 Z1035 84),(R (R Z4925 u15 15) u79 79),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1853,(R Z6078 u40 40),Z1853,Z1853⟩,⟨Z2628,(R Z7066 u16 16),Z2628,Z2628⟩,⟨Z3323,(R Z7832 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3675,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u90 Z1337 90),(R (R Z5264 u15 15) u79 79),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2076,Z6420,Z2076,Z2076⟩,⟨(R u63 Z2792 63),(R (R Z7365 u16 16) u94 94),(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨Z463,Z3866,Z463,Z463⟩,⟨Z1458,(R Z5534 u87 87),Z1458,Z1458⟩,⟨(R u43 Z2246 43),(R Z6657 u40 40),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2947,(R (R Z7533 u40 40) u94 94),Z2947,Z2947⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z4247 u15 15) u79 79),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1668,Z5780,Z1668,Z1668⟩,⟨(R u113 Z2509 113),(R Z6880 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u63 (R u45 Z3119 45) 63),(R Z7737 u94 94),(R u63 (R u45 Z3119 45) 63),(R u63 (R u45 Z3119 45) 63)⟩⟩,⟨⟨(R Z1089 u87 87),(R Z4964 u22 22),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1881,Z6140,Z1881,Z1881⟩,⟨(R u84 Z2664 84),(R Z7141 u94 94),(R u84 Z2664 84),(R u84 Z2664 84)⟩,⟨Z3397,(R Z7852 u64 64),Z3397,Z3397⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3433,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1124,(R Z4977 u87 87),Z1124,Z1124⟩,⟨Z1887,Z6156,Z1887,Z1887⟩,⟨(R u84 Z2669 84),Z7155,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R Z189 u72 72),Z3684,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R (R u90 Z1356 90) u94 94),(R (R Z5270 u15 15) u79 79),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2083,Z6430,Z2083,Z2083⟩,⟨(R u63 Z2802 63),(R (R Z7371 u16 16) u40 40),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u78 Z486 78),Z3876,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1469,(R Z5543 u87 87),Z1469,Z1469⟩,⟨(R u43 Z2251 43),Z6676,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2960,(R Z7553 u40 40),Z2960,Z2960⟩⟩,⟨⟨(R u78 Z702 78),(R Z4386 u87 87),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R Z1673 u94 94),Z5814,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u113 Z2514 113),(R Z6900 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u109 Z3150 109),(R Z7755 u40 40),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3501,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1155,Z5044,Z1155,Z1155⟩,⟨Z1953,(R Z6256 u16 16),Z1953,Z1953⟩,⟨(R u113 Z2713 113),(R Z7279 u40 40),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3759,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1389,(R (R Z5288 u15 15) u79 79),Z1389,Z1389⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6466,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2853,(R Z7389 u16 16),Z2853,Z2853⟩⟩,⟨⟨(R u43 Z522 43),Z4079,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1514 u94 94),(R Z5574 u87 87),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2309 45),(R Z6733 u82 82),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2989,(R Z7618 u40 40),Z2989,Z2989⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4576,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1768,Z5980,Z1768,Z1768⟩,⟨(R u49 Z2532 49),(R Z6991 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R (R Z3209 u94 94) u110 110),(R (R Z7790 u64 64) u94 94),(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3581,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1173,(R (R (R Z5223 u15 15) u79 79) u87 87),Z1173,Z1173⟩,⟨Z1985,(R Z6312 u82 82),Z1985,Z1985⟩,⟨(R Z2757 u22 22),(R Z7324 u16 16),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),Z3810,(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,⟨Z1410,(R (R Z5308 u15 15) u79 79),Z1410,Z1410⟩,⟨(R u43 Z2213 43),Z6560,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2877,(R (R Z7433 u64 64) u82 82),Z2877,Z2877⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4206 u15 15) u79 79),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u63 Z1581 63),Z5682,(R u63 Z1581 63),(R u63 Z1581 63)⟩,⟨(R u45 Z2335 45),(R Z6776 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3047 u127 127),(R Z7656 u94 94),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z982,Z4684,Z982,Z982⟩,⟨Z1807,(R Z6040 u16 16),Z1807,Z1807⟩,⟨(R u49 Z2591 49),(R Z7036 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3310,(R Z7814 u64 64),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3637,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1279 u26 26),(R (R Z5252 u15 15) u79 79),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2029,(R Z6380 u40 40),Z2029,Z2029⟩,⟨Z2779,(R Z7345 u16 16),Z2779,Z2779⟩⟩,⟨⟨(R u1 Z408 1),Z3840,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u84 Z1447 84),(R Z5494 u22 22),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u107 Z2235 107),Z6610,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2893,(R (R Z7475 u40 40) u82 82),Z2893,Z2893⟩⟩,⟨⟨Z613,(R (R Z4232 u15 15) u79 79),Z613,Z613⟩,⟨Z1636,Z5741,Z1636,Z1636⟩,⟨(R Z2484 u110 110),(R (R Z6855 u64 64) u94 94),(R Z2484 u110 110),(R Z2484 u110 110)⟩,⟨Z3099,(R Z7686 u64 64),Z3099,Z3099⟩⟩,⟨⟨(R u84 Z1040 84),(R (R Z4930 u15 15) u79 79),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1864,(R Z6098 u64 64),Z1864,Z1864⟩,⟨Z2645,(R Z7094 u64 64),Z2645,Z2645⟩,⟨Z3339,(R Z7838 u40 40),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3439,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1142 u82 82) u94 94),Z5006,(R (R Z1142 u82 82) u94 94),(R (R Z1142 u82 82) u94 94)⟩,⟨(R u45 Z1892 45),(R Z6168 u64 64),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u84 Z2673 84),(R Z7160 u40 40),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u1 Z200 1),Z3710,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1361,(R (R Z5274 u15 15) u79 79),Z1361,Z1361⟩,⟨Z2092,Z6438,Z2092,Z2092⟩,⟨Z2816,(R Z7375 u16 16),Z2816,Z2816⟩⟩,⟨⟨(R u78 Z492 78),Z3880,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1474,(R Z5548 u87 87),Z1474,Z1474⟩,⟨(R u107 Z2271 107),Z6692,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z2972 u26 26),(R Z7563 u64 64),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R (R (R u78 Z722 78) u94 94) u110 110),Z4469,(R (R (R u78 Z722 78) u94 94) u110 110),(R (R (R u78 Z722 78) u94 94) u110 110)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5839,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2518 113),(R (R Z6923 u16 16) u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3163,(R Z7767 u64 64),Z3163,Z3163⟩⟩⟩,⟨⟨⟨Z35,Z3521,Z35,Z35⟩,⟨Z1159,(R (R (R (R Z5208 u15 15) u22 22) u79 79) u87 87),Z1159,Z1159⟩,⟨(R Z1964 u40 40),(R Z6262 u16 16),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨(R u113 Z2720 113),(R (R Z7299 u16 16) u82 82),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u8 Z251 8),Z3763,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1393,(R (R Z5293 u15 15) u79 79),Z1393,Z1393⟩,⟨Z2175,Z6480,Z2175,Z2175⟩,⟨(R (R Z2865 u40 40) u64 64),(R Z7393 u16 16),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R u107 Z554 107),Z4104,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1518,(R Z5582 u87 87),Z1518,Z1518⟩,⟨(R u109 Z2321 109),Z6743,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2993,(R (R Z7622 u40 40) u64 64),Z2993,Z2993⟩⟩,⟨⟨(R (R Z906 u20 20) u22 22),Z4600,(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨Z1772,Z6000,Z1772,Z1772⟩,⟨(R u113 Z2553 113),(R (R Z7008 u64 64) u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R (R u63 (R Z3235 u47 47) 63) u64 64),(R (R Z7795 u64 64) u94 94),(R (R u63 (R Z3235 u47 47) 63) u64 64),(R (R u63 (R Z3235 u47 47) 63) u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3599,Z88,Z88⟩,⟨(R u8 Z1211 8),(R (R (R Z5227 u15 15) u79 79) u87 87),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R Z1993 u110 110),(R Z6332 u82 82),(R Z1993 u110 110),(R Z1993 u110 110)⟩,⟨Z2763,(R Z7332 u16 16),Z2763,Z2763⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),Z3818,(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨Z1420,(R (R Z5423 u22 22) u87 87),Z1420,Z1420⟩,⟨(R u43 Z2222 43),(R Z6572 u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2881,(R (R Z7452 u64 64) u82 82),Z2881,Z2881⟩⟩,⟨⟨Z596,(R (R Z4210 u15 15) u79 79),Z596,Z596⟩,⟨(R u63 Z1590 63),Z5695,(R u63 Z1590 63),(R u63 Z1590 63)⟩,⟨Z2435,(R (R Z6792 u64 64) u82 82),Z2435,Z2435⟩,⟨(R Z3073 u64 64),Z7663,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u84 Z1022 84),Z4704,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u107 Z1827 107),Z6052,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2605 113),(R Z7058 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨(R Z3314 u127 127),(R Z7819 u40 40),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩⟩,⟨⟨⟨Z141,Z3652,Z141,Z141⟩,⟨(R u90 Z1286 90),(R (R Z5256 u15 15) u79 79),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2038,Z6402,Z2038,Z2038⟩,⟨Z2783,(R Z7354 u16 16),Z2783,Z2783⟩⟩,⟨⟨Z429,Z3858,Z429,Z429⟩,⟨(R u90 Z1451 90),(R Z5522 u87 87),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u107 Z2239 107),Z6620,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u113 Z2924 113),(R (R Z7482 u64 64) u82 82),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z617,(R (R Z4240 u15 15) u79 79),Z617,Z617⟩,⟨(R (R Z1651 u16 16) u64 64),Z5764,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u49 Z2492 49),(R Z6868 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3103,(R Z7706 u40 40),Z3103,Z3103⟩⟩,⟨⟨(R Z1064 u22 22),(R (R Z4934 u15 15) u79 79),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1874,Z6116,Z1874,Z1874⟩,⟨(R Z2653 u20 20),Z7115,(R Z2653 u20 20),(R Z2653 u20 20)⟩,⟨Z3375,Z7843,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3488,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1146 u82 82) u94 94),Z5019,(R (R Z1146 u82 82) u94 94),(R (R Z1146 u82 82) u94 94)⟩,⟨(R u109 Z1925 109),Z6204,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2682 49),(R Z7171 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3719,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1369,(R (R Z5279 u15 15) u79 79),Z1369,Z1369⟩,⟨(R Z2099 u72 72),(R Z6446 u64 64),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨(R Z2836 u87 87),(R Z7379 u16 16),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u90 Z499 90),Z3884,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1481,(R Z5556 u87 87),Z1481,Z1481⟩,⟨(R u107 Z2275 107),(R Z6700 u64 64),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u90 Z2979 90),(R Z7587 u64 64),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u78 Z819 78),Z4522,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1742,Z5855,Z1742,Z1742⟩,⟨(R u49 Z2523 49),(R (R Z6931 u16 16) u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3181 u64 64),(R (R Z7775 u64 64) u94 94),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3546,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1163,(R (R (R Z5213 u15 15) u22 22) u79 79),Z1163,Z1163⟩,⟨(R Z1969 u40 40),(R Z6276 u16 16),(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨Z2734,(R (R (R Z7306 u16 16) u64 64) u82 82),Z2734,Z2734⟩⟩,⟨⟨(R u78 Z282 78),Z3769,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1399,(R (R Z5298 u15 15) u79 79),Z1399,Z1399⟩,⟨Z2179,(R Z6492 u64 64),Z2179,Z2179⟩,⟨Z2869,(R (R Z7397 u16 16) u64 64),Z2869,Z2869⟩⟩,⟨⟨Z567,(R (R (R Z4194 u15 15) u22 22) u79 79),Z567,Z567⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),Z5656,(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R u109 Z2325 109),(R Z6765 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u63 (R u43 Z3011 43) 63),(R Z7632 u64 64),(R u63 (R u43 Z3011 43) 63),(R u63 (R u43 Z3011 43) 63)⟩⟩,⟨⟨(R Z957 u20 20),Z4612,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1781,Z6016,Z1781,Z1781⟩,⟨Z2575,(R Z7021 u64 64),Z2575,Z2575⟩,⟨Z3302,(R Z7803 u40 40),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3614,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u84 Z1240 84),(R (R (R Z5231 u15 15) u79 79) u87 87),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2012,(R (R Z6348 u64 64) u82 82),Z2012,Z2012⟩,⟨Z2770,(R Z7336 u16 16),Z2770,Z2770⟩⟩,⟨⟨(R u8 Z365 8),Z3827,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R (R Z1435 u20 20) u26 26),(R Z5447 u22 22),(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨(R u107 Z2226 107),(R Z6584 u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2885,(R (R (R Z7460 u64 64) u82 82) u94 94),Z2885,Z2885⟩⟩,⟨⟨Z603,(R (R Z4214 u15 15) u79 79),Z603,Z603⟩,⟨(R (R Z1621 u79 79) u127 127),Z5719,(R (R Z1621 u79 79) u127 127),(R (R Z1621 u79 79) u127 127)⟩,⟨(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64),(R Z6823 u40 40),(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64)⟩,⟨(R Z3078 u64 64),(R Z7672 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u84 Z1032 84),Z4724,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1840,Z6070,Z1840,Z1840⟩,⟨(R u113 Z2616 113),(R Z7063 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3318,(R Z7826 u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3658,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1299,(R (R Z5261 u15 15) u79 79),Z1299,Z1299⟩,⟨Z2046,Z6412,Z2046,Z2046⟩,⟨Z2787,(R (R Z7361 u16 16) u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z449 65),Z3862,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1455 90),(R Z5529 u87 87),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u43 Z2243 43),(R Z6630 u40 40),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u113 Z2937 113),(R Z7495 u40 40),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R Z639 u14 14) u15 15),(R (R Z4244 u15 15) u79 79),(R (R Z639 u14 14) u15 15),(R (R Z639 u14 14) u15 15)⟩,⟨Z1659,Z5775,Z1659,Z1659⟩,⟨(R u113 Z2506 113),(R Z6872 u40 40),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u45 Z3111 45),(R Z7732 u64 64),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z1077,(R Z4961 u22 22),Z1077,Z1077⟩,⟨Z1878,Z6128,Z1878,Z1878⟩,⟨(R u84 Z2661 84),(R Z7131 u40 40),(R u84 Z2661 84),(R u84 Z2661 84)⟩,⟨Z3393,(R Z7848 u64 64),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3495,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1151,Z5031,Z1151,Z1151⟩,⟨Z1939,Z6220,Z1939,Z1939⟩,⟨(R u49 Z2694 49),(R Z7232 u40 40),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3737,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1384,(R (R Z5283 u15 15) u79 79),Z1384,Z1384⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6456,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2840,(R (R Z7385 u16 16) u40 40),Z2840,Z2840⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z4054 u15 15) u79 79),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1506,(R Z5567 u87 87),Z1506,Z1506⟩,⟨Z2294,(R Z6715 u16 16),Z2294,Z2294⟩,⟨(R u90 Z2985 90),(R Z7606 u40 40),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4556,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1749,Z5964,Z1749,Z1749⟩,⟨(R u49 Z2528 49),(R Z6958 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3189,(R (R Z7782 u40 40) u94 94),Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3557,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1167,(R (R (R Z5217 u15 15) u22 22) u79 79),Z1167,Z1167⟩,⟨Z1975,(R (R Z6292 u16 16) u64 64),Z1975,Z1975⟩,⟨Z2746,(R Z7318 u16 16),Z2746,Z2746⟩⟩,⟨⟨(R Z296 u72 72),Z3793,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1404,(R (R Z5303 u15 15) u79 79),Z1404,Z1404⟩,⟨(R Z2203 u110 110),(R Z6536 u94 94),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z2873,(R Z7415 u82 82),Z2873,Z2873⟩⟩,⟨⟨(R Z586 u16 16),(R (R (R Z4198 u15 15) u79 79) u87 87),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1574,Z5666,Z1574,Z1574⟩,⟨(R u45 Z2330 45),(R Z6772 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u107 Z3033 107),Z7649,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z962,Z4640,Z962,Z962⟩,⟨(R u43 Z1792 43),(R Z6026 u64 64),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2579 49),(R (R Z7026 u40 40) u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3306,Z7808,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3618,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1254,(R (R Z5248 u15 15) u79 79),Z1254,Z1254⟩,⟨(R (R Z2021 u40 40) u47 47),Z6364,(R (R Z2021 u40 40) u47 47),(R (R Z2021 u40 40) u47 47)⟩,⟨Z2774,(R Z7340 u16 16),Z2774,Z2774⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),Z3831,(R (R (R u8 Z377 8) u16 16) u40 40),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨(R u90 Z1443 90),(R Z5483 u22 22),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u107 Z2230 107),(R (R Z6597 u64 64) u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2889,(R (R Z7467 u64 64) u82 82),Z2889,Z2889⟩⟩,⟨⟨Z608,(R (R Z4222 u15 15) u79 79),Z608,Z608⟩,⟨Z1625,Z5728,Z1625,Z1625⟩,⟨Z2480,(R Z6842 u40 40),Z2480,Z2480⟩,⟨Z3089,(R Z7676 u40 40),Z3089,Z3089⟩⟩,⟨⟨(R u84 (R Z1036 u82 82) 84),(R (R Z4926 u15 15) u79 79),(R u84 (R Z1036 u82 82) 84),(R u84 (R Z1036 u82 82) 84)⟩,⟨(R Z1858 u40 40),(R Z6080 u40 40),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨Z2633,(R (R Z7067 u16 16) u64 64),Z2633,Z2633⟩,⟨Z3325,(R Z7833 u40 40),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3677,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u90 Z1343 90),(R (R Z5265 u15 15) u79 79),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2077,Z6422,Z2077,Z2077⟩,⟨(R u63 Z2795 63),(R (R Z7366 u16 16) u94 94),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨Z474,Z3868,Z474,Z474⟩,⟨(R u84 Z1459 84),(R Z5535 u87 87),(R u84 Z1459 84),(R u84 Z1459 84)⟩,⟨(R u43 Z2247 43),(R Z6658 u40 40),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2949,(R Z7535 u94 94),Z2949,Z2949⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4248 u15 15) u79 79),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1669,Z5781,Z1669,Z1669⟩,⟨(R u113 Z2510 113),(R Z6882 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u63 (R u45 Z3121 45) 63),(R (R Z7740 u64 64) u94 94),(R u63 (R u45 Z3121 45) 63),(R u63 (R u45 Z3121 45) 63)⟩⟩,⟨⟨(R Z1090 u87 87),(R Z4969 u87 87),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1882,Z6144,Z1882,Z1882⟩,⟨Z2665,(R (R Z7144 u64 64) u94 94),Z2665,Z2665⟩,Z3399⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40319 ok40319)
