import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s30296 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 222127) (lf 3589) (lf 3589)) (node (lf 8034429471640226) (lf 28504533056) (lf 8034429471640226) (lf 8034429471640226)) (node (lf 5660817894048289818) (lf 17611012184072) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 118467) (lf 34420640806) (lf 118467) (lf 118467))) (node (node (lf 11564235426948) (lf 217469) (lf 11564235426948) (lf 11564235426948)) (node (lf 6556273527833738) (lf 17479744648220) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 34276212407) (lf 15962819536908) (lf 34276212407) (lf 34276212407)) (node (lf 17074789935) (lf 16386420169776) (lf 17074789935) (lf 17074789935))) (node (node (lf 7258857692533894) (lf 17343120734272) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 25682075279) (lf 7190004517333036) (lf 25682075279) (lf 25682075279)) (node (lf 14649955909) (lf 11426507803662) (lf 14649955909) (lf 14649955909)) (node (lf 192628) (lf 34422247534) (lf 192628) (lf 192628))) (node (node (lf 14433815) (lf 23126890526) (lf 14433815) (lf 14433815)) (node (lf 32664022707) (lf 14519710525452) (lf 32664022707) (lf 32664022707)) (node (lf 16796599297172) (lf 17624168717332) (lf 16796599297172) (lf 16796599297172)) (lf 199949))) (node (node (node (lf 75403) (lf 213327) (lf 75403) (lf 75403)) (node (lf 31052357287) (lf 12528165338140) (lf 31052357287) (lf 31052357287)) (node (lf 8202775085) (lf 11288276125704) (lf 8202775085) (lf 8202775085)) (node (lf 61196997) (lf 13491852310570) (lf 61196997) (lf 61196997))) (node (node (lf 72205) (lf 13216054804496) (lf 72205) (lf 72205)) (node (lf 8200149541) (lf 6766965536346142) (lf 8200149541) (lf 8200149541)) (node (lf 8950050334530718) (lf 6274519346467852) (lf 8950050334530718) (lf 8950050334530718)) (node (lf 49421015120) (lf 34420646962) (lf 49421015120) (lf 49421015120))) (node (node (lf 6581131785) (lf 25807585296) (lf 6581131785) (lf 6581131785)) (node (lf 8386960926004366) (lf 7190829419495470) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 27567687820) (lf 15969262536718) (lf 27567687820) (lf 27567687820)) (lf 8954181570909370)) (node (node (lf 49100427) (lf 25813876776) (lf 49100427) (lf 49100427)) (node (lf 15719492117) (lf 14523743364132) (lf 15719492117) (lf 15719492117)) (node (lf 126663) (lf 7330466055086116) (lf 126663) (lf 126663)) (lf 217375))) (node (node (node (lf 18106885) (lf 207763) (lf 18106885) (lf 18106885)) (node (lf 31317118629) (lf 14041878648860) (lf 31317118629) (lf 31317118629)) (node (lf 5696917197384345644) (lf 17615844040712) (lf 5696917197384345644) (lf 5696917197384345644)) (node (lf 8671741968485542) (lf 34420642858) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 27560059533) (lf 55674452) (lf 27560059533) (lf 27560059533)) (node (lf 23667758244) (lf 8949633572697118) (lf 23667758244) (lf 23667758244)) (node (lf 104131) (lf 8597100238495756) (lf 104131) (lf 104131)) (node (lf 30714421) (lf 32810002492) (lf 30714421) (lf 30714421))) (node (node (lf 28097979021) (lf 6555170228419600) (lf 28097979021) (lf 28097979021)) (node (lf 17064489) (lf 8950048842350644) (lf 17064489) (lf 17064489)) (node (lf 16383207115918) (lf 17614505004052) (lf 16383207115918) (lf 16383207115918)) (lf 130687)) (node (node (lf 25543128214) (lf 24204830766) (lf 25543128214) (lf 25543128214)) (node (lf 10911423350197270) (lf 23644108848) (lf 10911423350197270) (lf 10911423350197270)) (node (lf 128667) (lf 34402760740) (lf 128667) (lf 128667)) (lf 203051))) (node (node (node (lf 39654023) (lf 205173) (lf 39654023) (lf 39654023)) (node (lf 61166217) (lf 14180391872540) (lf 61166217) (lf 61166217)) (node (lf 17062196791) (lf 17620139024392) (lf 17062196791) (lf 17062196791)) (node (lf 17211874710698) (lf 16791205083184) (lf 17211874710698) (lf 17211874710698))) (node (node (lf 21378702987) (lf 28505319452) (lf 21378702987) (lf 21378702987)) (node (lf 14910510631) (lf 6556685278144552) (lf 14910510631) (lf 14910510631)) (node (lf 21270085) (lf 15970872631308) (lf 21270085) (lf 21270085)) (node (lf 61043) (lf 14319986188356) (lf 61043) (lf 61043))) (node (node (lf 11416119827) (lf 8879675265810448) (lf 11416119827) (lf 11416119827)) (node (lf 13217941772432) (lf 8950049647657018) (lf 13217941772432) (lf 13217941772432)) (node (lf 28105611408) (lf 14313536387092) (lf 28105611408) (lf 28105611408)) (lf 17626476174526)) (node (node (lf 84517) (lf 34138553396) (lf 84517) (lf 84517)) (node (lf 48065193) (lf 28371376196) (lf 48065193) (lf 48065193)) (node (lf 67219664) (lf 34402785316) (lf 67219664) (lf 67219664)) (lf 219447)))) (node (node (node (node (lf 5639) (lf 206149) (lf 5639) (lf 5639)) (node (lf 85543) (lf 28507678796) (lf 85543) (lf 85543)) (node (lf 25145726619) (lf 15962013178888) (lf 25145726619) (lf 25145726619)) (node (lf 120483) (lf 6697148158074922) (lf 120483) (lf 120483))) (node (node (lf 71179) (lf 211867) (lf 71179) (lf 71179)) (node (lf 8245948290253962) (lf 17343110479900) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 25684700847) (lf 6203738284902412) (lf 25684700847) (lf 25684700847)) (node (lf 34288291503) (lf 16791205107760) (lf 34288291503) (lf 34288291503))) (node (node (lf 7259959083209862) (lf 14595960645708) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 23533014671) (lf 8949223134881836) (lf 23533014671) (lf 23533014671)) (node (lf 5984022775292528652) (lf 11701398295566) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 32831035) (lf 17624997619822) (lf 32831035) (lf 32831035))) (node (node (lf 48053911) (lf 25005945886) (lf 48053911) (lf 48053911)) (node (lf 8527149196461202) (lf 28356671500) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 61011) (lf 17614509198372) (lf 61011) (lf 61011)) (lf 200975))) (node (node (node (lf 99987) (lf 211285) (lf 99987) (lf 99987)) (node (lf 8104935117636742) (lf 14177439071260) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 16793237037) (lf 15965234416648) (lf 16793237037) (lf 16793237037)) (node (lf 60132005) (lf 16378081343530) (lf 60132005) (lf 60132005))) (node (node (lf 10346576397) (lf 99868) (lf 10346576397) (lf 10346576397)) (node (lf 14645748269) (lf 8948396622106654) (lf 14645748269) (lf 14645748269)) (node (lf 17071677) (lf 7330050516997132) (lf 17071677) (lf 17071677)) (node (lf 49420476464) (lf 16380765699132) (lf 49420476464) (lf 49420476464))) (node (node (lf 12853769) (lf 33860679696) (lf 12853769) (lf 12853769)) (node (lf 6589012497) (lf 8881053681887278) (lf 6589012497) (lf 6589012497)) (node (lf 6020685853485732934) (lf 31175792654) (lf 6020685853485732934) (lf 6020685853485732934)) (lf 16805837373)) (node (node (lf 7612941) (lf 33866971176) (lf 7612941) (lf 7612941)) (node (lf 64318131) (lf 28362987556) (lf 64318131) (lf 64318131)) (node (lf 111317) (lf 17615851380772) (lf 111317) (lf 111317)) (lf 202021))) (node (node (node (lf 51712645) (lf 209251) (lf 51712645) (lf 51712645)) (node (lf 44387977) (lf 12392873352220) (lf 44387977) (lf 44387977)) (node (lf 8740697655) (lf 13487288907784) (lf 8740697655) (lf 8740697655)) (node (lf 31333140648) (lf 17624174484522) (lf 31333140648) (lf 31333140648))) (node (node (lf 7189451020506244) (lf 21918923804) (lf 7189451020506244) (lf 7189451020506244)) (node (lf 23667755148) (lf 8879677144858654) (lf 23667755148) (lf 23667755148)) (node (lf 30791801541) (lf 13075507345420) (lf 30791801541) (lf 30791801541)) (node (lf 34021435061) (lf 67164220) (lf 34021435061) (lf 34021435061))) (node (node (lf 14317311564936) (lf 7259544870211600) (lf 14317311564936) (lf 14317311564936)) (node (lf 23802501801) (lf 8881054487193652) (lf 23802501801) (lf 23802501801)) (node (lf 21274189) (lf 8385582761268244) (lf 21274189) (lf 21274189)) (lf 13449173378055230)) (node (node (lf 8141329) (lf 27426068526) (lf 8141329) (lf 8141329)) (node (lf 10915272581729302) (lf 31193915440) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 24422941) (lf 7331840444631076) (lf 24422941) (lf 24422941)) (lf 216365))) (node (node (node (lf 43851399) (lf 213369) (lf 43851399) (lf 43851399)) (node (lf 5370334616419582986) (lf 12806265531420) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 17062194735) (lf 34420625416) (lf 17062194735) (lf 17062194735)) (node (lf 32823885) (lf 8386960908909616) (lf 32823885) (lf 32823885))) (node (node (lf 27821153927) (lf 34142485532) (lf 27821153927) (lf 27821153927)) (node (lf 8468057615) (lf 7260510164118568) (lf 8468057615) (lf 8468057615)) (node (lf 22550744172552) (lf 16798727596044) (lf 22550744172552) (lf 22550744172552)) (node (lf 31254071) (lf 16793889462340) (lf 31254071) (lf 31254071))) (node (node (lf 4974933053048890372) (lf 45111324) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 7933291059) (lf 8954172816291898) (lf 7933291059) (lf 7933291059)) (node (lf 108227) (lf 34398566420) (lf 108227) (lf 108227)) (lf 67501761)) (node (node (lf 5263725831013024772) (lf 27696602166) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 50425012) (lf 67227859) (lf 50425012) (lf 50425012)) (node (lf 54887) (lf 6697147621204006) (lf 54887) (lf 54887)) (lf 220475)))) (node (node (node (node (lf 71301) (lf 216393) (lf 71301) (lf 71301)) (node (lf 5299825134215644166) (lf 33876932686) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 17205419664538) (lf 15962818488328) (lf 17205419664538) (lf 17205419664538)) (node (lf 117349) (lf 8385998030921770) (lf 117349) (lf 117349))) (node (node (lf 37558923) (lf 219519) (lf 37558923) (lf 37558923)) (node (lf 6588487181) (lf 17482160576540) (lf 6588487181) (lf 6588487181)) (node (lf 34275686063) (lf 6907425731921932) (lf 34275686063) (lf 34275686063)) (node (lf 17486886587566) (lf 14317562918962) (lf 17486886587566) (lf 17486886587566))) (node (node (lf 6581132813) (lf 37763088) (lf 6581132813) (lf 6581132813)) (node (lf 32123999887) (lf 8951009841290284) (lf 32123999887) (lf 32123999887)) (node (lf 5984586550283110412) (lf 17615845613582) (lf 5984586550283110412) (lf 5984586550283110412)) (lf 66451187)) (node (node (lf 8141339) (lf 28495620126) (lf 8141339) (lf 8141339)) (node (lf 8201201189) (lf 14521860114452) (lf 8201201189) (lf 8201201189)) (node (lf 12041176790633494) (lf 7330053738222628) (lf 12041176790633494) (lf 12041176790633494)) (lf 198933))) (node (node (node (lf 5509637) (lf 218453) (lf 5509637) (lf 5509637)) (node (lf 5513169417) (lf 11979749609500) (lf 5513169417) (lf 5513169417)) (node (lf 16794286645) (lf 15965771289608) (lf 16794286645) (lf 16794286645)) (node (lf 62771943) (lf 13079545936938) (lf 62771943) (lf 62771943))) (node (node (lf 4830535840239196682) (lf 47269428) (lf 4830535840239196682) (lf 4830535840239196682)) (node (lf 14641547789) (lf 7471477617092638) (lf 14641547789) (lf 14641547789)) (node (lf 50691761) (lf 17615039779852) (lf 50691761) (lf 50691761)) (node (lf 65923827) (lf 31189927996) (lf 65923827) (lf 65923827))) (node (node (lf 19499129481) (lf 12388846811152) (lf 19499129481) (lf 19499129481)) (node (lf 8737021457) (lf 6768205439726644) (lf 8737021457) (lf 8737021457)) (node (lf 32132931275) (lf 6274108103346196) (lf 32132931275) (lf 32132931275)) (lf 13378667731269692)) (node (node (lf 5119330265992800268) (lf 24472742956) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 47532693) (lf 28364535850) (lf 47532693) (lf 47532693)) (node (lf 63051) (lf 8597240898675748) (lf 63051) (lf 63051)) (lf 197927))) (node (node (node (lf 43330181) (lf 205711) (lf 43330181) (lf 43330181)) (node (lf 23800924809) (lf 14042147085340) (lf 23800924809) (lf 23800924809)) (node (lf 8740695599) (lf 34395420680) (lf 8740695599) (lf 8740695599)) (node (lf 29153899) (lf 12255717516336) (lf 29153899) (lf 29153899))) (node (node (lf 73231) (lf 26220194844) (lf 73231) (lf 73231)) (node (lf 14911036971) (lf 7473264323501086) (lf 14911036971) (lf 14911036971)) (node (lf 15695472854148) (lf 18818824204) (lf 15695472854148) (lf 15695472854148)) (node (lf 34021419701) (lf 15970885738558) (lf 34021419701) (lf 34021419701))) (node (node (lf 4938833749578622995) (lf 8878850632083472) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 23802499729) (lf 8949636793922614) (lf 23802499729) (lf 23802499729)) (node (lf 21274129) (lf 15966579744788) (lf 21274129) (lf 21274129)) (lf 34560931519)) (node (node (lf 18979) (lf 34136980526) (lf 18979) (lf 18979)) (node (lf 64843443) (lf 31193916466) (lf 64843443) (lf 64843443)) (node (lf 48719) (lf 14315691221028) (lf 48719) (lf 48719)) (lf 203057))) (node (node (node (lf 6977933276680327) (lf 219513) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 5372024291182003210) (lf 14592978742300) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 5733016363415923758) (lf 6202226456402956) (lf 5733016363415923758) (lf 5733016363415923758)) (node (lf 6561611424266754092) (lf 13492668106800) (lf 6561611424266754092) (lf 6561611424266754092))) (node (node (lf 23529856651) (lf 13426113413166) (lf 23529856651) (lf 23529856651)) (node (lf 5444222897855681550) (lf 8879266170172456) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 20748875) (lf 34396493836) (lf 20748875) (lf 20748875)) (node (lf 66973415) (lf 16386428558416) (lf 66973415) (lf 66973415))) (node (node (lf 24198325380) (lf 48788508) (lf 24198325380) (lf 24198325380)) (node (lf 5516420955310679586) (lf 8951012525644864) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 15725791765) (lf 8387369467676692) (lf 15725791765) (lf 15725791765)) (lf 201987)) (node (node (lf 23264053893) (lf 25818595386) (lf 23264053893) (lf 23264053893)) (node (lf 95803) (lf 6202088480577544) (lf 95803) (lf 95803)) (node (lf 6381115388755739682) (lf 34403285030) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 207165)))) (node (node (node (node (lf 71303) (lf 215373) (lf 71303) (lf 71303)) (node (lf 23532490375) (lf 34157427836) (lf 23532490375) (lf 23532490375)) (node (lf 8740173365) (lf 11288263542792) (lf 8740173365) (lf 8740173365)) (node (lf 30722629) (lf 15966853948458) (lf 30722629) (lf 30722629))) (node (node (lf 44899979) (lf 21915252752) (lf 44899979) (lf 44899979)) (node (lf 14641550885) (lf 17483234322460) (lf 14641550885) (lf 14641550885)) (node (lf 34275683999) (lf 8385169370662924) (lf 34275683999) (lf 34275683999)) (node (lf 29153873) (lf 16791473518642) (lf 29153873) (lf 29153873))) (node (node (lf 10876100105) (lf 23391656976) (lf 10876100105) (lf 10876100105)) (node (lf 32128196239) (lf 7260373530470446) (lf 32128196239) (lf 32128196239)) (node (lf 28105345677) (lf 19087259662) (lf 28105345677) (lf 28105345677)) (lf 66975467)) (node (node (lf 41760403) (lf 23397948456) (lf 41760403) (lf 41760403)) (node (lf 15717393957) (lf 28358793236) (lf 15717393957) (lf 15717393957)) (node (lf 111255) (lf 17615046071332) (lf 111255) (lf 111255)) (lf 215325))) (node (node (node (lf 9705989) (lf 218455) (lf 9705989) (lf 9705989)) (node (lf 20347418332168) (lf 17339889242140) (lf 20347418332168) (lf 20347418332168)) (node (lf 16793233965) (lf 7330462296989704) (lf 16793233965) (lf 16793233965)) (node (lf 62770887) (lf 15970880495658) (lf 62770887) (lf 62770887))) (node (node (lf 27552717451) (lf 51216448) (lf 27552717451) (lf 27552717451)) (node (lf 23801976461) (lf 8949358694788126) (lf 23801976461) (lf 23801976461)) (node (lf 34410429616) (lf 7330462833860620) (lf 34410429616) (lf 34410429616)) (node (lf 125557) (lf 27945639996) (lf 125557) (lf 125557))) (node (node (lf 28089589385) (lf 14175560022032) (lf 28089589385) (lf 28089589385)) (node (lf 12868137) (lf 7190830224801844) (lf 12868137) (lf 12868137)) (node (lf 32132402831) (lf 15964969125908) (lf 32132402831) (lf 32132402831)) (lf 34426189044)) (node (node (lf 5155429569463331854) (lf 27693980716) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 16791892478100) (lf 28364560426) (lf 16791892478100) (lf 16791892478100)) (node (lf 128723) (lf 31181535268) (lf 128723) (lf 128723)) (lf 207143))) (node (node (node (lf 3936775) (lf 216433) (lf 3936775) (lf 3936775)) (node (lf 31317117577) (lf 17478134029340) (lf 31317117577) (lf 31317117577)) (node (lf 17062723119) (lf 15970871582728) (lf 17062723119) (lf 17062723119)) (node (lf 62772939) (lf 14317294483504) (lf 62772939) (lf 62772939))) (node (node (lf 10615537167) (lf 27423184924) (lf 10615537167) (lf 10615537167)) (node (lf 8468585999) (lf 6415535471877160) (lf 8468585999) (lf 8468585999)) (node (lf 60661447) (lf 15968456702988) (lf 60661447) (lf 60661447)) (node (lf 17350255028404) (lf 16798740703294) (lf 17350255028404) (lf 17350255028404))) (node (node (lf 47001235) (lf 7260781820802064) (lf 47001235) (lf 47001235)) (node (lf 25950509713) (lf 8951423500331062) (lf 25950509713) (lf 25950509713)) (node (lf 54894285) (lf 6697282644239380) (lf 54894285) (lf 54894285)) (lf 34291441343)) (node (node (lf 84643) (lf 27427641396) (lf 84643) (lf 84643)) (node (lf 64843431) (lf 60925500) (lf 64843431) (lf 64843431)) (node (lf 67219664) (lf 16798733887524) (lf 67219664) (lf 67219664)) (lf 205107))) (node (node (node (lf 22720877191) (lf 211325) (lf 22720877191) (lf 22720877191)) (node (lf 25144153739) (lf 14043757704220) (lf 25144153739) (lf 25144153739)) (node (lf 25954186911) (lf 17611281669132) (lf 25954186911) (lf 25954186911)) (node (lf 29150767) (lf 8388197859500080) (lf 29150767) (lf 29150767))) (node (node (lf 27824823943) (lf 14044585826368) (lf 27824823943) (lf 27824823943)) (node (lf 32124526251) (lf 8950871865464872) (lf 32124526251) (lf 32124526251)) (node (lf 61710027) (lf 11289068849166) (lf 61710027) (lf 61710027)) (node (lf 98626676) (lf 32004693100) (lf 98626676) (lf 98626676))) (node (node (lf 14592727393412) (lf 55617564) (lf 14592727393412) (lf 14592727393412)) (node (lf 32662973107) (lf 8881057976854606) (lf 32662973107) (lf 32662973107)) (node (lf 32940337813) (lf 16386412829716) (lf 32940337813) (lf 32940337813)) (lf 209815)) (node (node (lf 24338844293) (lf 33871689786) (lf 24338844293) (lf 24338844293)) (node (lf 8471209515) (lf 7327988395808776) (lf 8471209515) (lf 8471209515)) (node (lf 117443) (lf 15970879447078) (lf 117443) (lf 117443)) (lf 213313))))) (node (node (node (node (node (lf 5637) (lf 198981) (lf 5637) (lf 5637)) (node (lf 8033879178167428) (lf 33873262656) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 25684698795) (lf 6202225919532040) (lf 25684698795) (lf 25684698795)) (node (lf 118435) (lf 34403309606) (lf 118435) (lf 118435))) (node (node (lf 22584560772) (lf 219517) (lf 22584560772) (lf 22584560772)) (node (lf 8245948290520738) (lf 14044563013660) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 25954180767) (lf 10189301360652) (lf 25954180767) (lf 25954180767)) (node (lf 34288293583) (lf 16798737033264) (lf 34288293583) (lf 34288293583))) (node (node (lf 7259957204161670) (lf 17480559688768) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 32128197295) (lf 7260373262034988) (lf 32128197295) (lf 32128197295)) (node (lf 14651005509) (lf 6204150870201358) (lf 14651005509) (lf 14651005509)) (node (lf 128635) (lf 34423820404) (lf 128635) (lf 128635))) (node (node (lf 41758355) (lf 23395327006) (lf 41758355) (lf 41758355)) (node (lf 32664020627) (lf 14521858017292) (lf 32664020627) (lf 32664020627)) (node (lf 8599858840176788) (lf 17624974026772) (lf 8599858840176788) (lf 8599858840176788)) (lf 203021))) (node (node (node (lf 83595) (lf 215375) (lf 83595) (lf 83595)) (node (lf 6415535501558918) (lf 12803044293660) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 8202775069) (lf 17614233421832) (lf 8202775069) (lf 8202775069)) (node (lf 61196965) (lf 14316489177130) (lf 61196965) (lf 61196965))) (node (node (lf 6047408653) (lf 13426105548816) (lf 6047408653) (lf 6047408653)) (node (lf 6588484109) (lf 7259546749259806) (lf 6588484109) (lf 6588484109)) (node (lf 8949980942916766) (lf 11701117277196) (lf 8949980942916766) (lf 8949980942916766)) (node (lf 49421015088) (lf 16791473543218) (lf 49421015088) (lf 49421015088))) (node (node (lf 10876099081) (lf 27418204176) (lf 10876099081) (lf 10876099081)) (node (lf 8386960926002318) (lf 7261198164197422) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 27971127436) (lf 15970873155598) (lf 27971127436) (lf 27971127436)) (lf 129661)) (node (node (lf 12803069781130) (lf 27424495656) (lf 12803069781130) (lf 12803069781130)) (node (lf 15717386773) (lf 22033496100) (lf 15717386773) (lf 15717386773)) (node (lf 102039) (lf 15966583939108) (lf 102039) (lf 102039)) (lf 218399))) (node (node (node (lf 37032581) (lf 220075) (lf 37032581) (lf 37032581)) (node (lf 46486183) (lf 14179318126620) (lf 46486183) (lf 46486183)) (node (lf 5696916990821685276) (lf 7330599735944200) (lf 5696916990821685276) (lf 5696916990821685276)) (node (lf 61197540) (lf 16378081368106) (lf 61197540) (lf 61197540))) (node (node (lf 27560057477) (lf 66143868) (lf 27560057477) (lf 27560057477)) (node (lf 12117892221068) (lf 7190827272011806) (lf 12117892221068) (lf 12117892221068)) (node (lf 100933) (lf 17615845089292) (lf 100933) (lf 100933)) (node (lf 16807930421) (lf 67227708) (lf 16807930421) (lf 16807930421))) (node (node (lf 28097979017) (lf 6766276462525456) (lf 28097979017) (lf 28097979017)) (node (lf 12866065) (lf 8880504731375668) (lf 12866065) (lf 12866065)) (node (lf 16383071587470) (lf 6204151675507732) (lf 16383071587470) (lf 16383071587470)) (lf 13449173917031518)) (node (node (lf 25543128206) (lf 24473267246) (lf 25543128206) (lf 25543128206)) (node (lf 10915272581735462) (lf 28366108720) (lf 10915272581735462) (lf 10915272581735462)) (node (lf 33609585818) (lf 15968462994468) (lf 33609585818) (lf 33609585818)) (lf 204075))) (node (node (node (lf 43848327) (lf 207221) (lf 43848327) (lf 43848327)) (node (lf 8174891678910600) (lf 14592710305820) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 17062196783) (lf 31174219784) (lf 17062196783) (lf 17062196783)) (node (lf 32823915) (lf 34405906480) (lf 32823915) (lf 32823915))) (node (node (lf 27821153931) (lf 33865660444) (lf 27821153931) (lf 27821153931)) (node (lf 8468059663) (lf 7471478959269928) (lf 8468059663) (lf 8468059663)) (node (lf 18647561) (lf 14312469995532) (lf 18647561) (lf 18647561)) (node (lf 65143) (lf 31189948484) (lf 65143) (lf 65143))) (node (node (lf 11422415381) (lf 8880499899537424) (lf 11422415381) (lf 11422415381)) (node (lf 13217941770384) (lf 8880505536682042) (lf 13217941770384) (lf 13217941770384)) (node (lf 43603) (lf 31177340948) (lf 43603) (lf 43603)) (lf 17557085609150)) (node (node (lf 13569905189) (lf 25012237366) (lf 13569905189) (lf 13569905189)) (node (lf 50687657) (lf 16795923703876) (lf 50687657) (lf 50687657)) (node (lf 52837) (lf 17624172911652) (lf 52837) (lf 52837)) (lf 210235)))) (node (node (node (node (lf 9735) (lf 211273) (lf 9735) (lf 9735)) (node (lf 7394316839) (lf 33876408396) (lf 7394316839) (lf 7394316839)) (node (lf 33737762475) (lf 17611280620552) (lf 33737762475) (lf 33737762475)) (node (lf 124611) (lf 6908254392180778) (lf 124611) (lf 124611))) (node (node (lf 3938827) (lf 213375) (lf 3938827) (lf 3938827)) (node (lf 88621) (lf 17480549957660) (lf 88621) (lf 88621)) (node (lf 25684700831) (lf 6274107029604364) (lf 25684700831) (lf 25684700831)) (node (lf 32138698415) (lf 34405931056) (lf 32138698415) (lf 32138698415))) (node (node (lf 74257) (lf 17344739735628) (lf 74257) (lf 74257)) (node (lf 32123999911) (lf 7190416834196524) (lf 32123999911) (lf 32123999911)) (node (lf 5984585725245949964) (lf 12113702576142) (lf 5984585725245949964) (lf 5984585725245949964)) (lf 33355323)) (node (node (lf 48049799) (lf 25811255326) (lf 48049799) (lf 48049799)) (node (lf 8527424074368146) (lf 14526153000972) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 60999) (lf 6204153822991396) (lf 60999) (lf 60999)) (lf 203023))) (node (node (node (lf 6836920372497540) (lf 212309) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 8104935922943110) (lf 14589757504540) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 16793237021) (lf 6204150064894984) (lf 16793237021) (lf 16793237021)) (node (lf 16798750967972) (lf 16790399776810) (lf 16798750967972) (lf 16798750967972))) (node (node (lf 4829408839209325572) (lf 51199006) (lf 4829408839209325572) (lf 4829408839209325572)) (node (lf 14642600461) (lf 6345165384997918) (lf 14642600461) (lf 14642600461)) (node (lf 17071665) (lf 15965772338188) (lf 17071665) (lf 17071665)) (node (lf 124531) (lf 16793084132412) (lf 124531) (lf 124531))) (node (node (lf 21242377) (lf 34129116176) (lf 21242377) (lf 21242377)) (node (lf 12869165) (lf 8954171205679150) (lf 12869165) (lf 12869165)) (node (lf 6020121941324106766) (lf 16386411256846) (lf 6020121941324106766) (lf 6020121941324106766)) (lf 13378667733375068)) (node (node (lf 16005653) (lf 34135407656) (lf 16005653) (lf 16005653)) (node (lf 24340417173) (lf 14522670142502) (lf 24340417173) (lf 24340417173)) (node (lf 47691) (lf 12254094320676) (lf 47691) (lf 47691)) (lf 204069))) (node (node (node (lf 39131781) (lf 199021) (lf 39131781) (lf 39131781)) (node (lf 61166247) (lf 12530312829980) (lf 61166247) (lf 61166247)) (node (lf 8740697647) (lf 14311925774344) (lf 8740697647) (lf 8740697647)) (node (lf 61197480) (lf 12255704933424) (lf 61197480) (lf 61197480))) (node (node (lf 14041896524426) (lf 23128201244) (lf 14041896524426) (lf 14041896524426)) (node (lf 89647) (lf 8950045889560606) (lf 89647) (lf 89647)) (node (lf 28642216581) (lf 13487825778700) (lf 28642216581) (lf 28642216581)) (node (lf 32947153589) (lf 34422185020) (lf 32947153589) (lf 32947153589))) (node (node (lf 14317311563912) (lf 6415532250651664) (lf 14317311563912) (lf 14317311563912)) (node (lf 25950510765) (lf 8951423231895604) (lf 25950510765) (lf 25950510765)) (node (lf 10892384785) (lf 17615041877012) (lf 10892384785) (lf 10892384785)) (lf 6885977045520137278)) (node (node (lf 17055261) (lf 27694505006) (lf 17055261) (lf 17055261)) (node (lf 50163379) (lf 28366133296) (lf 50163379) (lf 50163379)) (node (lf 32815693) (lf 13491057494052) (lf 32815693) (lf 32815693)) (lf 210223))) (node (node (node (lf 52240007) (lf 214393) (lf 52240007) (lf 52240007)) (node (lf 5372024291182269986) (lf 13218583964700) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 17062194719) (lf 34395445256) (lf 17062194719) (lf 17062194719)) (node (lf 32823853) (lf 8598067143015472) (lf 32823853) (lf 32823853))) (node (node (lf 23529857679) (lf 13216058474526) (lf 23529857679) (lf 23529857679)) (node (lf 14914706983) (lf 8949360036965416) (lf 14914706983) (lf 14914706983)) (node (lf 44044422152) (lf 34420627468) (lf 44044422152) (lf 44044422152)) (node (lf 33353271) (lf 34411173956) (lf 33353271) (lf 33353271))) (node (node (lf 9716666119236100) (lf 45636636) (lf 9716666119236100) (lf 9716666119236100)) (node (lf 15449483827) (lf 7262025213843520) (lf 15449483827) (lf 15449483827)) (node (lf 124627) (lf 8386957150813204) (lf 124627) (lf 124627)) (lf 67500737)) (node (node (lf 5263726380768838660) (lf 28501911606) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 47802536) (lf 32804497516) (lf 47802536) (lf 47802536)) (node (lf 58983) (lf 15966584463398) (lf 58983) (lf 58983)) (lf 198973)))) (node (node (node (node (lf 75397) (lf 218441) (lf 75397) (lf 75397)) (node (lf 5299825683971458054) (lf 34145369166) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 17205419660442) (lf 17612085929992) (lf 17205419660442) (lf 17205419660442)) (node (lf 30726757) (lf 8597104265027626) (lf 30726757) (lf 30726757))) (node (node (lf 40704651) (lf 42803216) (lf 40704651) (lf 40704651)) (node (lf 14642600491) (lf 14596199980060) (lf 14642600491) (lf 14642600491)) (node (lf 34275686047) (lf 7329638200133644) (lf 34275686047) (lf 34275686047)) (node (lf 16455422287022) (lf 31185205298) (lf 16455422287022) (lf 16455422287022))) (node (node (lf 10876100109) (lf 21244165136) (lf 10876100109) (lf 10876100109)) (node (lf 25681546895) (lf 6415948594047022) (lf 25681546895) (lf 25681546895)) (node (lf 28105348805) (lf 12251141530638) (lf 28105348805) (lf 28105348805)) (lf 66451179)) (node (node (lf 7616019) (lf 33864349726) (lf 7616019) (lf 7616019)) (node (lf 8201201173) (lf 14522665423892) (lf 8201201173) (lf 8201201173)) (node (lf 111315) (lf 15965778629668) (lf 111315) (lf 111315)) (lf 205077))) (node (node (node (lf 9703941) (lf 221525) (lf 9703941) (lf 9703941)) (node (lf 6587436553) (lf 12529507520540) (lf 6587436553) (lf 6587436553)) (node (lf 16794286637) (lf 11700592989192) (lf 16794286637) (lf 16794286637)) (node (lf 64869095) (lf 17617732009002) (lf 64869095) (lf 64869095))) (node (node (lf 4830535840238408708) (lf 48842298) (lf 4830535840238408708) (lf 4830535840238408708)) (node (lf 14645746189) (lf 8878852511131678) (lf 14645746189) (lf 14645746189)) (node (lf 67470015) (lf 12113434140684) (lf 67470015) (lf 67470015)) (node (lf 64349875) (lf 26335021116) (lf 64349875) (lf 64349875))) (node (node (lf 23794622093) (lf 12526286288912) (lf 23794622093) (lf 23794622093)) (node (lf 17064495) (lf 7471892886746164) (lf 17064495) (lf 17064495)) (node (lf 28105873039) (lf 11289874155540) (lf 28105873039) (lf 28105873039)) (lf 13378666925963324)) (node (node (lf 81439) (lf 25009615916) (lf 81439) (lf 81439)) (node (lf 64318117) (lf 14525355555882) (lf 64318117) (lf 64318117)) (node (lf 63003) (lf 13078728570916) (lf 63003) (lf 63003)) (lf 200999))) (node (node (node (lf 51718789) (lf 211313) (lf 51718789) (lf 51718789)) (node (lf 31319216805) (lf 14179586563100) (lf 31319216805) (lf 31319216805)) (node (lf 8740695583) (lf 7331424369671176) (lf 8740695583) (lf 8740695583)) (node (lf 28628523) (lf 8386136275182640) (lf 28628523) (lf 28628523))) (node (node (lf 6316368399) (lf 25007256604) (lf 6316368399) (lf 6316368399)) (node (lf 8468586023) (lf 8881051534403614) (lf 8468586023) (lf 8468586023)) (node (lf 15696546595972) (lf 16374054811660) (lf 15696546595972) (lf 15696546595972)) (node (lf 32943483573) (lf 8599305972654142) (lf 32943483573) (lf 32943483573))) (node (node (lf 39660179) (lf 6556819495873552) (lf 39660179) (lf 39660179)) (node (lf 25950510737) (lf 7190830493237302) (lf 25950510737) (lf 25950510737)) (node (lf 41549) (lf 12114520465428) (lf 41549) (lf 41549)) (lf 34560929519)) (node (node (lf 20003) (lf 24474840116) (lf 20003) (lf 20003)) (node (lf 50163367) (lf 28366657586) (lf 50163367) (lf 50163367)) (node (lf 65119) (lf 8388196248887332) (lf 65119) (lf 65119)) (lf 197939))) (node (node (node (lf 70153) (lf 221561) (lf 70153) (lf 70153)) (node (lf 25144679083) (lf 17341768297500) (lf 25144679083) (lf 25144679083)) (node (lf 5733016363415919646) (lf 9776971914252) (lf 5733016363415919646) (lf 5733016363415919646)) (node (lf 122479) (lf 8387373225773104) (lf 122479) (lf 122479))) (node (node (lf 27824823947) (lf 17480965225518) (lf 27824823947) (lf 27824823947)) (node (lf 23802500775) (lf 8949634914874408) (lf 23802500775) (lf 23802500775)) (node (lf 54368971) (lf 17624971929612) (lf 54368971) (lf 54368971)) (node (lf 66973367) (lf 16798745421904) (lf 66973367) (lf 66973367))) (node (node (lf 28493292676) (lf 50364444) (lf 28493292676) (lf 28493292676)) (node (lf 5516420955041973266) (lf 8881056097806400) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 11970670339859524) (lf 17618531551252) (lf 11970670339859524) (lf 11970670339859524)) (lf 203659)) (node (node (lf 30781297317) (lf 27429214266) (lf 30781297317) (lf 30781297317)) (node (lf 8471737907) (lf 9638996088840) (lf 8471737907) (lf 8471737907)) (node (lf 118501) (lf 15968463518758) (lf 118501) (lf 118501)) (lf 197951)))) (node (node (node (node (lf 75399) (lf 216397) (lf 75399) (lf 75399)) (node (lf 24606232199) (lf 11566088993820) (lf 24606232199) (lf 24606232199)) (node (lf 8740173357) (lf 6907425195051016) (lf 8740173357) (lf 8740173357)) (node (lf 30722597) (lf 12254912209962) (lf 30722597) (lf 30722597))) (node (node (lf 53288587) (lf 26210220048) (lf 53288587) (lf 53288587)) (node (lf 8199099917) (lf 17488603052060) (lf 8199099917) (lf 8199099917)) (node (lf 34275679903) (lf 17614234470412) (lf 34275679903) (lf 34275679903)) (node (lf 29153841) (lf 13080619678770) (lf 29153841) (lf 29153841))) (node (node (lf 12853775) (lf 24196966416) (lf 12853775) (lf 12853775)) (node (lf 6697148857535630) (lf 7471479764576302) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 27971130564) (lf 16374323247118) (lf 27971130564) (lf 27971130564)) (lf 66975419)) (node (node (lf 41760395) (lf 24203257896) (lf 41760395) (lf 41760395)) (node (lf 15717393941) (lf 16795911120916) (lf 15717393941) (lf 15717393941)) (node (lf 108231) (lf 12116655366180) (lf 108231) (lf 108231)) (lf 218397))) (node (node (node (lf 18094597) (lf 210267) (lf 18094597) (lf 18094597)) (node (lf 23800925861) (lf 17477328719900) (lf 23800925861) (lf 23800925861)) (node (lf 16793233949) (lf 15966576599048) (lf 16793233949) (lf 16793233949)) (node (lf 62770855) (lf 14316496527402) (lf 62770855) (lf 62770855))) (node (node (lf 27560057483) (lf 53560908) (lf 27560057483) (lf 27560057483)) (node (lf 23264578189) (lf 6768202486936606) (lf 23264578189) (lf 23264578189)) (node (lf 35395) (lf 15966577647628) (lf 35395) (lf 35395)) (node (lf 32828019) (lf 16383181627452) (lf 32828019) (lf 32828019))) (node (node (lf 28097979023) (lf 17336668010512) (lf 28097979023) (lf 28097979023)) (node (lf 8737020433) (lf 7261198969503796) (lf 8737020433) (lf 8737020433)) (node (lf 16383207118022) (lf 8385170444404756) (lf 16383207118022) (lf 16383207118022)) (lf 67238650)) (node (node (lf 21381328527) (lf 28499290156) (lf 21381328527) (lf 21381328527)) (node (lf 93751) (lf 16383600024618) (lf 93751) (lf 93751)) (node (lf 108187) (lf 22040049700) (lf 108187) (lf 108187)) (lf 216361))) (node (node (node (lf 10228231) (lf 218023) (lf 10228231) (lf 10228231)) (node (lf 46486153) (lf 12805997094940) (lf 46486153) (lf 46486153)) (node (lf 17062723103) (lf 14311933124616) (lf 17062723103) (lf 17062723103)) (node (lf 62772907) (lf 31184681008) (lf 62772907) (lf 62772907))) (node (node (lf 4865508142411944966) (lf 27431573532) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 14911036943) (lf 6767379195386920) (lf 14911036943) (lf 14911036943)) (node (lf 54365831) (lf 13075519405068) (lf 54365831) (lf 54365831)) (node (lf 16868812368052) (lf 34409601086) (lf 16868812368052) (lf 16868812368052))) (node (node (lf 47003283) (lf 8879262948946960) (lf 47003283) (lf 47003283)) (node (lf 25950507665) (lf 7190831030108218) (lf 25950507665) (lf 25950507665)) (node (lf 28105874065) (lf 7330601346556948) (lf 28105874065) (lf 28105874065)) (lf 17626477227246)) (node (node (lf 85667) (lf 27696077876) (lf 85667) (lf 85667)) (node (lf 25683650215) (lf 55367740) (lf 25683650215) (lf 25683650215)) (node (lf 110800) (lf 34420639780) (lf 110800) (lf 110800)) (lf 210231))) (node (node (node (lf 22720877189) (lf 212349) (lf 22720877189) (lf 22720877189)) (node (lf 31590275755) (lf 14181197181980) (lf 31590275755) (lf 31590275755)) (node (lf 34276212411) (lf 5991532539160588) (lf 34276212411) (lf 34276212411)) (node (lf 33349199) (lf 8599304093605936) (lf 33349199) (lf 33349199))) (node (node (lf 27829018247) (lf 14044996081728) (lf 27829018247) (lf 27829018247)) (node (lf 25682075303) (lf 8951009304419368) (lf 25682075303) (lf 25682075303)) (node (lf 54367883) (lf 15964967553038) (lf 54367883) (lf 54367883)) (node (lf 98626676) (lf 32810002540) (lf 98626676) (lf 98626676))) (node (node (lf 28501420676) (lf 66123804) (lf 28501420676) (lf 28501420676)) (node (lf 25146254995) (lf 8954175500646478) (lf 25146254995) (lf 25146254995)) (node (lf 32939281045) (lf 16798729693204) (lf 32939281045) (lf 32939281045)) (lf 220075)) (node (node (lf 30783396517) (lf 34140126266) (lf 30783396517) (lf 30783396517)) (node (lf 5658706694147429402) (lf 15961744742408) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 117411) (lf 31182084134) (lf 117411) (lf 117411)) (lf 215361))))) (node (node (node (node (node (lf 9733) (lf 202053) (lf 9733) (lf 9733)) (node (lf 8034428933981316) (lf 34141699136) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 25684694683) (lf 9776435043336) (lf 25684694683) (lf 25684694683)) (node (lf 124651) (lf 6274935689863210) (lf 124651) (lf 124651))) (node (node (lf 22586397318) (lf 221565) (lf 22586397318) (lf 22586397318)) (node (lf 8245123388097674) (lf 14182002491420) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 34276212399) (lf 17612086978572) (lf 34276212399) (lf 34276212399)) (node (lf 34288293551) (lf 34420645936) (lf 34288293551) (lf 34288293551))) (node (node (lf 7259959083474570) (lf 14183643782220) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 32124526223) (lf 7471479496140844) (lf 32124526223) (lf 32124526223)) (node (lf 14649952781) (lf 11701385712654) (lf 14649952781) (lf 14649952781)) (node (lf 33356411) (lf 34422185068) (lf 33356411) (lf 33356411))) (node (node (lf 48049811) (lf 24200636446) (lf 48049811) (lf 48049811)) (node (lf 6556824359486610) (lf 14522663326732) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 16796195850388) (lf 11429460593700) (lf 16796195850388) (lf 16796195850388)) (lf 206093))) (node (node (node (lf 99979) (lf 216399) (lf 99979) (lf 99979)) (node (lf 8104935923207842) (lf 13215362726940) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 16793237045) (lf 11425702497288) (lf 16793237045) (lf 16793237045)) (node (lf 64342725) (lf 31183108138) (lf 64342725) (lf 64342725))) (node (node (lf 10342375949) (lf 14044983498768) (lf 10342375949) (lf 10342375949)) (node (lf 14642600485) (lf 7470652983365662) (lf 14642600485) (lf 14642600485)) (node (lf 98881) (lf 6696731814679564) (lf 98881) (lf 98881)) (node (lf 25303559741488) (lf 31188352060) (lf 25303559741488) (lf 25303559741488))) (node (node (lf 12853773) (lf 27686640656) (lf 12853773) (lf 12853773)) (node (lf 8386960790473870) (lf 8950048037044270) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 106063) (lf 14312738430990) (lf 106063) (lf 106063)) (lf 16809515581)) (node (node (lf 3899402765) (lf 27692932136) (lf 3899402765) (lf 3899402765)) (node (lf 47539877) (lf 28362962980) (lf 47539877) (lf 47539877)) (node (lf 126615) (lf 12116667949092) (lf 126615) (lf 126615)) (lf 198949))) (node (node (node (lf 39129733) (lf 197987) (lf 39129733) (lf 39129733)) (node (lf 23800925833) (lf 14591636559900) (lf 23800925833) (lf 23800925833)) (node (lf 5696917197382768668) (lf 15966845035528) (lf 5696917197382768668) (lf 5696917197382768668)) (node (lf 31333140648) (lf 16790399801386) (lf 31333140648) (lf 31333140648))) (node (node (lf 11839114384516) (lf 66160252) (lf 11839114384516) (lf 11839114384516)) (node (lf 23667758220) (lf 7261196016713758) (lf 23667758220) (lf 23667758220)) (node (lf 22321733) (lf 12250873095180) (lf 22321733) (lf 22321733)) (node (lf 6705727163172169780) (lf 31972710460) (lf 6705727163172169780) (lf 6705727163172169780))) (node (node (lf 12114126772360) (lf 6133644954980368) (lf 12114126772360) (lf 12114126772360)) (node (lf 17064465) (lf 7473267276291124) (lf 17064465) (lf 17064465)) (node (lf 107089) (lf 11702191019028) (lf 107089) (lf 107089)) (lf 13449173917023294)) (node (node (lf 25543126158) (lf 25010140206) (lf 25543126158) (lf 25543126158)) (node (lf 10915272581735446) (lf 23647254576) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 24422989) (lf 13078740630564) (lf 24422989) (lf 24422989)) (lf 207147))) (node (node (node (lf 52236935) (lf 203659) (lf 52236935) (lf 52236935)) (node (lf 87595) (lf 17341499861020) (lf 87595) (lf 87595)) (node (lf 17062196767) (lf 16386409683976) (lf 17062196767) (lf 17062196767)) (node (lf 32823909) (lf 15968466140208) (lf 32823909) (lf 32823909))) (node (node (lf 21378702983) (lf 33874049052) (lf 21378702983) (lf 21378702983)) (node (lf 14914706987) (lf 8878853853308968) (lf 14914706987) (lf 14914706987)) (node (lf 21269001) (lf 31175268364) (lf 21269001) (lf 21269001)) (node (lf 61031) (lf 16386425412676) (lf 61031) (lf 61031))) (node (node (lf 9714463872918532) (lf 41434140) (lf 9714463872918532) (lf 9714463872918532)) (node (lf 13217941246096) (lf 8950874281383994) (lf 13217941246096) (lf 13217941246096)) (node (lf 42515) (lf 19892566036) (lf 42515) (lf 42515)) (lf 67501821)) (node (node (lf 5262036981152760836) (lf 25817546806) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 50686633) (lf 60925548) (lf 50686633) (lf 50686633)) (node (lf 54885) (lf 11704606938150) (lf 54885) (lf 54885)) (lf 212283)))) (node (node (node (node (lf 4650039322884967428) (lf 213321) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 5298136284355380230) (lf 34144844876) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 13081846043802) (lf 10188751906824) (lf 13081846043802) (lf 13081846043802)) (node (lf 124579) (lf 15966585511978) (lf 124579) (lf 124579))) (node (node (lf 11278859) (lf 215423) (lf 11278859) (lf 11278859)) (node (lf 6588487205) (lf 14183613110300) (lf 6588487205) (lf 6588487205)) (node (lf 34275686071) (lf 11288800413708) (lf 34275686071) (lf 34275686071)) (node (lf 34288279215) (lf 17624981366832) (lf 34288279215) (lf 34288279215))) (node (node (lf 2285640201) (lf 17482178690124) (lf 2285640201) (lf 2285640201)) (node (lf 25681548943) (lf 7260785578898476) (lf 25681548943) (lf 25681548943)) (node (lf 5984586550283113484) (lf 6697144399978510) (lf 5984586550283113484) (lf 5984586550283113484)) (lf 32298555)) (node (node (lf 12528190825606) (lf 27421874206) (lf 12528190825606) (lf 12528190825606)) (node (lf 8527424342803602) (lf 28356696076) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 36375) (lf 6274522567693348) (lf 36375) (lf 36375)) (lf 206095))) (node (node (node (lf 68101) (lf 214357) (lf 68101) (lf 68101)) (node (lf 86569) (lf 17338547059740) (lf 86569) (lf 86569)) (node (lf 8740170285) (lf 11700580406280) (lf 8740170285) (lf 8740170285)) (node (lf 118375) (lf 34404333610) (lf 118375) (lf 118375))) (node (node (lf 4830534739116168196) (lf 51204136) (lf 4830534739116168196) (lf 4830534739116168196)) (node (lf 8199096845) (lf 6767377853209630) (lf 8199096845) (lf 8199096845)) (node (lf 17070641) (lf 11701129860108) (lf 17070641) (lf 17070641)) (node (lf 30729779) (lf 34409577532) (lf 30729779) (lf 30729779))) (node (node (lf 10884489737) (lf 11564209944592) (lf 10884489737) (lf 10884489737)) (node (lf 6589010449) (lf 6556824327711796) (lf 6589010449) (lf 6589010449)) (node (lf 6020685853485732878) (lf 16798728120334) (lf 6020685853485732878) (lf 6020685853485732878)) (lf 13378667733375036)) (node (node (lf 16005645) (lf 23398997036) (lf 16005645) (lf 16005645)) (node (lf 32930883237) (lf 14523476500522) (lf 32930883237) (lf 32930883237)) (node (lf 63069) (lf 6697284791723044) (lf 63069) (lf 63069)) (lf 207141))) (node (node (node (lf 43326085) (lf 203117) (lf 43326085) (lf 43326085)) (node (lf 31317118601) (lf 12805191785500) (lf 31317118601) (lf 31317118601)) (node (lf 8740697631) (lf 31174195208) (lf 8740697631) (lf 8740697631)) (node (lf 61196456) (lf 7330605104653360) (lf 61196456) (lf 61196456))) (node (node (lf 14041895736452) (lf 24201947164) (lf 14041895736452) (lf 14041895736452)) (node (lf 6589011495) (lf 8880501778585630) (lf 6589011495) (lf 6589011495)) (node (lf 15696548432578) (lf 14312462645260) (lf 15696548432578) (lf 15696548432578)) (node (lf 34021427925) (lf 34423760956) (lf 34021427925) (lf 34021427925))) (node (node (lf 75283) (lf 6767375974161424) (lf 75283) (lf 75283)) (node (lf 23802501777) (lf 8954172010985524) (lf 23802501777) (lf 23802501777)) (node (lf 41551) (lf 12114507882516) (lf 41551) (lf 41551)) (lf 34560931575)) (node (node (lf 17055249) (lf 28499814446) (lf 17055249) (lf 17055249)) (node (lf 48064167) (lf 28366633010) (lf 48064167) (lf 48064167)) (node (lf 24418845) (lf 17618535745572) (lf 24418845) (lf 24418845)) (lf 198961))) (node (node (node (lf 43855495) (lf 215971) (lf 43855495) (lf 43855495)) (node (lf 5372023466279846922) (lf 14043220831260) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 17062190623) (lf 17624970881032) (lf 17062190623) (lf 17062190623)) (node (lf 28613165) (lf 7331842055243824) (lf 28613165) (lf 28613165))) (node (node (lf 27824824975) (lf 14044990838828) (lf 27824824975) (lf 27824824975)) (node (lf 14910508559) (lf 7260785042027560) (lf 14910508559) (lf 14910508559)) (node (lf 44044421128) (lf 16374054836236) (lf 44044421128) (lf 44044421128)) (node (lf 66973427) (lf 17624181300292) (lf 66973427) (lf 66973427))) (node (node (lf 28635900563) (lf 47212572) (lf 28635900563) (lf 28635900563)) (node (lf 15449482771) (lf 8880506341988416) (lf 15449482771) (lf 15449482771)) (node (lf 108179) (lf 17617726241812) (lf 108179) (lf 108179)) (lf 34560669888)) (node (node (lf 5263726381305709572) (lf 33870641206) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 50425000) (lf 5005819820644360) (lf 50425000) (lf 50425000)) (node (lf 58987) (lf 31182059558) (lf 58987) (lf 58987)) (lf 203069)))) (node (node (node (node (lf 83589) (lf 211277) (lf 83589) (lf 83589)) (node (lf 5299825684776764422) (lf 33878505556) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 17205014647962) (lf 5992631513925640) (lf 17205014647962) (lf 17205014647962)) (node (lf 28625477) (lf 17615852953642) (lf 28625477) (lf 28625477))) (node (node (lf 44898955) (lf 37783056) (lf 44898955) (lf 44898955)) (node (lf 8199099941) (lf 17482429013020) (lf 8199099941) (lf 8199099941)) (node (lf 25683648159) (lf 15964967028748) (lf 25683648159) (lf 25683648159)) (node (lf 17486886575278) (lf 23919097906) (lf 17486886575278) (lf 17486886575278))) (node (node (lf 4464137) (lf 22586347536) (lf 4464137) (lf 4464137)) (node (lf 32128196263) (lf 6556686083450926) (lf 32128196263) (lf 32128196263)) (node (lf 28105348749) (lf 14312731080718) (lf 28105348749) (lf 28105348749)) (lf 66451131)) (node (node (lf 15481371) (lf 34132786206) (lf 15481371) (lf 15481371)) (node (lf 15719492147) (lf 14523739169812) (lf 15719492147) (lf 15719492147)) (node (lf 111303) (lf 11704351085604) (lf 111303) (lf 111303)) (lf 206101))) (node (node (node (lf 18092549) (lf 210263) (lf 18092549) (lf 18092549)) (node (lf 6587435529) (lf 12804386476060) (lf 6587435529) (lf 6587435529)) (node (lf 16794286621) (lf 12112897269768) (lf 16794286621) (lf 16794286621)) (node (lf 61198023) (lf 15969269876778) (lf 61198023) (lf 61198023))) (node (node (lf 4830535840239196676) (lf 51213370) (lf 4830535840239196676) (lf 4830535840239196676)) (node (lf 5408123594653059084) (lf 6556821374921758) (lf 5408123594653059084) (lf 5408123594653059084)) (node (lf 34544647857) (lf 6697144131543052) (lf 34544647857) (lf 34544647857)) (node (lf 65922739) (lf 34411153468) (lf 65922739) (lf 65922739))) (node (node (lf 28089589389) (lf 12801165244432) (lf 28089589389) (lf 28089589389)) (node (lf 12869137) (lf 8879267780785204) (lf 12869137) (lf 12869137)) (node (lf 32132931215) (lf 6696320571557908) (lf 32132931215) (lf 32132931215)) (lf 34560407285)) (node (node (lf 8138255) (lf 25814925356) (lf 8138255) (lf 8138255)) (node (lf 64318101) (lf 14526160865322) (lf 64318101) (lf 64318101)) (node (lf 6237280849675981850) (lf 13491047004196) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 202023))) (node (node (node (lf 51726981) (lf 213361) (lf 51726981) (lf 51726981)) (node (lf 44386953) (lf 14591904996380) (lf 44386953) (lf 44386953)) (node (lf 17062723127) (lf 15968455654408) (lf 17062723127) (lf 17062723127)) (node (lf 29152811) (lf 13080339183664) (lf 29152811) (lf 29152811))) (node (node (lf 10611335695) (lf 25812566044) (lf 10611335695) (lf 10611335695)) (node (lf 6589009423) (lf 8951420279105566) (lf 6589009423) (lf 6589009423)) (node (lf 8036632797480068) (lf 16786373244940) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 17350255036628) (lf 31188375614) (lf 17350255036628) (lf 17350255036628))) (node (node (lf 40708755) (lf 8949356815739920) (lf 40708755) (lf 40708755)) (node (lf 25950509737) (lf 8950049110786102) (lf 25950509737) (lf 25950509737)) (node (lf 21273105) (lf 8597101312237588) (lf 21273105) (lf 21273105)) (lf 34560929471)) (node (node (lf 22051) (lf 25011713076) (lf 22051) (lf 22051)) (node (lf 64847543) (lf 16795918985266) (lf 64847543) (lf 64847543)) (node (lf 48671) (lf 31181559844) (lf 48671) (lf 48671)) (lf 199987))) (node (node (node (lf 10756617) (lf 199555) (lf 10756617) (lf 10756617)) (node (lf 23533541003) (lf 17479207775260) (lf 23533541003) (lf 23533541003)) (node (lf 25954186935) (lf 15962014227468) (lf 25954186935) (lf 25954186935)) (node (lf 29152815) (lf 15970882068528) (lf 29152815) (lf 29152815))) (node (node (lf 27829018251) (lf 13218341486644) (lf 27829018251) (lf 27829018251)) (node (lf 25682075307) (lf 7261197358891048) (lf 25682075307) (lf 25682075307)) (node (lf 61709003) (lf 8384070127462414) (lf 61709003) (lf 61709003)) (node (lf 64868023) (lf 34420662352) (lf 64868023) (lf 64868023))) (node (node (lf 28501420690) (lf 53516316) (lf 28501420690) (lf 28501420690)) (node (lf 25146780339) (lf 8951424842508352) (lf 25146780339) (lf 25146780339)) (node (lf 11969020132100116) (lf 15970874728468) (lf 11969020132100116) (lf 11969020132100116)) (lf 206083)) (node (node (lf 24337795717) (lf 27697650746) (lf 24337795717) (lf 24337795717)) (node (lf 8471737899) (lf 6694669693491208) (lf 8471737899) (lf 8471737899)) (node (lf 120549) (lf 8386959566732326) (lf 120549) (lf 120549)) (lf 201023)))) (node (node (node (node (lf 83591) (lf 218445) (lf 83591) (lf 83591)) (node (lf 31052354215) (lf 11840967949340) (lf 31052354215) (lf 31052354215)) (node (lf 8740173341) (lf 7329637663262728) (lf 8740173341) (lf 8740173341)) (node (lf 26511909) (lf 17616121390122) (lf 26511909) (lf 26511909))) (node (node (lf 44906123) (lf 13423689620496) (lf 44906123) (lf 44906123)) (node (lf 14645746219) (lf 6133646834028574) (lf 14645746219) (lf 14645746219)) (node (lf 8950050334534830) (lf 15965235465228) (lf 8950050334534830) (lf 8950050334534830)) (node (lf 29139505) (lf 17617734106162) (lf 29139505) (lf 29139505))) (node (node (lf 21242383) (lf 24465402896) (lf 21242383) (lf 21242383)) (node (lf 8386960926004390) (lf 6767929756511278) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 14321218848908) (lf 34396993550) (lf 14321218848908) (lf 14321218848908)) (lf 65922747)) (node (node (lf 49102491) (lf 24471694376) (lf 49102491) (lf 49102491)) (node (lf 8201194005) (lf 14522669618212) (lf 8201194005) (lf 8201194005)) (node (lf 126675) (lf 6697147352768548) (lf 126675) (lf 126675)) (lf 220445))) (node (node (node (lf 9710085) (lf 212315) (lf 9710085) (lf 9710085)) (node (lf 44388005) (lf 12392604915740) (lf 44388005) (lf 44388005)) (node (lf 16793229853) (lf 12112909852680) (lf 16793229853) (lf 16793229853)) (node (lf 64868007) (lf 31183132714) (lf 64868007) (lf 64868007))) (node (node (lf 23257750149) (lf 53577292) (lf 23257750149) (lf 23257750149)) (node (lf 23801973389) (lf 7471889933956126) (lf 23801973389) (lf 23801973389)) (node (lf 101059) (lf 12113446723596) (lf 101059) (lf 101059)) (node (lf 32827989) (lf 60872764) (lf 32827989) (lf 32827989))) (node (node (lf 23794621065) (lf 17474107488272) (lf 23794621065) (lf 23794621065)) (node (lf 17064493) (lf 7472305203609652) (lf 17064493) (lf 17064493)) (node (lf 14321487285390) (lf 8596276678510612) (lf 14321487285390) (lf 14321487285390)) (lf 66450676)) (node (node (lf 25677346447) (lf 33868019756) (lf 25677346447) (lf 25677346447)) (node (lf 8470160935) (lf 16795916888106) (lf 8470160935) (lf 8470160935)) (node (lf 128715) (lf 16377276037156) (lf 128715) (lf 128715)) (lf 197931))) (node (node (node (lf 10231303) (lf 219505) (lf 10231303) (lf 10231303)) (node (lf 61170345) (lf 13218315528220) (lf 61170345) (lf 61170345)) (node (lf 8471211567) (lf 8388192490790920) (lf 8471211567) (lf 8471211567)) (node (lf 65918635) (lf 23650662448) (lf 65918635) (lf 65918635))) (node (node (lf 4866635141830415366) (lf 27691621404) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 8468059687) (lf 7259960408300584) (lf 8468059687) (lf 8468059687)) (node (lf 60657287) (lf 15969262012428) (lf 60657287) (lf 60657287)) (node (lf 17350251358388) (lf 17624179727422) (lf 17350251358388) (lf 17350251358388))) (node (node (lf 7400970914441363) (lf 8949631693648912) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 13217941772456) (lf 7261199774810170) (lf 13217941772456) (lf 13217941772456)) (node (lf 54894225) (lf 8597238751192084) (lf 54894225) (lf 54894225)) (lf 17626477227198)) (node (node (lf 87715) (lf 28501387316) (lf 87715) (lf 87715)) (node (lf 8668436843023510) (lf 32804497468) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 131288) (lf 16377276061732) (lf 131288) (lf 131288)) (lf 213303))) (node (node (node (lf 11564235426948) (lf 213919) (lf 11564235426948) (lf 11564235426948)) (node (lf 25144678027) (lf 14593515615260) (lf 25144678027) (lf 25144678027)) (node (lf 25954184879) (lf 6202638773266444) (lf 25954184879) (lf 25954184879)) (node (lf 33349167) (lf 17620149510192) (lf 33349167) (lf 33349167))) (node (node (lf 27829026447) (lf 14182024780864) (lf 27829026447) (lf 27829026447)) (node (lf 23802498703) (lf 8954170400372776) (lf 23802498703) (lf 23802498703)) (node (lf 8247326714725514) (lf 11289081432078) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 98626676) (lf 67227756) (lf 98626676) (lf 98626676))) (node (node (lf 77335) (lf 66649116) (lf 77335) (lf 77335)) (node (lf 32664021683) (lf 14522662278152) (lf 32664021683) (lf 32664021683)) (node (lf 16796599297220) (lf 34420631572) (lf 16796599297220) (lf 16796599297220)) (lf 198921)) (node (node (lf 30781295237) (lf 27430787136) (lf 30781295237) (lf 30781295237)) (node (lf 5660817894048293930) (lf 9639008671752) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 120551) (lf 16386417548326) (lf 120551) (lf 120551)) (lf 217409))))) (node (node (node (node (node (lf 34309) (lf 204101) (lf 34309) (lf 34309)) (node (lf 8034429470852228) (lf 27702369356) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 33738815147) (lf 7328125834763272) (lf 33738815147) (lf 33738815147)) (node (lf 120515) (lf 12117460672554) (lf 120515) (lf 120515))) (node (node (lf 22586397316) (lf 210303) (lf 22586397316) (lf 22586397316)) (node (lf 8245948021818506) (lf 14594320924700) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 34276212383) (lf 5992632050796556) (lf 34276212383) (lf 34276212383)) (node (lf 34288291535) (lf 16378886674480) (lf 34288291535) (lf 34288291535))) (node (node (lf 7259959083474566) (lf 14595952257100) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 25681548967) (lf 8878854390179884) (lf 25681548967) (lf 25681548967)) (node (lf 5984586550283113540) (lf 15965772862478) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 32831091) (lf 34423761004) (lf 32831091) (lf 32831091))) (node (node (lf 41758343) (lf 24469072926) (lf 41758343) (lf 41758343)) (node (lf 8527424343074466) (lf 14523468636172) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 42567) (lf 15965241756708) (lf 42567) (lf 42567)) (lf 197903))) (node (node (node (lf 83603) (lf 218447) (lf 83603) (lf 83603)) (node (lf 8104385361822854) (lf 14039999593500) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 8202770973) (lf 7329775102217224) (lf 8202770973) (lf 8202770973)) (node (lf 64342693) (lf 22845356074) (lf 64342693) (lf 64342693))) (node (node (lf 10346570253) (lf 83484) (lf 10346570253) (lf 10346570253)) (node (lf 8200149517) (lf 8878027877404702) (lf 8200149517) (lf 8200149517)) (node (lf 8740698673) (lf 6907838048785420) (lf 8740698673) (lf 8740698673)) (node (lf 49421000752) (lf 25529711676) (lf 49421000752) (lf 49421000752))) (node (node (lf 21242381) (lf 28491950096) (lf 21242381) (lf 21242381)) (node (lf 90673) (lf 8880641365023790) (lf 90673) (lf 90673)) (node (lf 14919441935) (lf 8388193296097294) (lf 14919441935) (lf 14919441935)) (lf 16807942717)) (node (node (lf 8194897421) (lf 28498241576) (lf 8194897421) (lf 8194897421)) (node (lf 47539861) (lf 22036641828) (lf 47539861) (lf 47539861)) (node (lf 16934037458070) (lf 8597103459721252) (lf 16934037458070) (lf 16934037458070)) (lf 199973))) (node (node (node (lf 43324037) (lf 202083) (lf 43324037) (lf 43324037)) (node (lf 31319216807) (lf 17477865592860) (lf 31319216807) (lf 31319216807)) (node (lf 97855) (lf 13074970474504) (lf 97855) (lf 97855)) (node (lf 31333140648) (lf 34404358186) (lf 31333140648) (lf 31333140648))) (node (node (lf 14038137640068) (lf 66684542) (lf 14038137640068) (lf 14038137640068)) (node (lf 23264315532) (lf 7472302250819614) (lf 23264315532) (lf 23264315532)) (node (lf 5840189336935760900) (lf 15966846084108) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 34021435093) (lf 32779589692) (lf 34021435093) (lf 34021435093))) (node (node (lf 14317311564940) (lf 6766963657297936) (lf 14317311564940) (lf 14317311564940)) (node (lf 5478632320136138768) (lf 8880642170330164) (lf 5478632320136138768) (lf 5478632320136138768)) (node (lf 21274189) (lf 11702203601940) (lf 21274189) (lf 21274189)) (lf 13449173914926142)) (node (node (lf 13078081645710) (lf 25815449646) (lf 13078081645710) (lf 13078081645710)) (node (lf 10915271640894486) (lf 14527773057072) (lf 10915271640894486) (lf 10915271640894486)) (node (lf 32815701) (lf 17617730436132) (lf 32815701) (lf 32815701)) (lf 208171))) (node (node (node (lf 39657095) (lf 211321) (lf 39657095) (lf 39657095)) (node (lf 7931189803) (lf 17478939338780) (lf 7931189803) (lf 7931189803)) (node (lf 8470158879) (lf 16798726547464) (lf 8470158879) (lf 8470158879)) (node (lf 28625485) (lf 13080351243312) (lf 28625485) (lf 28625485))) (node (node (lf 23526186631) (lf 34134096924) (lf 23526186631) (lf 23526186631)) (node (lf 14910510607) (lf 6556822717099048) (lf 14910510607) (lf 14910510607)) (node (lf 44044422212) (lf 16386410732556) (lf 44044422212) (lf 44044422212)) (node (lf 60983) (lf 34420656196) (lf 60983) (lf 60983))) (node (node (lf 9716666117399556) (lf 44060700) (lf 9716666117399556) (lf 9716666117399556)) (node (lf 91699) (lf 8880642975636538) (lf 91699) (lf 91699)) (node (lf 109267) (lf 16787446986772) (lf 109267) (lf 109267)) (lf 34560932545)) (node (node (lf 5263726381306497570) (lf 27428165686) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 25817606312) (lf 32004744814) (lf 25817606312) (lf 25817606312)) (node (lf 58981) (lf 12116923801638) (lf 58981) (lf 58981)) (lf 215355)))) (node (node (node (node (lf 69253) (lf 214345) (lf 69253) (lf 69253)) (node (lf 5299825684777029154) (lf 28508203086) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 17205419664554) (lf 7328538151626760) (lf 17205419664554) (lf 17205419664554)) (node (lf 8530729332999330) (lf 12117473255466) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 11279883) (lf 217471) (lf 11279883) (lf 11279883)) (node (lf 8200149547) (lf 17344721098780) (lf 8200149547) (lf 8200149547)) (node (lf 25684696735) (lf 6696319497816076) (lf 25684696735) (lf 25684696735)) (node (lf 17486886587598) (lf 13080607619122) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 4464141) (lf 17345813477460) (lf 4464141) (lf 4464141)) (node (lf 32128196267) (lf 8949635451745324) (lf 32128196267) (lf 32128196267)) (node (lf 5984586549879670796) (lf 12113715159054) (lf 5984586549879670796) (lf 5984586549879670796)) (lf 66976507)) (node (node (lf 79387) (lf 27690310686) (lf 79387) (lf 79387)) (node (lf 92725) (lf 16795909023756) (lf 92725) (lf 92725)) (node (lf 60951) (lf 11704338502692) (lf 60951) (lf 60951)) (lf 212243))) (node (node (node (lf 3412485) (lf 217429) (lf 3412485) (lf 3412485)) (node (lf 6587436581) (lf 17475986537500) (lf 6587436581) (lf 6587436581)) (node (lf 8740170269) (lf 7330049980126216) (lf 8740170269) (lf 8740170269)) (node (lf 29150759) (lf 15968464567338) (lf 29150759) (lf 29150759))) (node (node (lf 4830535838627795972) (lf 51207214) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 14645746213) (lf 6767790170073118) (lf 14645746213) (lf 14645746213)) (node (lf 21998972991536) (lf 8596687921632268) (lf 21998972991536) (lf 21998972991536)) (node (lf 64875251) (lf 14319978842172) (lf 64875251) (lf 64875251))) (node (node (lf 21258769) (lf 11976528377872) (lf 21258769) (lf 21258769)) (node (lf 12869161) (lf 7471618008837172) (lf 12869161) (lf 12869161)) (node (lf 6020685853485730830) (lf 34397018126) (lf 6020685853485730830) (lf 6020685853485730830)) (lf 13378667733366844)) (node (node (lf 8194894349) (lf 24204306476) (lf 8194894349) (lf 8194894349)) (node (lf 32930883221) (lf 14523744937002) (lf 32930883221) (lf 32930883221)) (node (lf 42571) (lf 7330603494040612) (lf 42571) (lf 42571)) (lf 208165))) (node (node (node (lf 51714693) (lf 209261) (lf 51714693) (lf 51714693)) (node (lf 46486181) (lf 13217510218780) (lf 46486181) (lf 46486181)) (node (lf 17062723131) (lf 18281953288) (lf 17062723131) (lf 17062723131)) (node (lf 120427) (lf 15966855521328) (lf 120427) (lf 120427))) (node (node (lf 14041896524420) (lf 24470383644) (lf 14041896524420) (lf 14041896524420)) (node (lf 6589011471) (lf 8950870523287582) (lf 6589011471) (lf 6589011471)) (node (lf 14595961226372) (lf 31175243788) (lf 14595961226372) (lf 14595961226372)) (node (lf 34021427893) (lf 15969275119678) (lf 34021427893) (lf 34021427893))) (node (node (lf 13380115) (lf 6767788291024912) (lf 13380115) (lf 13380115)) (node (lf 25950510761) (lf 6768205708162102) (lf 25950510761) (lf 25950510761)) (node (lf 21274129) (lf 7330463907602452) (lf 21274129) (lf 21274129)) (lf 34560931567)) (node (node (lf 17054225) (lf 33868544046) (lf 17054225) (lf 17054225)) (node (lf 48064151) (lf 14526162962482) (lf 48064151) (lf 48064151)) (node (lf 32815645) (lf 15970878922788) (lf 32815645) (lf 32815645)) (lf 201009))) (node (node (node (lf 52252295) (lf 217465) (lf 52252295) (lf 52252295)) (node (lf 5372024290913567754) (lf 14180660309020) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 5730834862954798110) (lf 5780013988191244) (lf 5730834862954798110) (lf 5730834862954798110)) (node (lf 16805829165) (lf 15969271449648) (lf 16805829165) (lf 16805829165))) (node (node (lf 27829019279) (lf 12805194150958) (lf 27829019279) (lf 27829019279)) (node (lf 14914706959) (lf 7471891276133416) (lf 14914706959) (lf 14914706959)) (node (lf 104011) (lf 16786373269516) (lf 104011) (lf 104011)) (node (lf 64874167) (lf 31193094224) (lf 64874167) (lf 64874167))) (node (node (lf 28635900549) (lf 47737884) (lf 28635900549) (lf 28635900549)) (node (lf 5514450355327091730) (lf 8950875086690368) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 109141) (lf 15969264109588) (lf 109141) (lf 109141)) (lf 199555)) (node (node (lf 24338846373) (lf 34139077686) (lf 24338846373) (lf 24338846373)) (node (lf 50423976) (lf 5779876012365832) (lf 50423976) (lf 50423976)) (node (lf 58947) (lf 22308485158) (lf 58947) (lf 58947)) (lf 205117)))) (node (node (node (node (lf 99973) (lf 212301) (lf 99973) (lf 99973)) (node (lf 24607806119) (lf 34146942036) (lf 24607806119) (lf 24607806119)) (node (lf 8809174868251802) (lf 6203737748031496) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 28625445) (lf 12254899627050) (lf 28625445) (lf 28625445))) (node (node (lf 53287563) (lf 51191824) (lf 53287563) (lf 53287563)) (node (lf 6051088909) (lf 17345794844700) (lf 6051088909) (lf 6051088909)) (node (lf 34275684015) (lf 11288812996620) (lf 34275684015) (lf 34275684015)) (node (lf 17486885526702) (lf 16379155085362) (lf 17486885526702) (lf 17486885526702))) (node (node (lf 6581132809) (lf 23123220496) (lf 6581132809) (lf 6581132809)) (node (lf 32123997839) (lf 6767792317556782) (lf 32123997839) (lf 32123997839)) (node (lf 27567950477) (lf 31175768078) (lf 27567950477) (lf 27567950477)) (lf 66975475)) (node (node (lf 15482395) (lf 23129511976) (lf 15482395) (lf 15482395)) (node (lf 7126927893) (lf 28358768660) (lf 7126927893) (lf 7126927893)) (node (lf 126681) (lf 8385584908751908) (lf 126681) (lf 126681)) (lf 212253))) (node (node (node (lf 5511685) (lf 213335) (lf 5511685) (lf 5511685)) (node (lf 20347418332196) (lf 14178781253660) (lf 20347418332196) (lf 20347418332196)) (node (lf 8201198109) (lf 6697143594672136) (lf 8201198109) (lf 8201198109)) (node (lf 61197991) (lf 17618537318442) (lf 61197991) (lf 61197991))) (node (node (lf 23257750155) (lf 50415168) (lf 23257750155) (lf 23257750155)) (node (lf 23801976485) (lf 6767927609027614) (lf 23801976485) (lf 23801976485)) (node (lf 67470001) (lf 6908250365648908) (lf 67470001) (lf 67470001)) (node (lf 8813030826419378) (lf 31193079868) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 23794622089) (lf 13213483677712) (lf 23794622089) (lf 23794622089)) (node (lf 6588486161) (lf 8949636525487156) (lf 6588486161) (lf 6588486161)) (node (lf 32132404879) (lf 7329639273875476) (lf 32132404879) (lf 32132404879)) (lf 34426189044)) (node (node (lf 16530959) (lf 27425544236) (lf 16530959) (lf 16530959)) (node (lf 32930876053) (lf 31193912362) (lf 32930876053) (lf 32930876053)) (node (lf 108235) (lf 14315683870756) (lf 108235) (lf 108235)) (lf 204071))) (node (node (node (lf 69127) (lf 215409) (lf 69127) (lf 69127)) (node (lf 61166245) (lf 17340694551580) (lf 61166245) (lf 61166245)) (node (lf 8740691487) (lf 7331836686534664) (lf 8740691487) (lf 8740691487)) (node (lf 65920747) (lf 13492657616944) (lf 65920747) (lf 65920747))) (node (node (lf 10615529999) (lf 26222821404) (lf 10615529999) (lf 10615529999)) (node (lf 14911036967) (lf 8954169058195486) (lf 14911036967) (lf 14911036967)) (node (lf 40519) (lf 34396469260) (lf 40519) (lf 40519)) (node (lf 17350255036596) (lf 16386423839806) (lf 17350255036596) (lf 17350255036596))) (node (node (lf 47000211) (lf 6768200607888400) (lf 47000211) (lf 47000211)) (node (lf 23801975441) (lf 8880504999811126) (lf 23801975441) (lf 23801975441)) (node (lf 41489) (lf 12251946837012) (lf 41489) (lf 41489)) (lf 34560925375)) (node (node (lf 26147) (lf 25817022516) (lf 26147) (lf 26147)) (node (lf 48058007) (lf 28371355708) (lf 48058007) (lf 48058007)) (node (lf 67482321) (lf 16386417024036) (lf 67482321) (lf 67482321)) (lf 202035))) (node (node (node (lf 9291425160367108) (lf 201607) (lf 9291425160367108) (lf 9291425160367108)) (node (lf 31587130027) (lf 13219120837660) (lf 31587130027) (lf 31587130027)) (node (lf 25954186927) (lf 9776984497164) (lf 25954186927) (lf 25954186927)) (node (lf 29150799) (lf 14317301833776) (lf 29150799) (lf 29150799))) (node (node (lf 23529856647) (lf 13219146793018) (lf 23529856647) (lf 23529856647)) (node (lf 23802500751) (lf 8950047231737896) (lf 23802500751) (lf 23802500751)) (node (lf 53843595) (lf 5992632319232014) (lf 53843595) (lf 53843595)) (node (lf 17487962426550) (lf 16383181641808) (lf 17487962426550) (lf 17487962426550))) (node (node (lf 14592727393412) (lf 54041628) (lf 14592727393412) (lf 14592727393412)) (node (lf 24609384083) (lf 8954173621598272) (lf 24609384083) (lf 24609384083)) (node (lf 11970670339859476) (lf 8388194101403668) (lf 11970670339859476) (lf 11970670339859476)) (lf 207763)) (node (node (lf 30783394469) (lf 28502960186) (lf 30783394469) (lf 30783394469)) (node (lf 8202774059) (lf 6905775927597064) (lf 8202774059) (lf 8202774059)) (node (lf 124645) (lf 17617730960422) (lf 124645) (lf 124645)) (lf 211265)))) (node (node (node (node (lf 99975) (lf 210255) (lf 99975) (lf 99975)) (node (lf 24607805063) (lf 11978407427100) (lf 24607805063) (lf 24607805063)) (node (lf 16794286651) (lf 15964965980168) (lf 16794286651) (lf 16794286651)) (node (lf 64344805) (lf 13079533877290) (lf 64344805) (lf 64344805))) (node (node (lf 53302923) (lf 12528860032016) (lf 53302923) (lf 53302923)) (node (lf 14641550861) (lf 6415121812836382) (lf 14641550861) (lf 14641550861)) (node (lf 8950050334534814) (lf 6204150601765900) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 28615217) (lf 31185229874) (lf 28615217) (lf 28615217))) (node (node (lf 4463113) (lf 25002275856) (lf 4463113) (lf 4463113)) (node (lf 8385998717799566) (lf 6768204634420270) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 27971130508) (lf 8386956345506830) (lf 27971130508) (lf 27971130508)) (lf 65918651)) (node (node (lf 49100435) (lf 25008567336) (lf 49100435) (lf 49100435)) (node (lf 15719492133) (lf 14523474927652) (lf 15719492133) (lf 15719492133)) (node (lf 108183) (lf 6908253586874404) (lf 108183) (lf 108183)) (lf 210207))) (node (node (node (lf 18098693) (lf 218459) (lf 18098693) (lf 18098693)) (node (lf 22726658697) (lf 12804923349020) (lf 22726658697) (lf 22726658697)) (node (lf 5694805928496355356) (lf 8385993467518984) (lf 5694805928496355356) (lf 5694805928496355356)) (node (lf 60657319) (lf 16798735460394) (lf 60657319) (lf 60657319))) (node (node (lf 27552717445) (lf 54101582) (lf 27552717445) (lf 27552717445)) (node (lf 12117892221068) (lf 8879264827995166) (lf 12117892221068) (lf 12117892221068)) (node (lf 102083) (lf 8385994004389900) (lf 102083) (lf 102083)) (node (lf 32827957) (lf 32004693052) (lf 32827957) (lf 32827957))) (node (node (lf 28089588361) (lf 6414432739015696) (lf 28089588361) (lf 28089588361)) (node (lf 12868113) (lf 8879680097648692) (lf 12868113) (lf 12868113)) (node (lf 16383207117966) (lf 8385307883359252) (lf 16383207117966) (lf 16383207117966)) (lf 67238644)) (node (node (lf 21381065870) (lf 34136456236) (lf 21381065870) (lf 21381065870)) (node (lf 7395364375) (lf 34415137834) (lf 7395364375) (lf 7395364375)) (node (lf 104091) (lf 16789594470436) (lf 104091) (lf 104091)) (lf 199979))) (node (node (node (lf 37556871) (lf 199029) (lf 37556871) (lf 37556871)) (node (lf 31319216777) (lf 14042952394780) (lf 31319216777) (lf 31319216777)) (node (lf 8471211551) (lf 8599298724896776) (lf 8471211551) (lf 8471211551)) (node (lf 61707947) (lf 16378886649904) (lf 61707947) (lf 61707947))) (node (node (lf 4866635143709728262) (lf 28496930844) (lf 4866635143709728262) (lf 4866635143709728262)) (node (lf 6319525391) (lf 8948810281147432) (lf 6319525391) (lf 6319525391)) (node (lf 15833180767366) (lf 13487836268556) (lf 15833180767366) (lf 15833180767366)) (node (lf 126583) (lf 15970887311428) (lf 126583) (lf 126583))) (node (node (lf 76309) (lf 7190825392963600) (lf 76309) (lf 76309)) (node (lf 12186746441872) (lf 8879680902955066) (lf 12186746441872) (lf 12186746441872)) (node (lf 54893201) (lf 13076581087252) (lf 54893201) (lf 54893201)) (lf 17626477223102)) (node (node (lf 91811) (lf 33870116916) (lf 91811) (lf 91811)) (node (lf 50687669) (lf 31193922622) (lf 50687669) (lf 50687669)) (node (lf 131280) (lf 16789594495012) (lf 131280) (lf 131280)) (lf 214327))) (node (node (node (lf 19363335300) (lf 215421) (lf 19363335300) (lf 19363335300)) (node (lf 31590276779) (lf 17342305170460) (lf 31590276779) (lf 31590276779)) (node (lf 25954184863) (lf 10189288777740) (lf 25954184863) (lf 25954184863)) (node (lf 29138479) (lf 31184705584) (lf 29138479) (lf 29138479))) (node (node (lf 6132957785691270) (lf 14594751899712) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 32124526247) (lf 6556685815015468) (lf 32124526247) (lf 32124526247)) (node (lf 105037) (lf 17614234994702) (lf 105037) (lf 105037)) (node (lf 192630) (lf 16799557019758) (lf 192630) (lf 192630))) (node (node (lf 14429715) (lf 22590017566) (lf 14429715) (lf 14429715)) (node (lf 25146779283) (lf 31193894920) (lf 25146779283) (lf 25146779283)) (node (lf 14872050501780) (lf 34398590996) (lf 14872050501780) (lf 14872050501780)) (lf 198925)) (node (node (lf 6345029317903492) (lf 27699223616) (lf 6345029317903492) (lf 6345029317903492)) (node (lf 5660817894048293914) (lf 8383519566338056) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 124647) (lf 16798734411814) (lf 124647) (lf 124647)) (lf 220481))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x62f85427cb8bd66179f8a1fa98a63b7983a61c85420e898b6329812e136811e630980e2599f252f5cbd632d812d2f5cede60e83a261c9896150807a0f28f524328f062f597f20d79f7a6038132164850d2f5cede60e83a261c854201e83ca3d590a24308f52432909a3d390ee3e78c3604a851262d8e4e04b861e18898a6603894e02e868e10882162f48bd63388d8a27f8ae2063809e62b5f7b04582220555f2f3b7983a0e89872150981e01e83ca3d490ca3f698be3de9f81238cfe63de8f620ef8ede60e83a21dd9f7a1e5841a3168bd231798a600480ba62e980e7cb84da6178cb6188813214487e2625894e2388e823484c9f61c83be3b7983a327870a1c48d6662f9f863b7983a30d8f7a0e898961cf83ce3d490ca7e3cfda7e0df8262d5f8b3de8f6213584d22f480121085f831f88ede60e83a27be985e20198a6625894e3938881327cf7a61c83be0ab8c9e7e0870e2fb8bfe32198b17c9c6327c95f833b7983a7e09f8715098957e0c7e23b7983a607807a0e884d6617880662998967a4894e0f28f524328fda0d5887d327cede60e82ae607807a3de8f6261398720e88bca2f4842200480ba6038c9e1f89f7e617880662998967a4854225383d63d490ca3f6888233198b57dfc3a214684d1327c0420ef98b63278ca67df85126175f7f3298ca2617862262e5f7b3b7983a0e887761e6984e117841d7ddcc9662c5f731168c897dbc4967dacc3e3225f6703784517d8c71e0ed8ede60e98967a487221cf988662f879a35999217d7c3420cf80557d6c3aa3d88f7a10880121364f0343b8f017d5ce4e3385f5344490cd7d3cf823b99e9d7d2ccaa62e5f130cf88217bccc627c44edf7bc8edd3e6cf6243a8f9a1a35f474328fd97d0c94a1f45f3f0e9859610784221de80ba629861a6035f3b32e8b857cdc2366035f3325d8c322b8898d7cbd8b615498957cad0ea3e95f273ab89397c8cb7a28f50c736282d23bbceee4314edf62c8ede3118c8a318812d7c7cc6e3225f1b0358b4d26ac97a26a5f170378b4d7c4ceae3485f0f034844d7c2c44611280322fe8511427cc4e0ec87661004ef33bc909d7c1d0ea3d85f030ec80aa31484097bfcc623224ee73b98f69424cbe23bc909129cc97e0358a7231c89bd7becca61355ef73d890ea3e65ef312b98b142fcd6636b4edf3b790bd7bbcf667bad0ee3df4f2311d83b21799eea1018be62fa8f217bac01e008844e2fe85097b9c29e1b75ee37b58fd57b7ded63bf5edb25e80aa31489a13cac97a02a8c522694eef3bb8f297b5d0ea3de5eb33d990ee3ea4f2311380321424edf0ec857a15b98b662597f26179ed67ac98ae3148ede12784093b7deb262b8c5262d989615e97f215b985e7b58ca6145871e1d8981e3b7874a6214f0b4208f093b7c06e0d7897a04683aa1fb829e1378f7a3b78efe3c881660b489fe2b789a97acc57a5fc856e617811a62d8ca60ea98961458c2a28280767ac9eda62187ee1378f7a3b78efe4258166338835e393981e1db98bd7b6c07625d87561d6981e62f835e2b881662638f06402d0ca4025eb315e97f201d98b62828c2a25d989615b985e7b5811a32983aa14583b2127840a2fb8c4e62f8e4e33890964268ede3b98f7a40284de26387e21fb8ae26219eb26075ed70468ca60ea85160ec802601680aa0fc80a262b981e25d8c2a282835e0598efe3c18ede3b98f7a40284de26387e21fb8ae262198be7b3cd661c550bf12783b27b298ae42f8022016809a02897f26079ece100871e1d2876662198be62583ae0a78d5a2b8835e0b48f223b78fa61b987e21fb87e661798a67b4c5ea1405ecf31198b142fc49e7b298ae0ec83fe101871e1d8874a1d98bea308981e62198be62598b60a78ae20eb8d5a3938d8a42f8ede3e986e61f887ee1f9985e62985ea1415ecb0ec80aa31484057b1c09a0625ec34269ebf4328f517aecc2e01e83d97adccbe04f850d7acc2ae1c55eaf3b9908e2f85eab04c9ea732d85097a8cb522ed5e9f0ea80ba16f84213cfd1123cf5e9b3188c85083cc42321420b08280320835e97359875a36d5e9360e98961ce981d7a3caa67775a737a39a721d09b717a3c73e1d19ac57a2d0d64368ff57a1ce022769e83437902342d9021326d84e61c859a6174c973268be63255e7f2b38b522d35e7b117983d79dcab22798a7979cc12a15c818979bc61679accb63495e67201871a3028511798ccba1425e5f32b8d1d796c82a795ce3e38e8c1d794de2a0e38cb30cd805532bccb232b8b85793d0fa4154f3341690da3cc5e4b2788a11791c9f62a14ef73bd904d790ceae2ec5e3f38a9e3b139882578dce363af5e3338a8e7934bcde638d8ec6188882534acd2e2fe8d2978bc32a21187fd207ccbe2e1481b2078b822065e2b0c183320e35e2730f8c85788c33a0e05e1f1b48789786cd3275e412f62e98b634d9871049c12604b8b85785c3aa17287ea13559230ab871160dc3a20f457ef60d807201997ed60dd9220179835) (ReplayFast.packedGroup 6 0x7cf400b000987200398a616585a66218ede60e83a2002984e1de845e02e868e7bd8419002c6264329f620024627067800261c85963b7983a3e09e92555985d002c19e16998863b7983a0e88f523eb98b231b800a7ef845a7da400b62f8c3635683da00286e5134cc42323419f00398a61698f7a621400300398a616998863de85a6621800262f8d5a3b7983a30d873216583a2134985e067984e17e862a603811e1388f824328f523eb86e600286260f6419f134985e169988600098be3568ede60e873200398a616583a21de86e23ec90a23db8f862f2980e18298ba32a8c5e0674bcb04780ba7e084e1134c5a6621800262f8d5a3b7983a1cc800e62985960e885ee17985f2603984e62e877a02e8c5e1b89eb210a40033b7983a1349fba00043c72f38bc60e88f6a3eb841e0f186e1134c00e629859616998863b7983a0e88bd218a984e1de8bca62e85f2182985e60387f202e842a3d990ee3df84d26254bcb169988600398a63de85963b7983a0e8862a6138bd2169988600398a61de8caa61785ee60380ba10a8f6643b8faa2f69fc21b8462b17985fe7d2985d000c00e62985a662180023168bca1de86292f2cc5a00398a616585a66218ede60e83a22f298ba17c85fe182985e613980e1fc80ba04798b21388c3e3e090ca3da9f721064bcb3168c5e18ad84e62c848e7da400362d800e629859616998863b7983a00090ee3d38f7e3ea862a6178bca3dec7e66254bcb3b7983a2f2855e6254bcb169988600398a6179984e1de8ede60e9fc20e886de00283d918ac3a21fc85327be40033d998b230f98b600398a616585a66218ede60e83a212e8c8a31b984e1de842a00080ba60385ee617853218a98951f3c266062462b16998863b7983a1c8800e62987e616583a20f68f4a43a8f623de84d67ec985e61385ee1de8f9e603419f10a8012138400f3b7983a067985e003862714a9895067cbca3b7983a17a860e61c845e613400f2f28ede60e83a200390ca3e0819e61c845e613862a1899fa5003cbca116859616998863b7983a0e88f523da908e7d6981e17d8602181984e60398ba02e8caa317842a258877600398be1f398b5003c3a21cc8d5a00383d91f3cede60e83a21f3581f2f28ede60e9872117984e18a812d1f3c7ce1c7876a7ae981d7d6cede7ee98392f2c5a66218ede60e83a22f2984e17d860e18a862661c985e62e980e1469fa23e090ca3d49fc57cfc3a23d48f6a0f480021064c9f25e8c4a3274bcb6259f3e61785a66218ede60e872214a9f3e6178ede60e9fbe2f28f4a60390ea18c9f5a62e400f0038be17cfc5a66218ede60e85ea187987262e8c5e7cf8f6243a8f4a7e185a66218ede60e9fc77ef9fc31c898957efcede60e83a20f39fbb30b98b57edc13a2e15ed304a9ed1067c6067d28ede60e83a21658602136811e603419706580220675fb316585e6134985d7d1df463d45faf31b848e3225f930ef9f917eacc4a36b5f5b32a9f597e9d8ba6039fa332a85ce04784d97ddc5fa31b848e7c34bcb02e85be0e88bca1088bc62f483ce7dd9f8d2f2c3a23d88f6643a90ee3d28f7e0f38bca7e35f9f07f9f9b0338b4d3f7d0a23f75f970e492e57e4c2ae1d79ecd7e3c11e16f84d97d6c5c23179f597cbc3be17d87b611248e304c9f2d134cede60e852a0e888e213498ba047860a6035f8b11686c57e0cbd210a5f7f25d8a0a2635f7b04981997ddded63d2501342090117cbc5ee1425f277c18f49785cbfa32258c3258848617d86b95fcc2ae430c0960b84f9f02e8429326cca633845a71699f75324c96218086c5169c5a612e98b11c1c57214345a70ef8ede60e9872169845a117984e62c879a31b845200d8c921c18719324d8723b7983a169845e613845a1e683be62c8c6e114803611285960e887061c4871e1d38752607989662f807a30d85420f68f4a3d490ea4328f7a7e347072fb8c91169d8720ef85a61e68c9a1c1985e3e798c24304f9f1f8801e00d80d23e7980e35986fa5fc98bd1c1d8721698c9a1c19557185812d1c1c79a0ef87067858f9f1f8879a0ef8ede60e80360348712603871e1d4989662f8f9e3d28f5243a90ca3de8fda555985e1679e930479f7d555cede60e854220198a616c9f811c1c7e21e683be2ff870635986fa11598be00780da034980e5fc985e20188127d898a60e385b20db95555fccede60e8c360e8859e146811e1348f824328f520f387460b8981d326c5a61e683be5fc9e922ff8c9a1125e930ef879a1c68036785cc9a11157f3169879a0ef9e165fc803610c871a2fb8c8a62c5e1716998c331b98b15fcc5a61e683be430c452326c49662c48e332a9e15169d8720ef984e238859616a8c9a16b85a660398ba629813232d880614448e361c88e243a8f4a6258f9f3b7983a0e885422f598be1d48d6662d8c2e0f383d27a4808262b8c4a2bd8db5327caf62694bd70e88c361cf83cd238d84e61c83be3b7983a0e88f623de88e2327871e1d387526079896)) (q (ReplayFast.packedGroup 6 0x2c84ee341b8b210a8cf1e0a8401b3b88019109c3a61094e932e98e917ccc07e7cc5fa30ea9fa1238c3ba2385f0f0ed9f0d1b8c3ba1b85e973139e957b3c3be7b35e6f31d9e6d798c3ba798440f0ec840d102c3b2102499b25e8999269c97a2694d6f2b58d6d0aecada0ae44030ec8401101c3b210143ff0ec83fd114c3b611444570ed8455140c3ba140444f0ed844d112c3b611244470ed84452c2cace2c24aff2b38afd2c1cace2c149fb26089f9267c97a26749a325e89a126fc97e26f45130ee8511141c3ba141450f0ee850d142c3ba14247170ef87151c6c3be1c647130ef87111c2c3be1c2470f0ef870d648c3be648600b245a0097fbc9027fb58af37698ad7ddc3b67dd5eb70ee9eb53c8c56e3c860bb0779e7582dc9e628f60b3075a0af0ce891e0e160ab7f08df5418cc3e36a8bfe3224c7f3788c7d416ce1e8134f6b3618f692bacac62e78cd2262a0aa2ba90624169086436910640c8e620d68a2182acb9e0d583523988a22441903b42190393dacac62e788763da60a780a9105274c9ae79289d23d4cf5240b4c8f3118c8d3dace5e0b18f69828cf62273609f7f58e01826c1c20728055825c686824cc9672d608f3259d79822d0d238060873738df5820c9e6810cab228d5f833718e0a443cb9e21d8d7e43ddffa39750573718e0a35e8df643490fa41590f67e04d034da932e340910e1a08b2e3878eca3ae8eb6325a042742607f7a2895d443df4a340d36a340932e4d9883a443937d2f3cbce257607b24a8389443ce16227a07244391123fba0771a0895d81ccba63718e8981bce263888c1d2adcab628d606b2e08e79407d0da4074f3b4008f39819c39e48b60633718e16227a05f37f90ce4448ba64438e893ebd0ca3eb605b3858ba62308dd63a2605738588c278b60533738dfd813c932067604b05f8055811cac62ba4d0334083964da604318186b980fc98a773603b26b89d580dcd5280cd0d643690ad80bc98a2734eeb00690823ba4d03340930142ccdfe33d90b2437602b421906140fd11240f4d034da8d024cb581f3188d1d3edce2a6074e970218189340c33a0e78f2e48b93623738fb678883862cc82fa06881d60769f4a2ed935a4dc937e2a288b28098d023a54fb73cb9362373833a2238926247937e4d68ba637f90ce4448fb6443a0263a482fa340837e0769371808cba6371a021809c8d2804602333e8d4e3a4a01f3ea90a5806cac60b18d822e48aed805c0ea26b8a9e27550b3353904f42d90b134bcde634b98853efc8d2105865a6f44e972e98fc23ef9086436904e4468a5a2d88e95804c4161e45ffb37d9eab7fe90f53fccf6e3fc4d2f38d891a0cea00a2098d2e7aa600f0b782da015600b0c4a0070ce838d800c9e62e15fff2df8a4123ac79a1dc44d323a8ed21345ffb43e90d13cdcf3642191057f7cac635e9fdd7fdce1235f9ff32128e5d7fbcde67facece7e95fe72b18d7a2bb4b032b38da22c05fe324684d12bec1a22be5fdf2bb9fdb41590fa4348df17f5de4e4345fd33718edd3eec7fe3ee8fcb43e8fc97f3ce0a3de5fcb4448fb57f1cd0a7ee5f5337d9f523ed5fc33ea90cd7efc9ae41ad11241a8b217eecdda3788c1d3ffd0023ff5fb3447904b42d90497e9ce1e3ae5f8735f8df5787cdce7875f832e78ac635e8e5e0d58aed7dccdce7dbcba638588c27cf8e897daced62ee5e2f1b49e2d7d9dd727d8cd3a72e5f5b2499e217d2ceca2ee5f3f44391124338dfd603cba6236980d7cdc8f27885ef72af8bb51e2c78a7acd0da3ef5ea738a8e712f3cbce4435e9324398bf3ae8b820e058bb02582e262dc04206658af2b58e2e35b58a71739cbd621ce362498ec561ccace2c04afb0508289043cace2be410b042801e043585f3428d12307584f1ba881960ece1220f8e5d607c6ea208580f33e8e8d555c8fe423c3120e04fb30cd81c20df4fab444910d3e9c86a2f24f9f2e98dd622a8e893dfc33a78888220c183121c44f7b2e98dd62358e893dbd0fa43d4f6b43f8f462bb4f634158f5343e90193d1d0da4164f2f24583127884edf2e98e0a2f28e8a43d90fa4454c7f3188eb5316d0863d14bdb43e8f2d2f3d1123fb4bcb3828e5d0f4c0820f446e304a86167a946df3d890ea3be462731f8c7a2d345a732d8d21134ce36067cde63ae412f0ed8c7e7d9400b3028c120ad8715000c00261c8ede60e9f8600240170258199002c00a62c400f13b8c1d002c5a6621862662f8d5a3b7983a30d800e005984e1258c6e0ed800a067800261c86de1258c6e16998863b7983a0e887761b884d23ec98ae428808204b46270038016189984d1b7c4520349f3518ac12a062462731b9f6d0f1c0960498189003c5a66218ede7f09839002c00261c800e6298956002401700098723b7983a11785a6621800e629877a06785960e89fbe3d290ea3d88fa610680161b7412f3d583d9002c19e000987200398a616585a66218ede60e800a60383c6613862e04b43c71de845e1a38fa243283c6) (ReplayFast.packedGroup 6 0x4b862e33878e716c1cdb26c162df3738dc653a62db24181d60e25e932ee8b2e2cc9e912c8cb2237f609f56a9f825695fbf827a0197dbe01a79390d23608e015a2cba27ef56375a296361f287c67db8db24b68b924ef93a635e8dce85883567665f6f58d87ca1f1a2d64e993aa88f8dce7db93c18b5ce2a39d62d30d59d858b2c8f638d8eba5a5cb2e2ee5693373a0e55a2c7ca4ee56672af8bbd597ce123348e6158dc7ca1f18ed23b58db28b2965e5a596b258d9f6e59956371f28ed23b58db28b296965a487c659796b22599f3e3829fce3a2a14255888d25a2833a58da2cf07e83858b2c7ca1f193a63b58ed225b87ca37393c28b18b8e35e8e0a37d90ce4348faa3db8e863959056334a14234c8d3652f94c22ac9cf58b1c7ca4ef62c30c0a2b98afc9fa2e1622b06ca22a0dc62bb22f9e1d8adcb6a44142130848aba07f6257373a2553c1debe3c162b32cc8bb91e2cd7e1e262a78a9a2b68ac9c0e156993d8adc51a151854265162b314a852e65962a78a99b3664485366c562a78a9990e1539b1d8abc51a152854271362ab14a853272e62a7148851e64662a30a983198a7e282321a29b2ff8db58a5dcc266085367096293028a28f313840d8a2ccfa76e4c6b0688371319cc6a3198b4d8a1cc4e36d628330f8e7d7d1c52a1509c29222c3ce7d1888989fc98a811627b8298bc94a8cd824a8627735fa0ab382a0aa3a256b33718dce5ac6273371a16189be1627f78d824ef626b3718dce4f762671f282e9898c8ee78e625f1aa8591896c4f6307625735e8b8e85862532309e1d893cd8235f9429892e0867f0a059891cfaa816478b7fe9ff50bdcdd61e291190bac2f600982e9890cd7a37d623f3878e7588ec02203f623733e8e9188cc66a33e8d4d88bc1327984f6b3828f69401cbe2401622b3d08a5d889ce162318e89888cd6636d621f04a8509886c09226a62172608b85884cae6883c98628e620b2d2838d10fc43e0156207231a12d880c33a3ed61ff026840d87ec90a3ae5ff33849ff187dce3620861f3007845187bcd0e3418c1d85eccf63828faa85e8e8e068888e0e261eb2739e8237c61e726f8b4d878c2c66b461df3609fda80661db40e9121875dfda2b961d3384906d873cdb2872cd86438c2c621d9acd2c8cb2243861c730f9e26870cbfe36b510b1ff8fd33f4910986fc9ee29061bb3588dad86dc12206261b338d8ec586bcb6228661ab41c901e7ae6153334a15228361a71889e69868c9e241b619f027899d866cb7e28f6197027a19331289a5863c9ae799618b0e381e307881ee01561878538e79860ca5e08b8d4d35bc70235b60d3375a0d185fcc5226a617b3ea903e3828cf63a18b1629761773398ec585cc98635c810d416ceca416616f24c838185acb7a39e6167412911e3a461637f68aed857ca527ec8e85856c1220646157286a1532d88e55853cb7a290443b10e8dea320614b37989323b1614702f80fd850ce0a849cdc6849613f249a13584ec0360b8613738d8eb93d0d04a3d0613381b8b8584bccfa3a3612b3828e85849ccf63a1612328da11f02789a5846c09606246f337786f235b6117294a1132d88e85843c4fa209610b2d48bb1841d11638fcf6e7be48e338f88e1840ce0a83fcdc63a148172058b8583ecf7a7f0a08583dc0420b860f330f9e26833cbfe36a4f633d88ae50c2c30a8334a6f32b8a6e27e60ef024899d83ac9ea2e150d70c590d5839d07237f60a32e2898a828a045838cb527d260df2948d423bdcef642e4afb2958afa2864f532738f5228360db0c18055835cdc6834ce0a3a260cf1bb82b9832cc4a2685fd77f58ae5831c9e629d4dbb33f8a5d36ccdba2fb8db1830c9e229560bf0c182b9809cc761155f8f32b8d252c0cb522c05f7f3858e897b4ceca7b45f0b31089a17becb9e38488563975ebb7ae8df17b9c0aa314840d7b4cde67e95ebb2c589cd79ece1e3ad5e672788a51603c0a6268511333e88d23a450fb33d8a5143bce0a60350eb02280922bf50db0328b4d435c30a01550cb2a48cd22838a5240f902942dcdd680950a30ef9e650f4cc3a0f44fa72e78fa5422c3ba7c2508715c9ed11c1c3ba1c150830e99f8d41fcc2a7df507b1199e790ebc3ae7b950770ea9ef9400c3a27ae441b0e984191b9c3ae1b944230e9842110ac3a610a441f0e9841d136c3aa13644df0ea84dd135c3aa13544e30ea84e1263c97626343cf0e883cd0f6c3a20f64a572e88a552bbcac62bb4ae72b18ae53a2cba63a243732ea83713a3cba63a34e872e98e85297cba22974a532e88a51296cba229643d70e883d50f2c3a20f24fd34008fd12dad0862da4b234218b21409d086409401b43280193d3d0ee3d3503742d90353e4d0b63e44f7742d8f7541cd0da4354f1f43e8f1d0a8d0fa0a8502f43e902d41bd11241b4fc74448fc53e5d1123e54f1b4208f193c9d0a23c94be343a8be13f9d0ea3f94f0f43a8f0d2f8d08a2f84b6b41f8b6941bd0762da4f1f41e8b692c8d072))) (q (q (ReplayFast.packedGroup 6 0x31184b2908c08e101640b126a409907c4be1b2641b23092f9905c072045a3fb8fe83d9904cc6e114443f13a843d8fae3ea565640f232969d902cc6e0318451593ccf6593640731d84493f8cf0a3f8640303484458ffc0c611355bb0318445554ccfa33d95b954fd53e55488ce575553f23688d254f5f277c9a3d955ac8b622a889e55a63fb3c181558fdc8d623095758fcc36e06d63ef02da3d58fac8be5b063e731d844d8f8c5c604784d98f7c21606363db02e85da8f5cc5e1084b1f5658392545478731d9f0d1e0c7862c787818f4d8766328d3663163cf03780d229e5213188850938fc90638f520f484920e0156343359871187ecc0e8d0a1fa347408b03080898f2cc4202489a5881ce1688163c70c488fe0e2616733d8f3e375a1658f0d9666cd856272e63bf141851204a85918eec0927c263b715d809a0665fc33719fc18ecc5f214263af3128e7d8eacc4e1d98db56c6ccb6887598b6629b72667854672d598b66299761509929662c55a1539b45650d98e6489901022c08a0415917645998a70b855a650598b14a852e66259176c69b5614d99158e2e3aa8e2994614c99198e2c53e8e263ab6689b7614b9c4d8e9e3a614d855a6ca63a7656852a64b45bb16e84d58e8c53e75c639f099828229e5c3f00780360b9594b70f994a718853666d594b14e85666525c3f7539c3e14f99918e6c03a00f9fb96cedb3a8e69b8a1549b658e6c5421529d4d6cedb3a733855e72a63978e587f21f99c498e5dd4a1fb9c5d8e4cab22ec638f31384018e2c5626c7638702683fd8e0c78e1f5637f52f87d57fadfea2cb9f698dec5f232d85058ddc1268c581898dcc0960bc636f2e681520d8636b2d48bb98d9ce8289a636335f93f1238c33a208881a23883857dfcdc67df41e707c81e6015635f0278122063635b04a818d8d5c0a22c2634f02880aa2bf63433008c0e34962c72fd802a30682e236b98715a1cc62321960f2fa8d25530d4c23358cd258054c35a18cda58354bf1f2878e2d48bba3b4a2c653387ca1e38b527daa2c6532878e7a887ca2d49f6a8b187c64e994c22ac8aba49894be3348b96382878e7a887ca2d49f6a8b187c64e994c22ac8a8a8d090d240b8f6e3958d7204389867b68a22050814e89794798d0cdd637f54c37a88a8a53061172e5a341530cdd637f90ce40f8faa530968e33d89ae845634b2d88a51530e14253062c71f287c68b193a58d1cdc68d162c78b1878e2d48bba3b489667a887ca1f1a34a0e4a26a4f0930a8aea33e35ca34e8ca8ce633d93b607e83868d4c38a2df8b462a1634f4f08a8a4e0866a234a0218d2c78e2d48bba3b487ca4f087ca48da2c61f2878e7a88dce2ae93b68d1df3e85062c71e38b527daa2c58d0ce0a3348b527a88a8a278a142445902e3db8a0e85c8e55876c9e233d8a1a8768e858cecb528cd8d66648a33988be22e208633f2d4a333043a33261c633b36b8c4a2bf633761c810e0aba33302982e18cbc4e6160632b3829fc337d9fc23a1632718984558c8c9f6015631f35586e58c6cbfa3216317025809e2bf609b8aea0998c4c43218d609b8268cb38ae838a0e1830e32c630f03d80f2015630b3848e5d8c1c1220815fc73ae9fc63af63032fb870d8bfe0a2273901a40b835279262fb2de8a358bdc33a0e162f326d81d229e62ef00987118bacc0a36d62e737387898aec3320c1838182fc33282f629f0cb884a3848fb989bc8f20e162670c19f35894cdf67aa8e65836c4e616260572788a597f7c2c66b35ea713988196c1ce2a208563735a871143ec30e8364f3f2a989e226b90f938fc1d60e14aeb2a98ae91e3c7c658d878e3cf8e3e3608b920b19ea67f7a23e1e396361f187ca3cf8e3e3608b920b19ea68999b057f7c2c62e48d828944e3f4f593ee38f8d728938ed68b8942e7a4e0563f291168164e3f0ca93d638f942a3b59f6a2ef8b2e2a2a24a50b8e1e7fa9e923ad890a4c88ce67f78aba37e4e3f211832a3848fba4c88e3e4458792816942d3eec6d222f8fba8b04f3f1e396363cfa26e4c89f362cc9f6a50a87927e0942d89bcf3e1e396361f18d822e482c67a9a26e7a4930e373a16189bc7c658d8d821e38b920b1a2517a9ced28944f3f1e396361f287c63cf89663b48ed689a8db28939ea62e482c689b5ea74f5942e50a88d621d9d553cfc78e58da2661f28f3e8aea2e67a9a29e8b4e2d26be62e736c942a21d9d998aec78e58d82c62e48f3e1f1a2ca894e26a858622b2ae8bbd6acc7226ac5fdf4f5941e4e6830226b88ce88a4f3f35c9ea68934dfb0e4924d1e3d6364bc8d821f192de1e382fa0c092ca7cd92e289292fa1e4ced27a4478f1f192de37396364bc8d8237e92fa37d90ce4348f3e7f28faa3dba2524b887924b29f3623c833a2cc83867da92f62e39fde2f28e0a85087263a18e8a4bb878e17581fa4b547931f192de2358f7a1e48e922d984123398cfa0dc92d6068869e23b864537ed2f23608ed27a492ca3738dfa4339fca8aea2ca) (ReplayFast.packedGroup 6 0x2618a1589fcb8a89fa0a27938b164348dfd986cb528c5a595985c4ba1f7617341c901e380a1722736613379892e3b14b0f2c38f1d983caba8bc660b2618d7291a451b1469b81981ceda8da660327891bd97fcd7a39765fb10c84c597dcd9a61c65f33668e7997bcaa63534f432a481b20dc8f428154d43380a03235065eb2c39e65979c9ae336a0dd978c09a94e61c32f9a1c17fcd10a7fc65df2fc8c1636b65db2fc8c0232151e7300897e303898247965d7048a5cd974cb622844a032ea832e3848a01973c0be07f65cb4d380ea493617f02aa17d971c98a4fb65c38eb8999817cdc638588ca81765bf1d8a5bb028840996dc12207f65b32fa8bee39065af0ab871596acdc681765a77b6a469968c44611280da189659f7c2a1c691a659b7639d121509bbd965cb5261ca593832a479963ccda19f814e65e658b2a488da92e658704f8511288ddb20db9a59285ca162d58a21960cece88f62cb3b4a2c995fc66a808647391c910195ec2ae208657730fa1c232265733939df995bcbea3028dad95ac1aa29565673588e422faa1b94aad2aa23288d64a9656302f80f9957c98a50b655b3b4a557240819d575cdce37195d5954cc4e15ea42d953cc9677e654b359a50d951e49e7fd61d32eaa1d1950c12a064653f13c882594ecc4e1026277371a27594ddc5a70a85426cc653326d8a8594bc29e1b9652b0778a7d18ec4e618e652707d8055948c8f678d651f89393bd946c3f216446432329f7d10fc64610f8641945c8f684d65130318101280cf6e7938b9635e8ae628091bd943cc4e36b650b206879a18e4a032808e558bacbea8ba65072429fe9940c4ce20064ff3138e7993ecd7239e64f721896a335fa49e9394ffb199889633f895e353904e3fe558335ea2c155ccd828b048a7229889a5a8556b55a957256064f32188d7e397605733fa05519dc68219d932d93be03637f61af1a0867a4cb4b5b42990aa3ea902e3a28b5a86b64eb37a89b279f64e735fa4e33348e597b4c92e7b45fa73b29fa5937cdf27aa8e55936c9e226ba4ad2a0cbb62ca8a81935db4a2b29c1d74dcdce37196a9718dc6235f8d7a59e5c6359f8d825b95a1368c99fa14a9a1170ddc367189d361fb9d4d70de4d671387e670d64d71fc87ea74a64d305b817a01564cf17f85f63b164cb7419df61499c7d660d9822b898f9785cbea78564c772b9b3e1579ce1930dcae7308ae26a65573226957126acc4226a64bf02f808604051bf2b18b8a3c751a346f91c2015519f468919e01550b337190b13d8cb962628d7a3d889cd92ecdc633d8e927eca0558b0cb8a2629fd77f58e01874c32e8745f533739f528b064b72ee8b2e92d62b38ac838992dce1e24d8eb93b7cdc622d8edd92ccd7a37188b682a64af3718e1633da15d0dacbaa27889ae273901640f906a0da8a5592ac83619e895d929ccd22a9a4a327889ae837649f43fa49b41c8e0185dc9ae2788ac62e2898a273901640f906e2948e0685d64970e2a4932cc8bb5923c89e22494e981ec31281e64872aea486922cb2a2ed64870778d1a2a064832ae8bb62ca8b3229e8b7e0df647f2e2a27d55cc89222795718cacdc68ca565f2e5965d3eec32e3ee641f0a1a41d8fdc8aa8fd511337591118aac3060df4acb146a2a90a8caca0a85f970e69f953e7ce0a3e763b332da3b18edc12a8ed616f0c4a16d880c91688043d30e883d1421c3ba421507f01d907d91ecb522bf62931dba29162bce16227a0711bec6fa62b647733da34a3a363232a08a7e26da32191cd04e3544a6f35ea1d504dcb8604d8a6d7fecdc67fe8bc9032c0ca26f50cb2788b96432646f0cea4518d1c33a0df61fb20f965d876ced68da51db3348cd647660432a4a1d9482d20a6c3521b4458f6e2f2520f25e8982810520b41e920e3b4921e485918a87e921a8d1920987eccd287e646b2d4810d87ecc023038d1e2fc8c86463917e33d9df1487c982303897e3008aba87e8a79485c97a2608abe28d520f25e8c163008bf28da966636a8c86483921e80f9215483c02e014804a00fa4664838d7a78164673349df9918ddde73a8d3677861fb0778d2229d51e73488a85456cb8239d507b3b59f6a2cb8bbe6c38aba456907a2fc8b5230587be36d8e7d456cc02387a1fa3ad507b3b59f6a3009b0e2ef8aba45f8b523038d1e41e878e456507b2fc8c02321802e00f845a041803e300845a114802e2fc907a1ac86a61019bfa33f8cf64795bfb6329bfa1189bad41ec03e300845a114918e33d90796c3d1520e4912d41ed8ca6fe84667404e67399907a6c3846a614645f0f0a38a157a3a5202c80a2e1645b3ce8361915c8fa25c645338a8b85399d8766d184626f54b67129a4311fec8ee25c470704a8705071c1c627d8a791fdc7fa2d987f5396ce5a2d68e65484c13232d9211913c9a628d644b00c81894aad2ba22f92a9911c27e06264430ee850e303805590fc02a066643b2fa840590dc12a1406433311a42f026840590acc6e1126427)) (q (ReplayFast.packedGroup 6 0x89fc6ee78ca6e53edce2a37186ea78c8d72875898628d8a462df89ee27a818289f8fb59b9e4e69a4940a81793e19a4cc6a9a486ed9b7e6a231a5123060a68931ae6d20c8a4e61bb93fa2a9a6de502a6e64ff8aba7a88bb65008b2a8b08d7231a9e324f84c6b2628baa2328e1681c9116446912246f901e31689de2738a7a2c68c699b9cdc62a989e226b8cf63cfa15e411a6e3381907293e8df19b7ce1e3b2a36a9b194019b6deda2c266bf195a6bd9b5cfca20066d393992e59b3c06630b83d59b2c0a20bc64e70e5a4e50f3cc2e0f34e6f31f9e2639b4ffb2a68ff9939c6ee9398e1e3b2a36a59992f24baa6c78b0a6c335c8e6d9a5e07e37f4c9f0298c9d10dc43603866933b296659a3cb2a29e436b2628369998c89a22d950198fc0a20ff65c726b8a9a99864e74be8dc622d8dfe4338faa3a48ce633e8cf64b592ee2ae81de2a0648797193e5884c3be0ed87b9874c69a0a25f533609f51229c8b622960df1baa6917f9df4a2cb9fa5438c4668fb503b0ef83ba2064d433688e791bbe212501a0de35e8ade88492e635093ca1bb8db24eb82ea4384d43884903a2af92e68378d7a2e38dce37ca1d643489867938f6e9a39fe60d58e591bbe21240e96663b69ef62cb8abe8378d7a2e383661bb93fe2a69eba261a68e8748d424f846ef7bd8b2a599a67279d86ee9218eae343a695837d03a884a6a2500503b88493fa40ea212560940140ee2124fea21240ea605350c91a86c8ce6350503b7a88a8a2aea6c22e592e64ffa63e33489e226b903a261a0de9399efa396a46a91e8cfe4f8887a1d7938e9a693699b0cd7291a898698fcb964ff8cd2278a63d804c302233a011939d3fa4eb887693966bf26b81b29adccfe99866b302582e59a3ccd629181824da61d335e8b8e2b19fd63808986433a1d22778a35937ce0a371a4dd9a2c3de1ab859192cc3de8cb5db33359db136ec9ae36e64a321ca68d7e6c8523984d970359f991bccd961bc627f20a891214262130e589c24bd61532a9a27d270c9c23a08396252a60692c92f180ccd5260ee0323804ff32e5a151294cb8e35ea0867aa9839270cff20e5839a2948baa4be92de4888dce0c0a2122af9ea237f92f243390de2b1906a41389c226b92ee921a6724b58ce61998d4d884c3964ba8cd2884a6c27a88b522a2a6be85c90ad884c3960e692224ba914e454864e884867a1a086664b4a68a4b392d6248a69a139857e1bda4d2073a311884cb9637392e287ea0e643f4ff39ac83960e68a524be92223798ff22af9ef67a88b324bc8b8e35ea2121ba891a86c87c21ee8ce64b384123809fd64378f7641384722728d4d884cabe7a892f22e383664b886ee884983a4bb81824408a9a4b4904e9ad4ff337992ea3fc891a86c8ce6334a4a27a8a6c356092f1928ca8a2aea4a24bb4ff34ba8b964b8889a20f8ff287e66bf2a28d519aecce699c66b73358d519ace6b21f08a519acc3961a092cd9abc3024f666ab26d9e759a9d52e262951d9a8cabe7a8643b026812a15da43a142669f35e98399a6c9227a9668b4b483de4b3660f30e83d91bbdef62cc8b2e2ca8b265998abe279a672343a48698381c63ab8e9e2e183461bba6899a5cb322cb86ea1ee87c27c366932449ea59a3ccd6396668b1ee87c211366878c5818d9a0ca0e9828e55863ca8e863667f617a611994c68a1999231903df2a0eb4edf2e39fe5294e652903894a294a60635f88620e592f24be8b8e3b74a53294a651884cb8e2b1983a43c9106874a02a277a211294ca52903667b2a68d4d93dc1822915db37aa8e59294ca527d049c32ea92f24b78b8e373830229b89c22c85da736c9d99294c86235f9db22945cd72e39839294ca5299e8db293d886235f839a25287de769892e735924e73d923d769cd7e4e6938a73dcb8e9515cd72afa4861a89d5622689564fa8a9a73d4a5399ea4f635f891a36c894a29488ae7354a530e5839a4888db20e58de62468e363b18ce62af92d69218e024bb8a9a26b8a52769667b93d83960e69ea22af9221926cc967525db399ea49a3fd5cd71f7866673584ba76c64f70e5a4f64ba667b22ba677199895d99ccab2922a0c599bcab22ed666b264a469294d0ce43490de40f8f6e4138a523538b622d5894e397666721794fd998cd4e3bd8a5d997c4ba325665b2ab8a9a4926657346a6117eacafe7ea987193de4f6994c3964b665d32e58e622d88a0d93de4f6903c3964bd617341ca1722c58dfd688c8d6903505f26290372e28ae53a2d0524178faa40da5d23a2588366198820869a21993cde6246a1b1992e07e8144ff33fc895d894cdce89466473678d92307602f2a9a02d7aecae64179e4e40890d27ae5e4b32f89f92a5ca96792664340789cd98fc9ae3d4663b19a938d98dd0aa35466337a8940140ec9ae2788aa643c9106440903e40e90264138a56286a03a35481a205080e619382891e7c79e2d3662f2d4987198ac4b61f766270f787d9988c3f6160615740b8f6e855661f) (ReplayFast.packedGroup 6 0xa08c28228c8195a07c5fe8f967930a086c90b3cae230a829e0b38cde9e447cf04887cd431e81e05181524914d5b2b8807e0a78d5a1cd90c5a07d22205392e9a04e49e7be667782190e63ffa67591fe81291f635702aa355852e16e2e0a149a06c1d681e681743e8b4d2a7c9ae2a78a5d82acd7a371a0a95f3cd365f36813414903e863680f075a09a8c590ea0a267ab7d6892638d8b4a9ea8385205c33a2e148132048815a02c08603f803206368073b58bbd2a5cb9a0528a953cdcf360d8680320688260cfa341940c8c64458fca9404b6b3848ac635e8b6a4419cd59ffcd1a3af635f28ca35d9feca6a34a67f7313881a1d690bd96ecc4e96e543751a947651888da23494363cb94657a7c33a38d892620940133178caa17080112f4df067b59e9e2f490819fccdc63a457ef01a97ed6f8dd9671685c26f867ef24d81fa3b18b7a2e08a862d1838d9face4627067e7368a7e33b58e7d9adcaa242c4167329811a0599ede136656b0ef83ba20b60172b587157a0c8be7fc506b7a0a015406c1ae9ad4b5f2e88dce0c0a086433903e41a8b5e95a501734d8e592d5d016406903e3db8a562d59ff59f7e1ae4da867219f928d9f6d97e08f987d9f5c22a08797e19f4d9768fec23e61d58e3045821e1588c2e8fe52a34a8924d601c3b60ee863d298d80608f98e127eccae29889f94a8cd7a4a867cf2ab9ce99f2dd7e9f1de1a75b4acb9f1a2ae2b29c0d9f1db366dd85266c763c7076a3c5829cd7a7bea0a63b765730cd837d94fe5727815dc30159f5e94f5b937709ba230a9b91770cc3a30b9dc19f0d03e3ea9e662c58e8593ecb9e21ea4f99efc78e32567bb0429825940c32a213a5019edce12214a50184bce0a84b67af0cea7ad9ece04e2e0a16d83ae0ea30767af2479e3d9eac1363b167a7199a021844c7c284467a3037844d9e7c4ca161510b384910a3975ff338486d22129ff18f8dd926e085327164eeb3ba8f898e9c17606180558e2c8c689f61138448de61e187b97f6c50a23b850d7d3c83a7f65f277d3908118cceae18c8d297c3c61231b9f0d6d8cc422695ae7329a3e16aecb321eb9a79400c55e4005aaf04684df32984dd69ec12e11480da2d35a6723b9ea5698df260f5436b2b18369643da626439aae1cf87226ae5a636989a666df87366d55a671c987426d85a636989a661ca9a796abd90e6ab87326b3590f1d1873a1cb9d31403e38a8e9856614e990d01ec08201e9ae50b4d00e0b4679b30d874601e83d5108c11e7e881ba3c68f89004c42200484d98b3c9068b36797234a1653cfc90e7fa4a5b3ea903e33d8a5a0dba4753bbd1163db965d2c4c0be8c14a1b07ea0790d3ccd22788b9e33d8e0a2e989ae3cfa15e4108b1240b8f6e3c78a1a0d38e61362c53232642cf0a78ae235682ce3bb8d899e4c2ce403d00e263678f1e587099e2c29e0b26787012802e064475f1d799219e0c036010820592eca9292e677f0aa83457f7cd867f7677b04c85899ddc58239e9e3238985116faccfa6fa677304c8511115c0c6115676f16283fd9dac4166fb67677bea76343f9072890675f31184099d6c13214067572b68ace0bc6753359870d96ec76e96e600f803a62d644c0be03f802208145471519911882c136882674f230a5a99d2ccba1434a5b40f8faa29663c33b4a36964bc76694e415f045815d646c0ba16a8421151d91a64b854215199a164bd91a65e855a8f0591b15785621529965644d92e6469912159a3c1646c552646592f6d2992e1539b759d1c626879674323b89121f44e733878eca39c673f32e8505957e55e506673b0aa82e19cdc8b288d6733373a0118dfe37e1f461133798ec5296ca5e2968b168446483076a4816fac8d21059be99cbce363ad45cb32a85ca135672b009801e1c48bfe114672714e90759c8ccbe142671f33d96c192dc03214463838e087d1815ceca92d556b2a4a055229c8a655a4d6f3778d6d92fc26292f62ab0cca2a9961ccbe96161832a8a1818ddcace8dd62c7013a2c5828ca9a82849d32a389d13dfd03a3df61fb2e5a1f9330c9ea330448f12386c59c6cd162a16717248a1b1646c556646671303a98d12bdcaf6290670f139869a162670b3828e619c1cada2b5871191dce922c5a47593eccd6398503793e90359c0cb321ee62172b4a2159bfc53670a66fb7639c561499cc19bdc9e629f66f32918a3e2bda169403cf264035f9b3848cd67e649972658afd949c10a2d0cc9639941eb07aa525038cb4203866ef19f8d519bac68603a98757f1c9227f1490337989023b066e762c9b9e1189bf19afca9a9af66d79b591159b7ce1e98466d3197a0218cbc69a8cb636f21ba36d9a4d67621196b958fc84658f627f385a5a9843df5e84380557f6c84e4da4df333d950931ae4e61bba6d231a8df24eb96669a88eca500940a3ede01a3608dc67f64df31bb8c6a9b4a4e62eaa6de5008ac62e4a6925028dc62afa6e63ed93ca0c0a27e35c8df287590ce261906a28d89ae27993fd)))) (q (q (q (ReplayFast.packedGroup 6 0x92cc91294264972a4a4d9688c8b6688498f020898d7ecce867ec8a9d914c08686d4d6f38e8d6d911c08604aa445251c0a21d883fd1e1c93a243894518bc62e1e1626f30b9835885dbf26e7845e73a612f075a75979ecb862cf8381784c3ba008804a04c8cb1482e75a14083360e151af3b5a8292f1c45e08d868e3e89ebe3b998362f19919463c21e04580ba0558eff06d8f0e3bf51379a8a44d41ec8b284b4ad31a4a4b1270cd1a9fb46ef2afa4950d1c34641e89c22b483960e486ee45149c32b491ae41e834627091c941ec34644d918e41e91ad463c34641e839231a914544dc3460e5894a31a9135460cb2e79e517f7839dd62b89afd2b4d20a0d1cad20d191692b4d1563cb917e455833a2b491821e4a26e068918a4638cf69d85ddb35ea329460d172455833a2b4a216252917e25e802e3038c160148c022fc87d29fc8daa3478eda0b9918e4608cf6784a4527766217455833a885676326ba102447904a297ca9a29765df411911a8d2476f043876e2bf647f151932d2c1c97a00b80520b8a5de2c164532b89b0146fd8863e9cb4a7d64a1335e8dc69d88fa50d2e18e410902e2e689e22e8898a91f91be0d28a11799ccf67998b1684a4ad32608ad2914621738da215a20c86a9c2687b2b89ac9976c33a89b512f385a1253d8c97a00b805244b434745f8f620d1897a460915291aa88235c918a7be8e1243c8faa849a3c246343473d8917e00b8c160148bf22b782e60d18e463848d7a36a91527be90f23eaa1264638ed2976a8890d1d18a3d887e245f8c0e3008ed60d18d1e976a87a46343473cf8345a1dc4ae96f51c335e90f545ec39e4934f6345c917e25e802e014a8763d8912f91ea46a1da82e13d8e8869768c162fc8daa470918246289ae2a68f6235e917a7798abe44b51c347291c235e9cd79279cd5a21e5da4548ecaa21688b25e91827819afa2b89dcda21c83a761688325e802e014a47a91aa87f36882e18adce122e889e28ad6877a1d9171a1eccf67806877818918da1cdc5a7318526764676735ea765a1bcd7a47f43473878345a1ae47a8a4a469a19ccf6385a0fe446901e447904a835d04e2a889ae8355ca772f87ee729500f917900d44dc39a44d512f0e7912d3a3ce1633d8e8da18e24235e90d23db9cd5a17c33a88567f391e876a91a679724182058c0d6e233f96498b6e31686d50cb26b898a432618312a992d841ca3206360679d88e55243c90624393a223f89064e19f7281960d7860a039819c8f224193897d3d86a76ec236602569303a9331588e0d635ea105424c3a63179091587e302102561b60c84666c25617433a0514ddd6924464afb0d68356640436b4de836a4dd9dba2be961a92096165998ed64da94865238cf622aa7f1585cafa5868dce92096163b5936a37f90ce3ea961e4d6a85e9cd8a9a588561f82c94862a6961d585cafa586a4822ee8bbe2cc8a8a585935a82c961f521947e523a4da52056172a2a85e4da9f36585a38a523561b920a0563b287924d696664da94823bd94852becafa340ceca88f4afb920a0662be8b32340936a3b5a2da599935a585a38a4df5617586961e9e59615340cdce340a8625874d0337388927d3937d2becbb62a29f6a340936a7d28dce7bd8afaa18c8aa7d3cdfe433a5aa40f8faa385a34a5864afb4da961e588941a2249f4e37f89ae2e68ef627890ce43490de439935a40f902e4088ffe1a8a18e80e895e34d80e62be6067920a0b27f9935a962936a8198bb67bd8a8aa17e7a65888ef65066067962936a82c935a7f9a4820d98b328d181a2a18a85d76ed3760da937a4b49dba819a58b7da8b327cd5fe72499fe576ee0661e493667dc937d4ddddba4d8436b76e93624dea58a4c08c6a3b5a22a8da8bbe5998a8a37393724dd836a4db658b4c0922e939c3924b45dbb4de9dba962937e7fb8eca387a04e4c0936a4d6866639b9d0a93986c139bce1e39b685f588a8471998cfe971658b7b4937d76ed37a9629db98d2c9ae2a68cf68d2a0fd962d2d2962936aa11922ea0683964c068474b4a58aa11684b85c9045962d2d23b587be8da935e3ed937576eddba4de6067819936976ee84a4d692d276e936a0e5a86176ee84a4d68ed688a9dba59993724c0936e06ca589a12d2d248ba84a4da9dba0e4930176eced64d68cfa3a088fe3cba85e2ef93669fe88c676e68634c0a7a69208a9a4dc685f3b588fe8ac67f33719f3e9fc67a722ca7a5a16cb7e28d65ef7cfa0fd3bdc9ae2a3866633fa5ee3bd9e6591dcfaa40f8cf62a8a475a15c60a1b068533828dc62a489e28508cf62c3a15d8ade2b65974b0f2c39115a13c1fa82b625335ea251a12e0664b458b702598b60b967478d3a28d886cc4a8865f177c5a745a11c39e4da684317ba759207c81e20b475f359875d8b8cda28b8683f6f39a1616f9c0d274c98a274683b112a4063789e79a0dc44a9008446300801e32c434701280520d1a215a0cc39248b682f8f0878da0ae36a1e3682728c9f09) (ReplayFast.packedGroup 6 0x2aea5290d2caea5da834a5dc969d38bc78e4d34aeb5de97d638b976a0d28ed2381a36a59993ba2ba93b15f5d76a3a693093acc1429e74ea3007a1393a6c39248d4e330608a3d38bceb24eb8e1e5da834a5a788563ac8e2e2e08ea274c8e327d08d7271897d691aa36a7a88b529a880a62688e9a2ae9a253a8d76a0d2969e2158eb238b8e1e38da5ae5f54e33387976a0d2969e2158eb238b9d3238c97d63a8a36a0ba5d331dd87d138cd76a0d2969e2158eb238b8e1e2e09f4238c97d75df97d6645c2c65004e3380582ea0af8e1e38d976a0d2969e2158eb238b8e323cd81426458b527bd9f3274c85129d2869a1646017008a0f57d0dd5685b93c9755d2420e4931574cdd326c7591713299161fc9d569439b6674cc58e9179369645dd32943991616393697cce50e9695d2f7c587b94a7c39231a929d73dc6261ee569f0d2976a2e78eb238d8e0673d966235f887639790fe41c9d2e55d8e362e0a16e821969d74bc39231a92ad73ddcf638d93a973dc34a5da88762e78e0635f8e5e441a02a8068e368f093ed5f0c7c64b3576b5da92da0d28e364b88d7e8f09cf64bc576b3ac92e54b0cce6929434b0d297693eecc6a0e492c1240cc4230f810d0d2c34a5f08eb2387940624087924c949033878e364fc88463818ed22408fba4f6434b3ac8e1e5018e063878ce63a787924c983922efa36a4948a8a2af8aba50a94160d29421689cbe62dca33200d82a687957d736c9c626b357c338793bd559c0260404eb33ac95665decb8285ba37d559ceb25de8e1e5328396559577b7d08b8285b8eb29fa93093acceb22e0a16e7d04eb33ac8e065f08b9e35f97795f0ceb29fa92c95dfcb527ea577b927a4f15dde3967494f372e7832a3cd9ef95dccd7e2e7a5455dbc3964c94eb35da83963ac8e1e4c94eb338d8e1e4fc976a38d8e2e2e0a16e1c38e1e5d98eb21b493d93accb8285b8e1e4f68e323878e36381889278b9d1e3f38eb224d9eb274b87824e785da1709a269dc9c2d5dace1e4bd576720ca6655d8c86a20f94b55d7cada805575b2ac89e6848a0b55d5ccd291ca1f95ceccd252055bf0baa1e1463c4be325406f01b836e0d4918d54ed5be23595395c9c7c224e441f16b841d5c2cc4226656fb15597b5582d7325f58ae25f0547b1168c95404ceae34a4bd711fa3fd107cc5e10742ef2f5973a51e876251e97622f5973a0bb87665de8e4e5dc42ef2f5973a51ea88a5d697625dc85522dc876639e937a0f7977a1d2975e5c98356a22975a5d882ee2f5973a5dc8552393937a2b38c325daa17e06092761a194710bbd47a5d88bd65ce8b762dc8ace5c2960a5be82ee1d287665c9975e20a977a0d790122b38ae253e87e65df89665d956fb5828ace1e396fa51ea88a5d697625c2854e582858a5d54f9b43885ae1198f995d5e88a5d68bd65ce932e119976e5d58c4631b87be87c8405582e88a5d697625c2854e51e8bd65ce960a00783f202383ea4cb936a5be8466253976e5d597661e9a411582cace2b682e65d8970a5c9835e2dd947a2f5973a2dc8ace1d287665d7882a5de90122b88c3253e883e543547b2dd8b722b58ada51e882620a87961c4547b51e970a2f5973a026976e571c4ae9d7547ba228bd65ce814251e96fa02384aa9db547b0508ad62b687165d79762a228bd65ce95c65d5960a11e947a162894551ee88a5d6976215381425c9835e1629479582cbd65ce847a7cc55c75d88ad62b687165d78bd65ce8ace571872a8ea9779571e88a5d684665db8bd65ce8ace311a89212b977696f976a571960a5de68932f5973a2b38f29a23c7962095f332f5973a1c9872a5c9a5ba5de50133ca97690bbc08e2b38ada1d882ed3d6cf5a4049f312f5e88a2f583c216050e316b90e12f5cbd6a22e65e5db672325b8bb960dcad62b38db55ddcad62b3a7212f5cbd65d6560b2b8972557fcd7a5824bd75db9762150977e2b58ace57f9756117932e130878e5be936a019894e5d9a88a5dd85ae4388f663d383ca60d8bd61c78c2236d9779a22ceae3b6a40b391836957fd7621508b762dc84964cb846a5bea40a1e9879a5d988265d7894e1c887e64da87be57f4bc716a8bc5a21e8865d4853a5ce6887157852a5dc68832c98b859fbe3da3dc8f1a06e5c1f14799a164fdc1e9fb993e14e99659fbc56614f9c0d707d97a707853672e677b7b6a5ba04367632f98bea348675b26296e59c8cc3e36d61f73bc8ce1135ccaa17084d57bbc41a7bb9075203ccaa170a3ee7bb84d9202c80e2025983660996d478c33a87d514735e905d44ed13a478866a451513b199868a44e5abb2d29ab97f1ce367f144231738421638c07263865d7048a77929bcb8e29b60a326ba0a1356cb9ea204c3330c8d59362cc2e362498f30e898d942c966a0a57ef03997ed8d7c26a8d764db098a5d5400c73a40051e74798345487d21e0d16183023a1812d9c57a2d95e4b04f9e4985dc13e9c8520f4838345194c6621949369601ca8e85d443f601843d)) (q (ReplayFast.packedGroup 6 0x1e0c6d278b9e1e1fd87822d88e1a2c69f26295564f2418971584c7be4ee5607215883a5b94fd37e68fd29ed4dbb06c8db9580c18694655fb2a1834557de62230755f31ba8e3684455df13b8589574c172812554b2d1a005523ca3216450eb1399e9d3dee0e63fd4e5b38293763de4a170ce892684f9d3278d408b2d4a6a2584808a581a601022e36a25b80890c6c31a2859b721599929285c55e158999d0c6d9ca6ea855a75e408b5848c963969ea22ae8a8a8f0a6a28768b522b3808a285801e00990ea8c5828a574954a1648546580948e1ef862696881d60c655d32d48a1643aa3165848c96399954b164a47d3d4de4a2024a179a8a5960229ea22aea1da2b38a163d4a56e5934f539a8a5961da8089285e6a2965808a5848da6285a13a0414a177a88aba8f08be60228da65848c963968b522b3948e4cd408b57787be2d4808a8f0a6a26038be62fb810e26196123258ace37b9a7a39996127a88aba2a2a3c29a8a1da28595f651d95fa57c954a26b89e22e78f51285d6127a88aba2a2a6a287693524d196565748a1651b55df0228b529a8980e2fb8bea2f9810e98b80a65848c963969ea22ae8a8a8f0a1da2b382e2577803639096ce8cb844e39993355b3d8ba580408b7a88aba8f0a6a26038be62d48bee043a62e029961202281060329e7e00d8dee1efa331584ce5a52f56077b6876d580d602584937a5959605593e1ba577548f3999aba7c587b293e4e5b5b38e5a5938d7e382a6a27a88aba2a28b525238b9687c8e555b3e6a27a88aba396964e334948f35f8e0a38090ce3eaa1267e09519396d64e9a8a3c25238e5a1f18b528da9ea29a8a3c21c7896e98096ce09f8592151937d5b3cb529a8871e980a36a8f0a1da5b3896e5b49355396ce5a1c787d55b4dcfe631846a6ea4e5b593a3c29a88e5a523ccd25064e5b8f093de5938d7e1c7a3c282190d23db8e5a928884a21d95028c9948d5b3cb528718902603565733d8e0a2e58cd2278a7c240a90f29a04e8f2328e8d593cb52876a6a28f09ea22a28aba5b496ce1c78ace7cca59e1aca32e160859213d817a98695de381964e50ca0fe85c9119593d64e5bd8cfe595564f33e964d967c36a876a6a21c79f328da896e96798bb62e8545967e61a15163271ada1da9a89f327a88b522b3a25e8cb817a986827e96782e213180360a987c68c95f337a88aba2d48ace7b6a34e7cca47a91a8c0a35895dd980e34e9dea53a9b656d31f88b527a8a1da8f0a6a22a28aba5b39432505a4965084b0f44b89e22c3a4ad5b3d6d25b3a1729774a3b5558b7e23f831292083467bd96662af8b2e884a09a05f8a3a024896e0a565a70ee83be23b8819951e47a28ca10994dd66a94d48171c4870a9c18d6a2055767026a75d57fcd7e57f5763218976559ad762532883a59a591764592e594dd66259f885652e64f366b9d9214f9c598bce2f2279a4f194acace8c59f7993ecd5e37b64f3007803206664d72ca8b2e32062af71485b66825f4738a88296cadb2a716854e6585b2b148851e66b451b94d9b2a1469cc56cadf461479b516c5c97e2608a760d14acb2b2a2ae6c5851e1549b296c5db4a14e9b158abcaca8ab855e935647312ba43190fc6f67c4641304aa4118a5c12a1435c1f04a9fd9657c04690f595b2e8a601651e29665199aa1489c55651c54e147995d64fd93e651995a1489c1d656d946713854e656594715485561499945917c0420098199904c0860665bcb16a9bc98eacace2e1636f11a9d093ccc2c68068f328db63970b193ed8afc1e232c44cf0ca8e1613388c69b5a2258a2ced6599565b7b9a7460435627596962a2309625596c8c62349659882c0420098189833cc4e87f5e6702383fd58dcbe683355df805a73a8af532f4bf932d344cd12378a715460d1822ee55d7852862e0e24f430c08f41554e36a0bc554f2069636209554b57c8cd257e5547028a5ae2fb8409442c32a44252ff25ba36a55195521a586aa8e095b24bf93324d588c6236954e575954a3cb95dd575cd7a575554f5538f2e57855d733ea3294bfd2fe25b8e754bfc96e55486aa1a595468daa38256c8b8255593324d588da4bf55b30d2a559551c6aa1ac869625b896254f87928ac8bbe9fe93328a2935554fd2fe551922954ed53e54e95b1554d5521aa86961ef95d64cc933a4d595db7cf9111554c6aa1ac922a1e492fe551c3924b3534f4d1898a4d350431c794be0424d5b3b68bbd285ce0a3759ea22ae8a8a3bb8a1641091167999fce3a195da551a0b25544a173348e0a2e69ea22ae8a8a2d49ef640b8f6e356a4fa395932e35ca46a2619eda2858a0e05089e216486b257a4eef81688563bb61f385c90fd2adc9e62ad61e77939035878cdc6839a5dd848ce3620b60f72e39f433828dc647045072ab8d4d0d0c50a85d85060d08b8574ccb3a882580f91a980e98b51e324991e1689c62202f8a6a09c97795f5c75a94e577b04c82051b7c0ee1b7a3ed5dad2d633f92ed5a7c2668c14aeb) (ReplayFast.packedGroup 6 0x80180d679fa39a369cda699a46f7247833a38da85e95a891e0ce8b522b38e367cc8b8657e89ee43ea18a0b686f57e3c33a9ea46f71bda0bd7cce33a38d89222085ec32408c8557ec2de2654a7324c83128528a720e24eb33b2a2e1161e3168d38585260ceb2200497f25f898257e5e57334902e3db8a0e982a4e178ec9361a8a80d442cb9e442481f795881e3075e374139e2907dc1f67d7a00178bdf5e01584f28485e2b33fa679787c6fa558a71575ae78278a554b24781fa5528a7974cde5683a5c0f508941622aa1656aec3b60ee863569ecb320df58bf970898a75a58bb2e8a1a1629c4e60fc8581617cab283141f707da6a9189cb4e189a7a1603c39e49557670ce891e78e56f70b193c15bccabe93d508f24a908d41ecbce41e50cb4ca941a920a0b250993a233f90c95bae27a2bb4a8f26b8a8e40fa0c1595cdb27f74d2f24c8de60c4a2121ba96569a68d2d36eca9a36e55a384f95a23789e695accab282d56570c495f28025653142802210156130b19381581c936270a2ba0d1a2bd270c93627081fa2d28389576cb2e2cc98bd56adb2a73155a768598a670355a32499e3555fca2a2e1557b1609766162556b160a5e216252172ff9215558cd1a0d1985d50bc83a21a957d50adec2362541f0a18a454f5d3260e492514e6c39e4e653bb0e792514adc83a21a92b54e6c39648945e322885e14b0d3f24fa90ca4f952173028d2545ec83a21a93f1351ccd23514f1f346a7152e9c9e22a48b9a33e8ba60caa2063858f1d2a7ccfe06b8a9d447ca9242c510f3988bb543bcdc69cd4b3f249a2f52cecb3e40690ee37383964c88b3a4e688a244395da50b510f4e6866628593ee20ea6952cec3964c8a05650ba0624fba0b245e4a170ce8e2a3b289267e98a1678d8b2e2ce8de28e49f8d43bd01a2cf93d60e59322416942e0e7924e920a81a507939a2a6a7a5412ceca2ef4b0f3858ba62c34d4b7d68b327bd4b3f4068d4a190942a4f5886a37383964c88b3e4fb839e493a0b24e68666228a6952cfd42a0e59322373886a224839e4938f7a25786664e68b3e3b6942e5998eee5044b3f920941e24d81d61bb838a0e194122d28b824b08ec504dc9260ce8e368bd9f5a46f8b322cf9ef604d4d4b50a864235294023a08eda41283963cb9321412d3ee62b91163dba1fa0e796f65044d4b4068d4a50a8f2e38fe7ea4c84d4b4fb8642500917a1908d4a500942e19096064128e3e190904a24c8312581965ea06a48243c838a40f81a24e6956a507504b0e593213fec6669714e3fa06a4825948ffa5bc4d4b504864235296ea3b6839e5bd4d4b3528e3e493839e406c6425004f4326b9019398c9320c48de685ba14a0e28b762e08a728138bae2d34e3f50492162af8de67bd8b324c8893285ba2128268b7e38bc17e28f4d4b0e4924e1908c692eae35a1604b5b242a7fd28ecb7a2dfa261190d2f228e941238b924e05286422ea8f2e962833a1e48b9a2aa942a50b93d63348e0a375a042507a2ce4e6866a33e88d22d68d4938bc6422eaa5da0688f2e0ce879228e94129208e3e50b93d6507910e4e64bab2ea864237eced68b54bab1908a3a4c88dfa4c88baa4e6941250a8cd22e68f4250b8e0a43b91164468f6e7ac8e6221d93ba1ef93d69cc8e2d3d0d41250a8cd23b48a561ada54d2ead42a1a98a5650b8e0a4c89f8296a93ba23587be4f54a573b48a550d3ca920d34a5723d8971190c6422ea93eea018a8a3b5879228e941250ba496507a4824938e8e29593993a3c90607ea2b12eac64255893ee3b58a3a5048b9a4c88baa507a22a5954bab2ea89e22a48f4250b8e1633d8e8e3c7d1164478f1e412a5e93d0dfee7faa5064f5888e3d09399190c6421e48a3a5048b9a4fb942a50b832a2158eee2e9965e4f590f20c488fe3ea838a881939a07ea852507464350a93ee2158a3a504965e43f9072190a0524f546434c893ee50a885628e941259790f23ea864256c942d558c3220ca9579531c87a668510f234a4b9396cb7a2df8821386c34a9554a3b3968a3a386a58a4c84e1b3968a3a8b28e1a4439f369768b320689ef62ed924e2ac942a50b96b2382980d443d6b256a95a637f90ce41c8faa977a1029ae95a1386ce5a28ea2ca3cb8e19396ce5a8a29655396ca3a8b28e5a54b9532371910e840911a41c9f8681494c61ef94e1443cce633da6725494e5b28ea2ca443942a4f58e5a50b510f28ea2ca50a942e3828dc6443961128eca3a4fb46ef07586ed386ce1a1ef9561603d6d250756f7599924d595d65649356d333d9fb15b3e502881501b19a901928eca3a5b38ed21e3a3823259666410a5ca63456cf28e95b31ef95b128ed42e28e8e169d393d528ec7be28e4b1b2aba57d28ee3822c696663b58b1a4ee8a3a386a05e50b4e1b82794552c6c2ea4ee8b1a3b58e7e39d878e388810a9728db660998a2313873a6114b1b2c68e19595c3924bc4e1b1e38c96042a5ca6264b1b211884a54b4a57231a57d1fde2ba0788389))) (q (q (ReplayFast.packedGroup 6 0x4c989de2978a1282ca4821618b3a1bb8e8225294224fc832a38598ae445995a5058abe3564a6f35e96e9297c9de284939e1bb8e822528eda29793269208f2e50896664fc8ba65054a5f1bb8e822528eda4c993da92096667034a134ee89df1bb85862848b3921ac892217e0527a2a0751bbc39621a932629b8a5e277886a217a48224d81d61bb83860e2831e2d294225058ba260149df29b8a5e21a89de4c9939e920831224ca14a508838a3398a730688ff9277c9de21a93f245e939e4f6889237386669a54a6f21a93b9297c86a50c4a530d5a151277c39621a839e50c92524c9a0b29208d4a4e794223bd941521ac39629489de21a885e35e839e3ac85862978a6ea06930a29ca0de4c09db23804a6f432a81248f4a5f2978ae64c38dce38e8a6e2618cd2335931a5bc93012b9cd7a24da0b21bb8ae68b093cd297d22648e95f243a8e3a335922d294c9de217839e495932a82ca81a6c549df217839e3f1906e2778d7a3ac8a522978a737359311297cde60c48932920a2120d1a16e9eca14a0e2a09a2dd8b7e3398a720688b4e2eb8e2e4b0950e43c910643f903e80a9072451a2425038b162974a53379886a35e9236489923248f831224c889644286ce1ee87c257549df57c89de7f78a524c349df2da86662774b6b73d93852b9cdce29ba86292149df920886a35e8b922b198ba4f193864f4832a54388963f48ba244193622daa02a8ad89de2b99e564f358bb35e8dce75aa862228938957cd23a294923d41bcfc6217839e3ac906e35e90ca3cb930a57ca2c24c655f33cb9306199891a7bd8b2a2cc95f279d8e024c79e3643750cb48d8d2e489506f21a8d7a41b81364c1930e228a67541bd23a48c88a29949d693f1d0ca2178d7a0e78b922b192564ca93a24fda4820ca8e12543889650990f24418ba23f198ba41ba02a9ed941a2778ae64df9e572af818288350cb2528eda217839e49596664325d6b81fa08574bc9ee28f4f432a88f4173dca524e25b1789aa8624fd4eb31618cef7db8b39217c5862ce478340f8faa8d2458716187823688cee3ac83960e79ea22a28ff6217939a4c4931a2ae832a2e68b0e4c7485f33b839e3ac885e5dbe06248f4ff77a88a8a2d4810e2619ef699b924a26b8fcf990a5dd3acc7821618da278c4cef16187823f38eb233b4fcf2d485861e08da20438986838839e7a892562a28aba9a8941a50989ae3bd93a2273a81a408a26a4378dfd1e0c7824e68fce2d483967a88a8a2aea172977931d3f3c5862d49f4a1e08cef0e593291e0d76e1618b521e093b22a99b1692093b67d289ae2788ef64f0a4ae4e0a0b24ea47835db9b161e0885f7a88a8a9208b5285ca7a6446a5de62b93ea82c93951e0c5862d49ea22a29f4a920885e506942685c9f9a3bd8ff63f3904633b93a282ca81a4fda26a4f78dfe22490ce81da4aa7f287816c5c5862d49f4a5db8b52603839e7a88a8a2b0a1729e9911a48c98ae07ea0ae48f576f5db8b527bd93995dbc5860e7a6a2252954a495905a1f4554b3718dfe43390723eaa5de62ba736492923e48c8ab22799549200cb528c5818e805a6191bdc0ea4cf45871bda36a161894a3b69b1631a93263798b522b3831229c8b4d1bde7ea21a9ea22a28b525db9b167bd88025dba7ea1bd93116c5d39a5dbc5868da9ea22528e623b65763027a10527ecb6e27e566b6c5a321597cbe68a655475d89669543cb8e9a751833b291811d5c756551542f098a4514adc75a9525187190950d45dc09ea09513740ea10d449cabe44d4e3b2e3a251377c3b6a0d458716186f62528dde31a942e7a8a6a22a293262d49fde200c8024c64ddf161839e377458738e9ea21618aba0d1894a8da8eda9a886f62a28b524f6917a46193f2505a17250888923fd8ef681d939e78e935138ec94a8da9ea21618eda9a886f62a28b5221a912621a8b9e7a88aba0d1a6a22a28b523738e3a85c88923fd90fe257a07687e866645d939278e934538ed3ea38e93e5449d3c64f3880387c965d161c39e49486f60e792b68da9ea22a28b522528eda48f923a0ca889285c8e124498ff63f3a4aa257880248b864e99484ca1619605377cdde49446f78da86f63cb976e9a89ea22ae894a31a8eda9938ce64c69f9a4c7576f0e792521bd8f2e0e78ddf9fa92251bdcdde1bd976d377c6f621aa7ea2e7839e7a88a8a377930e4c6939a3738aba4c78e3b37f89e279590d1377e7ea2af92251bde36a2b3894a1bd9f8e3b646f78da9ea22d4a66e2af8eda75a86f520be66e7c546f738d833a3cb86f67d689260e1a33a0c3977a20b481f2d48592160812a9a146f72b39f8e3cb86f51bcc33a2d48ace1ba8312245903a2078e3a1bc481f2078dea73d49972d48ace98b977e2658dde35990d674b581708898157f7c3964c45fb328ca7f17e9cf521915f337b9a86975acd2e249833a38d8ace7cca0021bd9d697e6ca922d4a84a8634f5f87d8f5d7cccace0ce8e362e189ea27b892695aa85e2d495fa43e8056) (ReplayFast.packedGroup 6 0x882a37639aa33d18ec9de4ff456b0e593ae5018b9e3828d7e2058e5d0e7c31e0e793c23da8eb24f08f6a50c8fba2e9439f4f0831e18e8f6a0e786420b18b924fda01a0caa0a64198f3250c8f3a50683628a28146495439f3da808a2d4863a4fd92567da814650c8d7e0e78f3644082be3e48cd619fa62e7ea856a359872e74a4ba71908d860b18ede3d190fe928463b3da863a50c8d7e927a4a118ee58a4ca431f0c7863a29b8ed63ff8dfa40da1da32293aa2329d5a23e93820e492368a2a22a4ec8ba64ed50373b593c23ee8c893ffe37e3acced63ac4a6f0e58c6a0e4924118ec31e29b86393fecfb61904e6f415864129bca6e39b8feb4ef8b9e3828dc63fa91c21904feb0228e9939bca6e39b937a2e78e0a35f8e5e441a02a8068642022a83139bc39239b8fc71908db20ba82c68939acd39bcb52022925239b888e23288da48f92321a584e6206a3364ad858118ed3c20c78a6e50c8392495808a18e4fbb02283924954a6f29b83964a74a6f0e58f6a3b68fba2e7a36a2ce82c629b4f6b0e594093ace1da3224b0f2a48b0d3a1ccfa33d964538be71e5ae4ba34469eb242d4ae733e8cf658c49d7022a62e8cfa0163a8a2aa9e5a2b9237c4e65de463b19082ea595431f18e831d1fed06a380463b391863a0da478b2ab8dc65b4a5de26b90b2407822e275463b18e878a3b5869659387fa9158fc51feced61a587f91e2c63a0e5940a4c5a7ae1e28ba11fde1de500478b0e5a81a490a7ae4f88e16371a07a06881fa3ac463b0e5863a4c593064ca930a3b58dc68b593128899116793a01a876864118ec63a3b59f6a9628b5219082ea6b496125bd82c68e293a918ec3964e3940a371863a4f89f3e889463b3cb87d10c7c31e4de83334df9f824d7431f0cc878a18e88de0c793124c997724c2431f1a5a81a81e908e07e831e2b987f619082ea36c8e2e2e493be49482c6893a01a6aa9066092a45938bcb9e3828f6a4eda5fe43c8faa85047f781e81fa0d188fa0c486962d4a2c61fd8d4b8c5a34e1644ae73fe93c1237c39650183964f893ae0e78817441a02a8068ae518ec78a20586963cb93264ca930a3718e0a24484e61f88776165839639b8d7e2378bca3fa90f27ba8faa3a18ce6172863a715842e55a48170e58f2e557959235295951e2c81638b8fc61e28ff62e78e0a241864297f8f6a43c93a689193a93fdd3f24f69e924ef4907241a2ba8cf8d728d98e0a2f290f23ea8e863398fd23fda05a7e093a93fde1424f44fd3241a2ce07ea3511e2d4324fd93c22e7a26a1e24e2f0e5a6067188eda7694bcb2e78bc928ec27e04048171398e2e28e88ee20688164c3932a375930a8cea1de190481789988153acd6d24ff4e2f0e5940a4f28dd64eba1de2b9e60650043332b98ff60e58eb24eb930a4e093aa4f093be55588c60cc8e2e3ff8b693accff63ac8fd255583323fe8d4a4fc939e38588c681c91164469e4e41ca01a190a33e35c8e013ffcd728cf86413fed4325dc93f53acc3964f894064e38eb25024ff73fd8f2e4c24ff73cb8fd34c9932a4c18b9e35f8bca43c8faa33ea101352cb9e35f9ff92b9cae63528ba13f1d30e4ca930a7a49311352cd4a38ece3a4f193864e993da3acc8c639bcd7e2da4e3b38e93824ea96264ef8eee38b8b6a4ec864235c8b1a3fd4e3b7a4a3624fc938a2348b6938bd3aa58893bd352d4324e893de4fd93c22e7832a22e8d7e7fc4ba30e593e24eb93ca7a494092c5d5ae560959d2b9cb162e88ae5322d5be1904ba323c833a9769f36899954e2e8808a8e04ba30c3977a2cca66e2e88c8a4f6939e49488d219a9d5a25b9ca9322e3822e78b3299b8ba28cc8d727fe4ba350c93c25a894192dacb9e7f44ae74c9930e4ca930a2b993052c5c39650193ae4e393ca5028ae72e78d7e234921a8344a5f371937688d4a130d181da47942cf01f82cd217c902322483b2aba1710e7cb9e7fd43970e5839d1bbcb922e69411161e7625d6439f20e839e161a0624c4458728485862ce883a0e78dc61bb8e2a37f8dc643390d241c8faa793a5de9cd931e4c18aba2ed8b2a82e885e4c64a1320e839e4e6485f26290350e7cdc60e7a4822178dfe43390723eaa5de62b93e9277ca9a42c485f9208dc682c8dfe37190ce41c8faa977a7364e5439f1618b3a1bb839e5db8dc638a954a37f9246434898a879483b1618b3a27786ee20e885e3b28e1e599a6c64c6485f4ca883b27786ee284883a2178eca39b9d85217c83a92086ee1618b3a2e48eb24f094262a689ae217941a957a2fd217e4825098a9a2af885ea068d2a4e88cfe75d485f39193de89a88922178dfe4d590e64488ffe92a8369284c9de92086ee2848eca7f9a056599938a4fa8ef64f94a134fd89de82ca482284941a4e88ef65094a13277a0b29209ef62cca34606893a2a119425277c9de603839e2978a121bba0564894a5f1bb905a4e64a13284883a0e79232994923a225a649284c39e48f49df0e786ee4e69fe649546ef0e589de)) (q (ReplayFast.packedGroup 6 0x2a5c8be53b41ff04a81fd2a3c9365768bb9274c98a05289d22a5822a2a3902968dc0ea4b35a230e59d55605d8166005a0b3828e1653f556b2b7839655a596b5648396516556f35e8b8e8909eaa8c248a7229956d5dbce0a1e256eb2e396e95cecabe291558f0d9973918ec63a56551f30e5976d46dc39646d51b347c839646c5457563839651557db4f8a05a4f256cb99b93fd4f5d3d64bd4e5f39796c9298d7da9f58a615f6c25208d824a5f6586f2faa3193a1ce868c057eb61b824a09497e961bd96a08f986d680c2821b056ab4f888c24f2556f55ba3ea5aa556f688956d405e32a40590d167ce1e254250173db901566acc9661d59932a89509656d2128bd58ff35ea811639e2ba8af58bf57e8ac162ee1023398fd15b3ce165b3556f8fd956d601c93607598066ae817a32c585b33d92ed49cc39649c839a514576f5db945d4fbd5824fb580f40b8f6e9745807075a1d15dbc39a49e573b0e5894a31a8e395bdc9de5294b8b9a3a66d274cb8a27456eb2e594115b4c8da89d48b722d943d5b2cb8e97f543b0e5836a9fa94394eed3ba75b56a30e5928d2c4c2622c4561358492d55a7dc426a28ae271556936b18ae2760568f0238409595c03288e470b00987094afd8fe6658ae266a452f6dc999e14b9c4942cd2be42c9bcd58ccd5e943562790090e790190e5569cc7618585a5439d0e65694483120808e944561b007a449038cb4a03855f304a85767b151037d3910208a9a15575dc468e8999956fcc6229a9e694a6d29a0e5925d436c0c2436459b166a83d56bc08e94e559f14581894afd0b24af9b354e6d39a639822a5f9555785d8d2a1699212555556b64593ad421d85a627853e5f941ff08ca522421a52207f555731c8a79552e8167e754d70349779509db7a14c9c51503c99e266801e2f9844d500d69248c53d3034969d4eedd6227298994cbd32e75e53a760c989e14c98594bcd2f275c539b087823e602539768c98e615899f14ddc5626644eb73ada72e9cf532f6dc8532712531f67c85326824a776dc989a1189bd907fe74a3af40cf85da84204c81fe03380d629d9f36082531b75c9b6e158999907fd77a07f8a762d19f354bcdc4614c9b6d4b1c0ba3ba90814b0d47252b841653952bf11898694adc29e006529f31885a5041c03200881053cdde4a3d48f35491ce9a544521b8da8db519ddd226db872e6b0466f3119efd194c676194866e56d459f43e838d166c59e682859a680459f1679bc9442d43e069925d05ad85e2caa391058c09a02a8a41001c1620018169080c2024429f19479cd7a19051c31d987dd45ec4ae448cc467c7510b0338201441d7ba5eb8ae25cb40137b58011440c25276e50e78ab85a21679a35432c54a75e50b70318a3942cd61a11a845e612506f0979d7141ac5ae8f5506712e932e1b1423317c8cb641641bb02c823206e505b15ca21d3ffc0be3ff449b031849a28e503712b8c9528ec08628e4bd32f48f4a0f44fff09c81013feca6a86941ab06a92f13fdc8c27564df337c951522acff6923950222a94d11b2c5161b24ff753b951623094d53f1cff63f1949a22494953fdd4ee52788ba5354edf3b78feb3fa889622c95013fad49a22794b13f1c89622894d13eecfba527868a4974fbb19a866649b4f3b3ce8cf633e94a53e4d24203a93413dae0aa51c41ab4bea0aa4bd41a706981aa5294f47513898a5154f3b52c8cfe54a4f377ed8511002c00a2e14f3399894ee23295153b7d49e53b88c65454eb33619d993a6cd7a4614e5f35ea49d322d5863349591226cc8a5b7889a5b24e3b4b29f964884c8b22d88ca5ad4bdb4b58cfa4be4bcb2f2836a336951d2f2ccd65ce4af74ba8cd24bd4a6f9619f39265c14605492c5260c3962e68b9e5b6490731a93150d8c32a2e7a05a23091162f68fca260836123fc51678c8e7a9d28ac915ac2e29cea579133c9ea7ad9fda396439f66b8562764433723f89710c7c39e0c7856a0cd84ce3b58906265a1da4ec98be1904997241a28a3a644cf0cd8fea3f1808a0e49f8249443370cd8ed6265930a371a58a7da93aa2cc84ce24389d74568381265c336241e1da3fe4783277968d0cdc3361e048e33358cda50547831908b923f19f424ef433702285160cd819643188e21e094c266848e314581967cc864e1514783022833614590c606587824c996a24c647831459f32238900e65988fe3cb8312a1083890cdc08a2d483364ef9236382a66e1e293b50cdc08a2d483364948d7e2f2a66e43c878249243371458b522c1a2c6022814619fa66e9968a6e27588e223f8f2e555a5662df83368dd8af626548e38ce88e23fd890638e48e30228b5223c88e2976a2da6594a6f42c931d15aca6e15a4ba73358cda5b6456b0e7856a0c7481726296711fdc39605181524af463b878958915ac3964c593ae37187f615a83967a88a8a18ea4829a893fe4fe8cf6278a5e518ec3962d48bba1459242205814619f863a4fe8cda668463b99b8639205cb52) (ReplayFast.packedGroup 6 0x368696969830606a8f2e97687d689998a607841ab04b80da23b84e6206869606a87be92c87a21e68ce618da5d60808642776830d080cace2d49ea229a82010c3d2fa6c5831d06ac0da0c1977a1f5412f03688ee1398696969830638d8ed23448b5a134a1363af87d60d18dda34295f5036c0da7cd830e89988f240e87923cb830604b92fe1f581aa03688f204b92fe97687923cb83064d4922a4d593324ce95be33e88d282a9cd2190a7fa7a8412f0369f362cca7220369f360c3a26623c903a0c18f2e1e487d606a812e0368f2e0c188f21e48fbe50c412f0368f2e0c188f21f59f360c3a26640e879204b81ab284a4d2946a09904bc30603688f29768f2e5659f362cc830e1f581aa04b87922eda7fa1cd86425ba83020c88cd24e443230dc83211cddd2220743732e58cd20c043236fa93cd06ae66e2379912206874e7a4412f03688f20c18f2e56587924e893de3259a65036c3061f880da1ac8a5606a808a190812e4d4808a0c887be4c193350c8c08a190953a23d412f50d812d06ac0da02286421ac8a5606a8b920c887be0c79b163da83724ef87360b1a2710dcc6424c18c7a4e0432303686b2295808a1908af603686b229581aa0c8924e4e794324f6a6ae233a7328d98fc27ac8c5a446837206881b25088aba2a08ce63a4524f03686b229581aa022864241593a24f7a26a8049fca433a24106ac08a4b292d64be88da06a4c7b236a0a9036c0da13487be2e88c7a493831d4c1c6420baa1cd31ecc7a0c7524f0e48f6b4c288764c94c7b48d88764944ba34b692f64b292d65b492f92bdd32a4c18af52d0c1aa4b792ca23392d52c5d24e49448f74d5a0aa4d440db036888e23d89668da864206a82f6259a36a190888e0e48af74caa0aa4c942f7495a0aa4944213532a0aa533412f3da9475036c306795812e25b92fe8da8b422c5874e0369c3e206a2ca2ef84f215c810a32582120bd9d860d6980263c822a2e842f7325810a0bd8af677e4b431d2856e2064b1704b896e0c18b162d0a36a112963690a9d8677e92f63939e052c5de8a04b896e4bf83068b28b162d0cc968b44b174bd82f64ba8c9691942f73258bbe2ac8d2a5da9bf904bde560c182f61d8904232580da399953d036c44a111812e31e9c3e0369e7d0bdc30654f9e8a25c8ed279583062c5844a111a40204b8c7a0369e7e0bd874a20685762988ba10bdc44a11180da04b8c7a79f96361dc86ce0bd8ba20e49cd64ca42f74be92ca4bd82f64b74b177a29e560c19e922c58b5291e9d227694b170c19e5625c9e8a7a48ed21908b421d9874a85f881a15d96262e883927358b15589ced258986866608c968fe5cd73718dfe4338faa7354ba3495925248e8ba248c5e933258e661d9874a0fc83f698b8e5a20689a615d8a417a2d042795562758992f9795c3061f555235488cd254d5627589926578dcbee1c459e711284462ff80361c453236788e4e679524f48e925648c924e234a0a92e8cba2234a0aa4c85627497865e58948d73719f850c0cdc63828d7a81942f70c088d60bd9fcd2e8c3022e89fcd4c1d30e2349305770c8760c75d231d8876661c5ac3012803200880427485a67105865e700896e6f5577b1a59a654a5c65e1a192950c1c78e2d49f6a0c151af6d9872e74746ab2e58e550c1e50a1e39ea246b94be1f287c68ce881a13984f67709ac28ce881a13984f67708b522c1808a1aaa5da7cd830e0c1a7fa5de83e299c881d6b0d2fa4b792f635f8e0a83ea276234943d46bc78e876a50a46b86aa52f87ca1f1878e8ce9ea220684e613d9dc20c78876022932650c93da4e79ac29768cfa234a7fa7345dc32d486aa38d8ed276e8ebe84da1c2349963278d51af46b9dc178dc08a8e4881d770d4be1f2878e0e4a82e0c78876022925176ee3367c4a33176ce6861645da72ea809e1645d6b8f3a3e5699c4e66999d571d28581748d03a77043630af87620d855671559cb1003c59216283f600342c300d95650a8c2c20a85cf7373a241735d30e4449305065c5160655c5724590392eacbaa1645c539788e7d642c3560d69909553cb2e3769fa90c1d03a0ce830643e84f25534fbf5658fbd703c8465af5aef3a19aed6f2d3aa21593bd6c5d43221d93c16b4c8d222e93f55adc3965b688565ad595b989877162bc91662b4feb2498fe9439c39621e9959166d0e6166595b21396bd62bc33a613a00a1baa22d3efd39e4d492523ef93d9589c4162349bd1586d08a58955bf19a98ad42dc35663e4feb46f995a7a744cf27b84cd124c49242d47372b7a24d0b3c7360b341ff15c81fd188c62256f4653145865110dc3963fa43170c58435535e2f2586545719094554f4c61253545d317e93d110fc97e10f406f174806d078c1fa0d181e16b3d23a297c8d22975ac34e7866a49458af1a19331565e402111830e8014bcf2f398ad517d45e0e595956aec8d24f1538723088c64e156ef5bb839654d5aaba06a3c652955db6a99ce22b89d1140ac65619c95b5))))) (q (q (ReplayFast.packedGroup 6 0x88a888e96093c64fd93e685993e90cdc0da0cd93f641593f10cdc08a0368ed259993e64fb93f10bdc12e02280da0bd87d60ba95b20d88ed68a2a5c232583368e593a90cde4866b742f703692e1084c70a587412f04b878e87684d204bc2f604b87c60848ed604b83361f542130bd821204b80da18d86961b4c6d21f1c7be4ce463757895ce1ef95b25709f8257942f70bd878e87682f6134c78e7a8a50a52f87ca08480da18d865a0d8c4d24fc42f71f182f60d8812e3b5922a4d588c254f92fe25c8b1a24347c70d8812e3cf953d0d8c21204b82f61a586d21cd86424d4935638488562308b6a35ca62e4bf83611cdd35623088f51b4c31e215884657246971e4812e54f42f704b80da4cf421308482f61f192dd0bdc2121e3a1da084878e94294be1f287c6036a33a0bd92e118dcb528b18b062b387923b4834a3ae8ebe553a0169df8b8632b89fa7ee8a2a0f9a25d0bdc6d24bda29e21292ca7478792906421304b82f6084433754f92fe0cd42f704b80da51a953e1e49f7251d42135f0946504bc21204b82f61cd8ed61ef80da18d93c6385a5aa4e188ca1a5964e4c346377dc8ed611680da325904218d4737036812e1ef82f648f9f7248e42f7084812e1cd885e0bd8ed611686860e4932a7da8b32325904203a987625889d5217c2f6495473704b87be03687364b79f724b84737084812e4be82f73b587be1169fea941a83a39c89621d9a52504bc2f6084845a036812e25b86968768c9619082ea8b487350b1c2c62119ac51cdc45a1cd92fa6bea38a5844737042926a18dc6f6634432374e87ee719412f084812e0bd8ed611687d6876897232582ea1e9a5267148afa0c7412f084845a1f58ed6116897223e8c9604b9d090bdc2123b38735084c45a03682f6258896e1a582120c887be4f5879237793f250c93da4e793869da43238da87360c8421308482f625ba36a190869603686361ef885e1e488ba89aa76522ed3f62359aba4e2485f63f885d18dc45a08482f618d80da1e184d118dc96e0dc42f708480da22e82f618d87be0c793f22119bc9196c8460c746370bd88ba03693f2169d432385a74e4f642f722e821203682f61ef87861ef84d30c788764ea42f708482f618d82f60368212169865a59384d1196c0da08488ba16988de0bd84d24fd8966459916a6398e6e0fc80222d488f10bdc8ba196a36a25c864222382f5196c0da08488ba16988de1968856259925623388ee084885683d86422d4a7f225e9f7244f98e600883f223cd5fa76c48ef7dc927d233c96611692aa926465b4ae8e0a4a98dd6814a5aa43392aa3ea928284aa1263398fd24ac45a708488ba03685a61ef865a1e1c8560c7465b0c7887658a966e3828dc633ea5ed169c8ba084845a03685a623388ee215897222387868da865a58686426f3841658893dd23bc972223a36a19088d782a93f5233c5a68da8b15169c966169885623388d64a59caa4e193dd235c45a56f9caa4e19ad24e848cf4959ace48c45a725993c648f845a4e293f656f88d216948bb22e87924f548bb08480da22e8e122158ed28da8e5e19048bb1e4885f48f84d30e49311084c0da084896225b8696217a36a190845a22e88d61ef92e237788ce6fb84d252c841653a48d78da845a36c8c967619e0623ba51d22ecba21ef8b41217c7928da864211683721ef92f635e8e024339fca4b292de9cc92d51cdc45a0dcce1a1f5421303682120dc8972223890a4be9a0a96a44d382a92c10dcc12e084a36a19092f61168d7a7469062742421308487be03689663b483724b892fa1349f7253944d31efa2de1349f721a19265134c7be1cd9f72499a6b637f94de13490cd1cdc7be1168af623288c251044d33ea98b90dcced225987be04b88ba13483721168af50dcc3722319495134c45a53a873652c421303684d2217a456593a36a25c864236c888e242821223594fe5399f5251648d7284884a3ac485f4bd80da3b492e22178c5a2d6884a35f9016235485f4b888f21168dc64b6884a35f956e73086428708b522179cb523cd4ce21288f1316c68649e4b5b1a192612bdcc967324a1354094d252d9a0a35f8e024338faa8409fce8498ce65118fd253d44d304b88de2849cc638684d223b94fe8e29535284ced228494fe54da38a52b4a1304b845a23ba09123cc45a5338d7e730a57672d48ef23b84d2212a38a53348ef540949a52d9a0a33e8d7e7f048df11687d5233c37252588c653a48bb116949a53487370dc85a518dc856116a095169c4166f4908a901a4027049cd21739a19134d49a52b884a52443730dc88ba23495010dcd49a23094b10c1ca7a29f89b216942033b58971036cdfa03641ab1d8a6d904bc65e1a1925d036c0da23b84e61a5881a06a80da1a584e623b881a755812d06add56036869629588ee139921e206a5a679586fe1e68636073a4d29c3412f06a812e03688ee139881a1a583061f58f2e92c87a21e6863697582020c8c6420c3d2f650c8fb64ef41ab) (ReplayFast.packedGroup 3 0x1ac830e3b582028a2a582970888e325a03e89f94190c3c7be1ac830e89aa766169430f0228ed25998972325890a0cd93da505939e2628416197830e6f543370cd95824f34337373a7650c3d40e73742f70b187be036812e02286420bd8ed68a2a5c2325a03e4ba42f74b792f6022864235ea24a38092fa43487923b492ca5998a024ba42c7036812e0bd832a02286422e487d656c82ea0c38ed68a2a22a32582c64ed93c22c393b10c3c7860c342f71f595b202286424b68d824be8e168179fc28e292ca33d9aa9036c12e022864203682f64b887be1ac80da0cd8ed6080a28a)) (ReplayFast.packedGroup 2 0x2f733ea232807a1290b1d39e2979431080ce367d7882504bd34e77340db04b80da022878d036c20204b80da02286424b382c63b5a28a97093464d3a22a325934a758835682842c74b3808a19082c61cd86d10b1c08a1908ed259993465609351080c12e022864203682c60bd808a)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,14317174956040),(1,9434640312967181),(2,4511882413062318259),(3,1144937565596731089175692),(4,7017952859361398823),(5,14041897835146),(6,7154040715702963204),(27,2219644338576909),(30,17618531535365),(34,55935633),(50,30924181129),(51,1125845167325167863275663),(54,98989),(56,16996028190855),(65,44111497),(66,44114057),(67,32805857988),(73,33609554571),(75,4619863388712947752),(77,34274623121),(87,4830535838628321796),(88,27567671941),(89,1006718267814442965508),(90,34422234829),(101,27418237485),(103,17626477198519),(105,7259942007349775),(106,16796194269861),(110,4866742897996469257),(113,14321486209675),(120,6168419049741956),(121,3735817413582200452),(122,3735818307338051204),(125,1182532265051795270485124),(127,9024748671817357),(128,2355461360612905913476),(130,14179607584911),(131,61197509),(132,6556824359489701),(140,32124524173),(168,7514998289954515987),(174,12252775786643),(176,22587187337),(177,17488615634999),(179,4124071231773205),(180,473012783063645893698564),(186,55666837),(187,55399466),(189,4477021048561169),(192,8744179120213),(193,4582989822892267150),(194,12599998097555),(197,6979104057921671),(198,31181576237),(199,34138519581),(200,4618383304024422971),(204,8949223134615581),(208,8812201611188395),(209,105667),(210,66975412),(211,8744171510301),(218,45152300),(220,17626462251176),(229,33309),(231,17610992278053),(235,10770410850248213),(241,8810547236905101),(242,10277415978813956),(243,10281334063779877),(244,20075359784997),(245,10280715587439108),(246,10280715588487684),(255,12392635386500),(256,15692245061797),(257,15691170269828),(258,15692244011652),(259,15692245060228),(262,10347922430381574),(263,10351840516657191),(264,2002345645007969798),(265,10351222039006726),(266,10351222040579590),(269,17479757234751),(270,8389854532038313),(271,1125678966449403857542276),(273,12530342776454),(274,15829952975015),(275,15828877659782),(276,15829951401606),(277,15829952974473),(288,16034095767689),(291,8211176638467728),(292,28095355529),(294,16039733435017),(307,7226772282759339),(309,10492578540574247),(310,10492233332577802),(311,10492441101620746),(312,10492234943714826),(320,12805221734026),(321,49420984337),(322,16103756617354),(323,16105367230090),(324,16105367754378),(326,17615853013037),(331,8174478684092461),(337,23665383469),(346,8809174868765316),(353,8953282974030510),(358,1681830378630878361647),(359,1792762621682010100868),(366,5372024636390266407),(370,10492579215333419),(372,14180012596877),(376,2787442229736397100046),(392,16455282546319),(393,4439156312191880854),(394,11842739051140),(395,32122162831),(396,17693037657743),(398,8951012534026270),(400,55673428),(404,6767379191454225),(406,17478921775645),(411,32139202725),(413,3753268998083475509),(426,13378667733375053),(434,13217940185133),(439,1024624368479409277956),(440,16447085301389),(441,10774259677816338),(443,28507683357),(444,4114790488142080671),(445,12804386464265),(446,17556279490229),(449,16105368540813),(451,16655125670067),(452,16654588274322),(453,16655125145234),(454,16655125669522),(469,12805891771029),(471,32931145365),(475,14872046824101),(480,4546888791623755824),(482,17077673489),(483,55673513),(484,66945695),(487,8670227178548915),(499,12186470390404),(509,7190825384819213),(510,15589986833),(512,14664676221069),(514,14458252261035),(515,2001149307240846345),(516,14458251208363),(517,3681705076307820596),(518,25550480554),(519,7508313695930512),(523,8670227180375702),(526,56562395665),(538,4474834546217),(546,586496936150852117219868),(550,4582848052438531615),(553,8950049662385215),(554,8950049662336540),(557,3140073207554137116),(568,33876400685),(570,8597586791188628),(575,8918437356180525),(576,31332872405),(577,25811296832),(579,25954172462),(593,23129574037),(607,62490254),(608,17344738933277),(611,22276404709925),(613,4546815948555041293),(614,30657321157),(615,28507736708),(616,30655220356),(617,30657317508),(618,16040145816196),(623,30924181126),(624,34279874207),(628,5851778923025),(631,33332784),(645,17557472763039),(646,27831131807),(648,8600955246929951),(654,14384956248710),(660,11428723229),(661,34276210352),(662,28398210555423),(664,12113723592721),(667,8282783541188250),(668,9841669866031),(669,8174203805136937),(672,31998451342),(675,34426674847),(677,3465313213545725468),(679,44849454609),(685,27836909713),(690,23666968621),(692,12874881522345),(697,7260373543345716),(698,16383071575697),(699,23380215507476),(702,15962819557917),(703,29046966420),(704,34013014676),(706,32805062804),(707,4474748070557210),(708,14179603651209),(710,17061928465),(711,8950045889560593),(712,8121536252950),(718,55617565),(719,34274623118),(725,3036744020126922992142),(727,2092490415115353617),(729,31319214733),(738,14321488073870),(745,8880506338050093),(746,7189729796759684),(753,1154648567740374532),(754,17344733698588),(755,4472890358527536),(756,1244544569842616847),(757,15828877396617),(758,34136972828),(760,7011619336587609122),(780,4370911592200213),(793,16042699105430),(794,50405919),(799,17626477220583),(802,4546819251670122526),(803,31333109925),(804,13149220708495),(805,119464),(806,6561611423455139883),(807,64326293),(812,6838846670838916),(816,17211874712234),(827,55601693),(832,130813),(836,34286171823),(842,34154060974),(843,17548613347999),(848,34022730421),(849,25305573530160),(850,14872041577093),(854,34157469888),(859,32812922551),(866,12815647305127461),(869,16934037429895),(873,30791801525),(876,33887201460),(878,44849454623),(892,8951012521705500),(907,4582918421191884858),(908,14321218837137),(910,25811296284),(911,14589768280129),(918,27296102066),(920,34280402591),(921,8174891275718697),(923,14594466445853),(924,66976500),(929,8951012538244672),(930,1611500467848723836206092),(931,17620019797663),(933,11839114384521),(934,14585336987676),(936,47262343),(941,4620674970290837675),(951,8950049660239388),(952,14644820325207062),(953,203559),(954,5388629661773728772),(955,4477015540133405),(956,208749),(957,10623418927),(959,4847493743902462982),(960,201485),(961,150285),(962,207629),(963,199439),(966,207631),(967,17556538488495),(968,23801450149),(969,204565),(970,55675557),(971,49114783),(972,8950049631125020),(973,2310065781366694173867),(974,17482441612828),(976,20733457),(977,7473126880590876),(979,201509),(980,7402901781444267),(982,20150530116117),(983,5282589130093533228),(984,109251),(987,213885),(989,217897),(990,164470),(991,8812748686059679),(996,13216725893129),(997,211759),(998,2001853407536357385),(999,26267918565943),(1001,34290366111),(1002,211839),(1003,203571),(1004,21380014731),(1006,13217531191836),(1009,6768205737000476),(1010,213819),(1011,8738131708996),(1015,204605),(1016,162573),(1017,199487),(1018,34274629791),(1020,6857161250661505604),(1021,9020273016731191),(1022,16454879893135),(1023,14384956772996),(1024,20080732949013),(1025,5858697831980762146),(1026,203589),(1027,22860077101),(1028,17693037657774),(1030,55617600),(1031,215881),(1032,217929),(1033,219977),(1034,6767379195388461),(1035,213837),(1037,119461),(1038,49903267),(1039,211791),(1042,66976464),(1043,217969),(1046,16104159794829),(1047,45664479821),(1049,8210145435736104),(1050,10351839843208710),(1051,14308162429457),(1052,215929),(1053,10492441102145579),(1054,2292231132318556207),(1055,22279762250253),(1056,10492233063878159),(1057,5990982251207176),(1059,24607800986),(1060,7335878853892539431),(1063,32928518309),(1064,3447165995216348298),(1068,6203878968162345),(1069,3175751053664598540),(1071,17350251342003),(1072,24198325389),(1073,27418188301),(1074,15950984534565),(1077,6838365632402564),(1078,16934037426823),(1080,20218437193225),(1081,8879680886430237),(1082,17548611246751),(1083,51304497711),(1085,4406446155413564),(1086,6836922120737924),(1088,12113722505233),(1089,8599512944781884),(1090,3717099050713495567),(1091,34282237599),(1092,51304492591),(1095,17066400304),(1096,31316856485),(1097,15695608357508),(1099,51304504891),(1101,2309344500429298928772),(1102,13426113454129),(1105,45666839117),(1110,67238555),(1117,31327619725),(1118,61165221),(1119,9023993152591957),(1120,66976494),(1121,28476211228),(1123,61170313),(1127,3283766948358286364),(1128,3824198903642761244),(1131,3429009813364828693),(1132,27430831692),(1133,27431573569),(1135,34288006815),(1136,32933761189),(1142,14044990863981),(1144,34274632863),(1145,28504816245),(1148,17475991305281),(1154,6697835918612127),(1155,105155),(1156,32123213455),(1157,32677665966),(1158,17625132943540),(1159,66684561),(1169,8881056095961116),(1180,14177456397377),(1190,13217531190288),(1191,17486886296747),(1192,8881054492453392),(1197,3662869445675231742980),(1199,4402419562538366988),(1201,256604356550534068533203972),(1212,7330053738231853),(1222,7329638200145965),(1223,3068227756445686286),(1224,9023985630345740),(1227,15965778638893),(1245,3427669027654228517),(1253,5780013994498574),(1254,9776991860753),(1257,5992631518648840),(1262,15970887340092),(1268,14179207291023),(1280,11979775302665),(1287,7226289090271369),(1289,4293419473298552877),(1290,10317556886820389),(1291,23123008137),(1294,23126901292),(1301,28495620126),(1303,17480558378014),(1310,119337),(1315,7367647746415268),(1327,50680372),(1328,8880504743975476),(1329,4934416534354444),(1333,14321479391879),(1347,26130200691259),(1352,8954175232203292),(1361,17342319854141),(1362,305056499144967059894901216388),(1363,8989365398497428),(1364,17616384369796),(1365,8953282428491947),(1368,8988677133917858),(1369,3753194840636021261),(1370,13218321021461),(1372,22321717),(1374,8210351870268584),(1375,8810552217646221),(1376,32811597),(1379,33311),(1383,9914565593133),(1384,4620672214666663583),(1385,34154043047),(1386,9019316736391213),(1387,16860475116169),(1388,66945719),(1390,12530342776457),(1393,31320001156),(1396,3699788614818142854),(1397,7330050517006381),(1398,4402421487763499568),(1399,16172745317004),(1404,22994559117),(1406,14872049183365),(1407,7471479506922028),(1408,14111832365701),(1409,17546997218948),(1410,8599512944793685),(1411,16454885153966),(1413,210999),(1420,17350524233893),(1421,33887211220),(1423,1774244235685871770653),(1428,4223403268374352037),(1429,37820041),(1430,14872042625189),(1431,32944007348),(1433,67213969),(1434,4294759441364491396),(1441,32139222190),(1442,28397003120150),(1443,15692244011657),(1444,8600949594819132),(1445,131319),(1447,4402421075440597034),(1448,6766963651000848),(1450,6768205724680255),(1452,54368908),(1453,4546819255419566621),(1458,14870971980864),(1459,8735304735261),(1466,28507699805),(1467,17488620354684),(1468,27566103185),(1469,7259954897509404),(1470,14507875523085),(1474,31328409797),(1481,4582425771281570985),(1486,27566088844),(1493,4403554421077552),(1494,30657322701),(1495,28368791731),(1496,14388849351306),(1497,17205013863071),(1498,27694521884),(1499,17078459921),(1500,16792709661),(1501,8175854960539707),(1503,17349844756628),(1523,16386429344305),(1525,16860340898436),(1526,13453649289739840),(1530,6697144150948881),(1531,13491065852421),(1532,24206191245),(1537,2355460867207464821384),(1539,7516409657426217020),(1541,4616691838257209864),(1543,17486886589134),(1549,32943220404),(1550,189044),(1555,13081847360170),(1558,27682201116),(1559,31998188230),(1563,120553),(1564,32805857940),(1568,4617888244906876945),(1569,17556546614943),(1579,6592077583964319),(1581,14595954649741),(1583,3898618739370041477),(1584,25682073767),(1592,3838674943876621),(1593,6838848416464516),(1599,16799528477),(1602,17612086999581),(1603,16791486146613),(1605,14594315676181),(1606,10351221367918095),(1608,16654588274325),(1611,32927468164),(1615,23666956333),(1616,2236241789317085145100),(1617,8597104271353901),(1618,13079554325549),(1622,4402281167039584916),(1623,27425588877),(1626,17343119423518),(1632,2254039801739206746124),(1634,15966583986221),(1636,7261185678260241),(1642,12117212160008),(1657,6415949296652455),(1660,14182015336476),(1664,7366751708338317),(1668,5992632336538126),(1672,25811296285),(1673,16452051345033),(1677,22555927049),(1688,1025597568283200200196),(1692,15964969167413),(1694,29167006862),(1707,10492441101620749),(1708,1755652461492973095444),(1712,17205419661963),(1721,10492441772709391),(1723,615260161766271731573489684),(1729,17411578094746),(1731,51191839),(1734,16447354001037),(1738,17615039783469),(1742,13080365923373),(1752,31328406148),(1764,14320000879184),(1784,9023577350764591),(1790,4295601049061874729),(1795,2327755070624253635101),(1799,8246431608559245),(1805,13080635955259),(1807,55650951),(1813,25146771103),(1816,8881056112503360),(1833,4293701772895871019),(1853,50498677303),(1867,27971098763),(1868,1144938179108622620771482),(1869,17480564665920),(1882,4312773845250035879),(1902,4512199486205425332),(1904,17478939077149),(1924,25546276491),(1925,61723304),(1926,31167652412),(1927,2356400012111277022882),(1928,25550470806),(1929,64344806),(1930,49412857903),(1931,617470062916791842435042436),(1932,66447547),(1933,15761235076754),(1934,1206199545396419499736721),(1935,8914727983733402),(1936,17555601334463),(1937,16383070510219),(1938,27702433451),(1939,213845),(1940,1792762621681473227908),(1942,2125489689979423114394),(1943,8953285390736538),(1944,17271987721866),(1945,12392635386505),(1946,16454879108267),(1947,32132126375),(1948,12186336434820),(1949,27836910734),(1950,17207031053978),(1951,33073499286),(1952,1155014415858024070682),(1953,15590262792),(1955,31193094221),(1957,32939009701),(1958,62771940),(1959,34274628767),(1960,109264),(1961,13081846046381),(1963,7155734524663464994),(1965,27295045803),(1966,7983829655620),(1967,203557),(1968,31333134549),(1969,11841933744778),(1970,26486067365),(1971,16861283575442),(1972,34291936943),(1973,199467),(1974,53578405),(1975,153357),(1976,162603),(1977,26488166565),(1979,515273876609958972247558),(1980,9058839049895598),(1981,56728209),(1982,26130208814621),(1984,26488164517),(1985,199463),(1986,31326308996),(1987,16034633436815),(1991,31332585639),(1992,33743280780),(1993,1913118077396995599),(1994,199475),(1995,8105555071946919),(1996,28635650213),(1997,25953123990),(2000,8744174922300),(2001,17411173078170),(2002,66976472),(2005,3359418948435011729964),(2007,6838640511356036),(2008,12109554426428),(2009,14317302634556),(2010,66433217),(2011,22309405),(2012,33322551),(2013,31319215759),(2014,8810551537900164),(2015,51304496187),(2018,13217941757993),(2019,17551705863839),(2020,32932193941),(2024,20493313791503),(2025,576442290794134596414688398),(2027,31332590247),(2028,14665353882253),(2029,17208107947659),(2030,8989020060222626),(2031,15591565853),(2032,17077692526),(2033,4620673727438085794),(2035,26267918560799),(2037,15593417284),(2038,8246431608559242),(2040,34426681015),(2041,34291938975),(2047,27566093964),(2048,17208109275802),(2051,4403020863482958982),(2053,47262347),(2056,8738127241263),(2057,16448428265094),(2059,44045736518),(2060,15597609008),(2061,50628436016),(2062,44044426760),(2065,23376992438292),(2068,192567),(2071,33322527),(2072,33325627),(2074,66447515),(2075,8918925657080994),(2076,51304526910),(2078,24607800974),(2080,54368964),(2082,213108),(2083,44095548),(2089,8601358580244),(2091,25144671886),(2092,25144671889),(2093,27971656332),(2094,14252498312849),(2095,23932512403),(2098,32936921732),(2099,16860476164749),(2101,14976354495274513),(2102,12874210433676),(2103,12875151531693),(2107,28507736713),(2108,33887212244),(2112,51304528494),(2114,67218128),(2117,14654327004749),(2118,11839786261130),(2119,30657317517),(2123,6556135951508111),(2124,2337664473476528424090),(2128,51304528463),(2129,19364909700),(2131,33742489740),(2133,3848402028003361593868),(2134,7189451021032068),(2135,1173570164624520418374),(2136,8124491672084),(2137,8737996962871),(2138,66447563),(2139,34273574554),(2140,56562395728),(2141,27291900075),(2142,7445551224578154575),(2143,28507736741),(2144,64309897),(2145,17418830579852),(2147,44857597517),(2148,32939018884),(2149,32939018893),(2150,27971106444),(2151,28507736717),(2154,56536113220),(2155,23129522737),(2156,17556546616507),(2157,11839114910340),(2158,17351061129396),(2159,27566086283),(2160,33887211188),(2162,8595174071757341),(2165,8124491672132),(2168,65103),(2170,8124488518724),(2171,4602202692574348450),(2174,26130198594107),(2175,15692245060237),(2176,17411174394527),(2178,23124058253),(2181,4186670920545378345),(2182,16864779537033),(2184,16866929109171),(2186,67214993),(2191,67239677),(2192,50498694229),(2194,17076090423),(2197,16799526420),(2198,2236207379969595496098),(2203,10281332988987908),(2207,33324091),(2208,34426180325),(2209,16868808157349),(2210,34010923665),(2211,16860476164740),(2212,32928516757),(2213,16105367230093),(2216,12528190827142),(2217,12117487982637),(2218,41756302),(2222,49888915),(2224,30452301),(2226,66945723),(2229,67238587),(2233,8602298117685),(2234,32945055924),(2235,16654588274309),(2237,25550470798),(2238,33743280836),(2241,7259957204163206),(2242,13378666921752635),(2243,3500750621911618697),(2244,3428940215059029127),(2245,29046938245),(2247,10783124490315282),(2252,16796599281810),(2253,16796599281843),(2254,17345944316083),(2256,16860746704530),(2257,25140472974),(2259,29046950533),(2261,32805046917),(2263,28103220877),(2266,131285),(2267,9023165806430729),(2268,14592727393421),(2270,16448965925035),(2272,55667892),(2273,12392635386509),(2274,33322543),(2275,16860476166309),(2276,34416467661),(2279,7297072978272909),(2281,3699789372880132742),(2282,33610372250),(2283,34426178245),(2284,16447756654218),(2285,27425327757),(2286,31326309001),(2287,8245948559480484),(2288,66955969),(2290,31328406153),(2291,14321487269511),(2292,16386420183048),(2294,20218434833935),(2295,14037734197265),(2296,17615046080557),(2299,10351839440555529),(2300,4866107376249082886),(2303,15828877659785),(2305,16448428265639),(2306,66410540),(2307,13690713733621269),(2308,14041903602313),(2309,923275503066725490189),(2311,8212346883627145),(2312,15691170269833),(2313,31317904009),(2315,15691170269837),(2316,16034767653517),(2317,12805221734029),(2318,11980184308365),(2319,17205419666067),(2320,3356741605425482884),(2321,14385500985993),(2323,8036633336452228),(2327,27425580685),(2328,16386428592208),(2330,64072388),(2331,17414266386079),(2332,31317904013),(2333,28398210284561),(2334,55937172),(2336,54345361),(2338,106695),(2340,106647),(2345,16806092365),(2349,16105367754375),(2351,22586137225),(2352,4402421487757457456),(2353,6908253586874413),(2354,8600953375221805),(2355,8989227815886503),(2357,16386434642598),(2358,11978432912009),(2359,8744181225564),(2361,23096999441),(2362,15902841859734),(2363,15866044464),(2364,17615039789101),(2367,34022738597),(2371,17350255012005),(2373,17626476151483),(2378,8810965071124621),(2379,10774259677816341),(2380,16383071558791),(2381,8879680917633588),(2382,16860475116164),(2383,17624996051517),(2384,7189454645172868),(2385,17620828235917),(2388,16860072462989),(2390,34291155639),(2392,11564237001348),(2395,33887213236),(2396,21380013195),(2400,66976449),(2401,27295046827),(2402,34007774879),(2403,12113438595601),(2404,16864913729668),(2406,8597103459751981),(2408,7614279934628007),(2411,16655125145237),(2412,17488635873978),(2413,6132957785692806),(2414,32927468181),(2415,30645766805),(2416,17626198808773),(2418,14591115438089),(2419,6132957785691273),(2422,25953123982),(2423,110165583),(2428,34022738645),(2429,17416820206228),(2430,4185544952321740935),(2435,10278585284708868),(2436,17557083483823),(2437,31323154609),(2439,11694763786934796),(2442,25817080457),(2443,64072340),(2444,27967662144),(2445,55862927408),(2446,13217510220305),(2447,12392635386517),(2449,4566279105339288226),(2451,34288006839),(2453,17557075357359),(2455,119473),(2458,32809265869),(2459,56729293),(2460,62496461),(2463,2356471999337510821538),(2466,12461489332876),(2467,14940098106510),(2468,1903479960779104483869),(2470,17548612034221),(2472,55941777),(2473,8881057708411420),(2476,28493292685),(2479,10615544351),(2480,34426188917),(2482,14592731589266),(2483,10281334062729737),(2484,8738127240745),(2487,17557486137007),(2488,56572049014),(2489,4186670233074835497),(2490,15966576595473),(2491,25303283948049),(2492,8916311358122636),(2493,16383207119502),(2494,8597104265033773),(2495,4617890158425954829),(2496,8670293209736358),(2498,13378805572876348),(2500,17623360229905),(2501,17556546614959),(2502,8141842048179854),(2505,10492441507945515),(2506,6415949295079045),(2510,24199899780),(2511,17273598859435),(2512,25684699311),(2514,17273598334602),(2516,16861284100275),(2517,28367202948),(2518,4547100722075044416),(2519,16035841395332),(2520,34154072750),(2524,16105367754383),(2525,4566239927715842186),(2529,14044990873741),(2530,9714466961762820),(2531,13150431831698),(2532,7366751707811981),(2534,20081801185813),(2537,17066656303),(2539,17411172293279),(2542,9018764028815368),(2543,61188289),(2545,31193095740),(2546,32004743228),(2547,15970882052113),(2548,8174887778672657),(2550,4293628933753561105),(2551,13217269096497),(2552,66447553),(2553,34013020853),(2554,32801311),(2555,524902932689793821971462),(2556,55937205),(2557,8883323588662437),(2558,17486880005263),(2560,4512232880379357354),(2561,66429121),(2562,27418237577),(2565,1163698193149439382459524),(2566,24607800977),(2567,16447755603590),(2568,14388858017933),(2570,67207849),(2579,27832180383),(2581,8422282870464655),(2582,27971127451),(2584,8605794599483),(2585,17066391057),(2586,28639844517),(2587,7472512983427648),(2588,17615852959789),(2589,31332584085),(2590,5215341765757500),(2591,8918511037785220),(2592,33611420826),(2593,14522669627949),(2595,8808968173212826)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s30296,get4 s30296 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s30296 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e38cd60c042c7022878e32583622fc412f0b1808a3b5878e3258bce04b4bf33b59d092f3c362742412f0b1808a3b5a28a970878e325812d0b1c08a1e38bce4d48bce02280da0bd82c650588e219c8bf20d59cb92fcc1523369aa662d99790d8c0da19c82f50b1cbf22f380da0bd96660d89ef62ca80da0bd93be1ef86724f689de0b1a0ba5084bf350c8bcf03682f621e8bce2fc808a1e380da0bd8c9619c9cb52fcc08a1e393552f3c08a39b4ba32e89baa14a9c792e8c55e14e9b252dacc9676146b31ac93192d6dd6e15999c1080c02e08046b31ac855e15999252d0ca420a08a352c5c27a5074b07310a2f92bdcaf66dc90ca72d4af72bd85421579cfd2bddbaa1549b452b2c0da7074a5f73f9cb61599975287c53a7054a036df9bbe1549b4d1cdc0da1cd82f521cc87221695110d8c71e21b836125fc2f60cca3b21514843561839651343778bd9e7a0dd9e21002d75e002439f0e79b8264d85666f0439f0e7855e15699e11acdba215699c50e0ccd60e0465b3368cd65ab451b3368cd65b143833369599063c66622c9079013c38230683b2013802a2fd83be25f82e26438dae013802a0e0897e0ef83b20b8990e0638eca1ac418f0e0818e47a83ba0ef91aa14691d60c78876211920247b833a7d1451b0e0818e28091a9063c84219687f2063839646483820e58c6a0e69131063c38225f8396193804e00a804600e818e4679c5646982f320c8bcd063c396146864e0ee83b200a80460bc8ace2d49ea228791ba99b818e0cc4a1f0e591320ee83b200a804691d8fee0cc895e063886220c8a2a471a46e469451b0e0a48246e82f29a8a16646c42f30ec804e00a83be0bc851a64348430e08841196c38219688434818396473465b0ee83be223881a0e0884247a91ee19691a9210c3ba0ef888e206839622791a51fcc3ba0ec85831608aca0bd451b3068bf636d43830e085191accc1a2fd9219146c51a1a7c3ba0ef881a459451b45880da0bd83ba0ec83be210851a1a786b26d5853270d46b31a7916203682f621083b2013802a1fc9b6625b872e5549abd1a7d16203682f621083ba0ec804e00a83be70b9b1e1cb9a8a25b9551146c0da0bd83ba0ec8ac90e0c96603682f60ee83b225885190dacbe658341930508a1d062d4920e5962d014ce2a9cf404b7e4a5ae35a8e7900fc55a6c9402f3d8920e064818a0e5802e014804a00f836a8b091a1064d1b6062c18a4628192479a86e064c3823058bf20628daa00b8a5e487920e47d914a03682f6064867e476a78674486b21a78405297d20e0e08c162fc818a36a91f60368ed24769e0d0e0c9fe3058bf20628daa00b8a5e0e080da0bd91da7839d8e3b4921e9e199de1ac854e101869e7444a5f27f8382064cbf20628c0e3058daa00b804a03682f6476850a7639c8a14d99de78381923b4921d0e0d58247f436b062802e014804a00f91ca35e91a1062c18a4558d024879b0d0d1c8b281c418b2bd80da0bd8d020d1802e30380520128c0200f8ed688a9f6a9628bbe3a382e60628b329108a8a4578d220da8a5e1af915a284838211d888e6f8990a80891d1297ca5e56a4af745c83964544ac71579b51297db2a9bf99851acc2f6303804a0cc85461ac8509162d93e16282f5163ca5ea1c9c2a14e9d150dad15e44e80da19582f50ccc58e40382f50cbcd1661742fb0cb9e810bdd2d20bda40a4de833290282f64b483964daa3c20e5936a3b4937a36c95fe76688764d742f72bd92d22c193620bd836a35e8dce37d8b1637383960bd8ac60da936a43390d23ea9e4e7f3a10245193664c08ce64db9f3699c82fa5a293712c5c3964da93668b2937d2c1c2f60da8d7a7be90fe41c9cf64d84af74b483961ef936929bced259942f729b8af60da8e462d48ace8da9ea22a282f69209ef602283464da8eda0e59f8e5219482465947e3bd97564d69e3a86b42f70bd922d2bdca6e0bd943a4da808a48b4a872a69d6d0bdc2f68f08b050bde4e60da8aae4c0937e2a18dc60bd935a2bd8b074da83964b44af707e8b520daa5da99ba07a4b493664db8eee4d84a874df976e4dc4a6f29b83965224a6f1909369232c64e2324a5fa1c851e1549c8d284e3e22849bc214e9b31284c52a1579c8d280c39231a914127ec39654649d74818cf647e497f47a8396466497b51b89de51d48fb0eea25923dd8d21189c0123cdbf611898c523bc86e210885a53b48df05c9d2d235d5b60e59461233dcea73f8d3274048cb9188d3a34f9df1230d49e54588da51248bb14e99ed217c85e637856667e485f157855a63b47d714798f62b8994d1f1c54e14d9a862b89c151e1dcde6a88ae27414737151a4362b2462b151862a2b2470b3939ddd1b4deca1db46b317c85ee25f41af06c9a4d069d10a06981ae51446978a09fad18dcb72319a06d169d23e488865a48d44d30879811105cb527a8810e2a2a61d090d882605822e09098f10d8ced20c7433729b85110c3c30e2d189b6794430f7918a862df859d) (ReplayFast.packedGroup 6 0x91353331f687de244984d4cad32a5cf975215497494cad32a150855e5e5532b5ed854a5e15327a2182ee5ed85325d2531b62898da39398d522dd50621d96d922ccc5291a42c30b09669164c39622c88b652c43e30f88591252cc6a4b248b325288ae22c945d4c3d30e73b53131f786ea1f6530b4c4931a4c2982d4c6c54a15498314c4d87a6108542627530f1579b414c2c55e61a53070368e3b6888e394c0d9c615499714bfc12203480554b6c96a20a52d30e594a1476cb2e9c04637318863523bc4aa476483723b8886213883652e52c31ed99e54afcaf236c52bb98e92414accde61ee52ab0c0a715235c0da235527b0e592d9221d4b60e59661220c8860e58881439d0e649e52a732d8509072c1ca5994c9b30a8c99482c4aa48249177d18826245a341247c33a2479b05072c08a0724e933a480d9072ceda23381c94a5cc1a0df41cb4978abe2ed8b320ec8a4628da2fa39e8b7e46d8fbe1d6837e82f81ca31e48cf9a88f29232c8ca2334bcb2fe89ea2f252833da84068bea4fd030e2aa0a382928d180c231e527b49e94ee214951149fc0561d8874a82f527b219883653f526b35c9e313afc92a36a45171458ebd1dbc5161db509f145909d499c5168a5497f145897d014c51601452631459a013fac5163fa4e33145a3850bdce320bd46d314586d1352cd4a0bd48fb23e82f518ac51618a525f5bc82f537dcdf60bd524f58082f52eacbaa0bd523752382f548cdac20bd40db03682f548bd95a0bd522b14598ad487c516856521b9a282f53a5c5163a54ddf37782f5484c516555520f145a4113adc5163ad520b145a421481c51690b40cf14580cd133c5161335203145a63d47fc51684651fb145a52932bccae0bd481f20782f547dd7660bd51ef145965147ad57a0bd50eb43a82f5479c5167de51db1459e65475c51691751d357782f5473c51665751cb14594d5471c51691c43c714583c546ec516a1a51b7145a0cd469c5167b143431458341468c51650b519f1459659466c51688251971459209464c5169f7518b145a12d45ce0da0bd4947145894545ac51691147cf14587cd459c5169e45163145a821457c5167b95157145a855454c5168e3514b145a1fd451c5167f651439eb82f544fc5169d2513b145a73d44de7760bd5133145a175442c5168a350fb7a982f5435e69a0bd4ad32b482f5432e0de0bd508b145a54110fc43e0bd507b145a425418c5169075057145a431410c5166c65017145a379403c5168ec4fef14592113f4c51686d4fc314594c13efc5168a4401714580153edc51663046e314586e13dac5167b24f631459eb53cfc5167984ef778f82f50f8c3e20bd43f30fc82f5103c516103457715d82f515ec57a0bd418706182f515bc56e0bd457315c82f513bc4ee0bd44f713d82f513ac4ea0bd417705d82f50f7c3de0bd44031458401101c51610143ff14583fd1aec5161ae46bf14586bd140c51614046c314586c11a6c69a0bd419b1458199143c516143450b14585090f9c3e60bd43fb0fe82f50fdc3f60bd457f15f82f51abc6ae0bd46931a482f5139c4e60bd416f05b82f505ec17a0bd44f313c82f5151c546164c5920bd418306082f5003c00e0bd419f24b819d3bbe5720154ecf23f812a1604ebf09e8e953ace4c25a78526a1e9d651dbc76e5964e931f28e8f382878d386c5526724e0b1459f311bdc6f648f47d71f58e1a73f47d7147855271e47c71908e0a1f5854e15499be6778ae2641452365187c693092be1489a8a2b89c4139bc0da427a7e11f5d5da15999811f1c7c61f59981397dc3614e8e5e1f99c31397ddaa717853a7524e1b14e9c19004df060044e0b93092be1559aca7598ae27634dfb75c9b6e1529cb118dccb604b402f00b863523ec02e23e400f00b800d07ac02e07a430f00b830d37dc02e8e941e700b81e5377c02e6014dab00b98e535ac02e5524d0b00ba815167c02e1674cb300b9d3132bc02e78b46f300b86f107dc02e07d4c7b00b95d1316c02e8c34c1f00ba645306c02e43e4c1700b9fc5303c02e44d4c0300ba00d2fcc02e99f4bcf00b90d52f2c02e84c496b00b9f5d236c02e32c46b700ba1ed0d8c02e81b430300b9fb90b1c02e796412f00b8c1d015c02e015408b04b82c61ad808aa018ed60a08c967618c960d699d5022c12e022864e0c0942227794310c0c0da0bd82c604b86b6335887a823408b2ae812e1ad86a602280da0bd8c960c088da0d89419236c0da04b8abaa01808a1a983021ad8c960b186420bd88da0d89415236cb9221e9f410d8caa63369ddd0b1c12e1ad86a603692fa0b183622aea482a018c962f29dde77e896a76a8bce2369e8e5284bcf2a9944d0d8d2fa04b86b61a9864e34a83623b58c965bd8cfa780436304b86a60b192fa1ad864e0368bca34a8c9677c8cfa5bd4303161a6710b1c12e25b966504bc12e4be812e022878e0b18dc619080da0bd8dfe41ca5de51b8abaa01830251c42c704b808a19080da0bd82c64bd8303)) (q (ReplayFast.packedGroup 6 0x7aa532015450f143869a144414f1fd814d295cf92169493f4dc852e14e855e6cb490b39d88f338a913d229ce6a39047934e99386157852a61947375fe855e5f746f71579931053d26e05395051a9d6a2496465b0ee84fe4aa452324f8521166db0617a9f45156dbe611898a90f0c55e0f085e623c43c30f08ba114bd4264dc45232299949146c55a1468566157991d146d3766d9440f02692810e0cf6a29143736dc9d627609ac63d6a79907fc0da16681fe0c9878e1bd896214b8bbe19b8ed607f8326036878e56c86f6258852e2ef8e8e166a5821e4851a2ae86a61cd836a0dc8cb6103874a65285220e0931d146c1fe0c980da1e386f6258852e2ef859a1af8d1a2b04383146865a22f83811cdc1fe0c980da1e38bbe1bd896214b859a96086a62ae836a47b88e24c746f703681fe0c9878e251859a85f8e8e1f180da07f83261e38946166a17e3a391c62428bea4de80da295926619087d63aca4c907fc59a07f85461cd937907fc0da258852e8da878e07f83323ad85f22cb8de22f09e6a2ae86bd166c6f6166890a3fd8e323974ff71bd859a24281ff03681fe8da878e3aecc962e84e5f29b86f6166890a18a80d938cc0da025a5462b2c78e3258af5242c09a10346f703686f6151858a0c98f2a1e38a4285384ce956874a4d746f7036896214ba36a2eea2ca405878e2cb83323ae8f6a853459b2ef8abe0368a32166896207fa36a8b2878e3258ba28da878e04280da3a38e3225193961d286f69728e5e1efd692758459b2ef8ab22af8bea1e480da2b2832602691c61e383fe04287be8b28972499890a4e5820a50087d61664acb2fa85822b289713b0da5268b853a6834eb794580da4058ec22428eb53b5c282065484f2138ed65ca873a5d04ed71c987225c8490f32d8581213d79a5d2872e5cb484b212887653b45a74ea884e4958ed21699252036922221e8cd6764484f441924203685a6494884e441924203685a64948cd62438ed649290f23ea85a6494a102339910649080da169a6724314ed724390f23ea85a68509251243c5a6494a70a2e79221213c87a48845a74ea85a69609255169d2220e592423b585a68b5923d169c5a68179225169c5a648f92220e5a58a49045a73a093b21f891064908ed616992221ef96ce213923a2438ff54ecc0da4ead242441c3964884cdf02f80552b5c47617f86c50d7d1b615e42ef7b88881054c152127857a38c874a02684062fa835e2dca55239e89462b38f2a0bb97b6582864243942ef054857a127809a1018bea38c874a0d792660bb8b6614e97b10d7cb762dc882a20885ea41641533378ace2b6835e9b281510d7cad62b3a285054cb6e2b38f2a3378a422dd8b722b58ada0d781525d7871215ba88d337c7621d287660d7cb762b38f2a2dc8b6e2908e7a05480da15b82ee20a91060d78cde4ec97ba4ea97aa1fb94f10d7cace5ed835e5e9960a1fb94f9441cace3ca93c20e596da5b996be9d691054f0cace3ca952e9a994fe441d1061fb979d4efc39654753b74ed97125c685525c353b74ed96fa5e153b715385665e553b32b38cde3939106504435f5c697b60d79731337ccde28297c639397ad337d712393971d054cb7239e8152337910658293b2159971d337cace504952e4618cde21997b5054cb7239e8ace4ea93b2190815250453b3441960a15997022b89715054cace0e581525b9887a5c453ab5cd971e0d797b9062c39658f8189197c682197949d49dd27a4eb4ae72b993c1265d276265951d148c81a2588521103c0da10387ca101452315f80da8d580aa028852219053a361692f9465c74e96b45872aca6727a88585079e2ba07988d9156db8a66d855a753437744c91967848f3e0dd539f27299b94e5d8c6626853a61853933b480894c7d32e75e48bb684931e15788b94bcd2f24e2d38a14e855e6c8538b71d852a6e8538760a853a61048bb22e9a114dfd9c614d9c754dec196036532f4cb99561599c794cbc53a14d99c914bd6963b0403f14b803e14d932d1cdc08a2958972242873549dc99605392754dcdc86762852a6ee536f6769d8a1569bb94dad7b65c6855a5d4532f14a992944ed13220285012e8cba24cb43270368b5238287ca0c94e8f03687663a3909d431c19643188e2668450344c913a7ed85014d9d27a52e4a6f29b80894d8c64259e403f00f9955217c85e4e5535f0ff84020099e35470c05239d4ddb3769922553519f08581952f2cbea2f24ddf1a68ddd069c21606948c316488c1227ce6e47048738ef85811b4c86e21c42f322782f10c9c6d246742a30c982a1133c4ce03652ff020a60d0edc3b64bf46370ee8635295ca56022514745180d915fe2a615f535b0ef8d6604b40cf03380d944dc8fe44d4f470e68f454d5e17e86785454d4c3964bb534f0e592f54ced6ee4ce95154d2c2ee4d2851e14e97954d2d78614997b50f8c1860f84f930858f920e59a354d1c39621e886e59f533f1c79dc14cec39677096814cdd2663d88bea) (ReplayFast.packedGroup 6 0x3d380ee1889b7616085b2131812a34e9d7245d9d6661b850a0f4464734e9d71188c45616dc4ae75e45af115849675e445775e84566f785ae62785b372e80827628d3a75c827e03bc0ee15145af0989a3206f9cba0209d8a16d846676483263ad88d5115c1be0989a3272e808276285b631b844e7c7a3fe45e80322fa989e6dd8582142846a23541bf82380ee6dd808275e85467629cba34e9d7245d9d6630e827e627806611a826268c85821259bde191a3da6988f661c7986e9d08f4e49983d103bd03675e40830209bde03b917a75e40ef0209bde31d9cba1fc826268c8582151890e185812a56986e205e85120368cde03b85b2115891a75340ef0209bde1609e6e0988aba0a4408372e826268c9d7a03b81be6dd8582151818216b8bc60198082627a3ba75945af2559d92753857f187925906fdd7a12b866d03bdd7a72e80ee119845e627907a6dd40ef75e9cba0989a3203b989e41e8582151890e4aa904282c861e7649d4e0c989560db84c255040ef75e826268c80ba08580e60a4828a45d9d6601a80ee75e8262039828a3189a3272e85aa02e82163be8f0e3f991c6160890e4aa90421f8861e75389560db88e606f8e822928d1d09ccc3e4d642634c3826209a858a15f826209c989e09a99a2017930e1519cba0859d8a75e917a6f7846602d85ae1b7457f1889d79098d30e76483260989ea23ca8546027857e1609356269a19628b9ef60bd8bea2cb8fee23f9336142a716356426375c9d664c389ca6279d7a0988c9612c85454c3e65e75e48cf2339ed9415c46a75e90566dd522741e92254a8c27e7b68545489d20e16051471199bde7c39d79430c326764416b05aa7627a64c17248903a305502b3fa8e391c8db421c89c993adc67a40a46773ad8675422cfee0a4484b94d95462124b6b2da80da3259dfa157853a6ed95f27204fc30e5a6913c1d36a15785665c14ebb3ae9c8e15999613aec53614e99e12d0c9ea2d04e0b63392266ec4cdf306a345048c0860488cdd35bc4aa5a34cbb7809dfa34d9d0916cc5b20db8956556484b2129c0e5444a032ff8bee265c36239e497375d855e6e9496309e86c90f6cf060f647c7631800234c98c91e0ca3202790891afc49e1b244ff0c9a82904bc3268da878203689960c980da0e783268da8782036914a04b878e3ae80d904bc0da1e087c60c9a36a013812a08c890a36c84fe499905a1e385e62ee8c968e0a4d635b812d13fccba0c9a36a03687c607f808a1e389621af84fe1798bba28091da8e047c70c9a36a1e080da25c878e1008e0a160812a45187c60364e0b1e080da0c9a36a1e384021514d830ad8b85140c04244c85023cf833e2e1414705194c5265c78e10047830c981fe4308c4e31180da382808a1e09e061908e7e36080da06586423f08d7a26599c91e0c1fe4308c4e39f8c46036915e382808a8209e064a880da19f86423608d7a1e09699430c32643081fe02280da4c38c564c7819628c8bbd4c7c31a036530f036831a8da8bea0368db28b592662e850c30c9a36a9ef47032af89a11bfcb5213990fa8ce87021bfa3365df90c23ac52b3575937e159853a65452ab499901615152837689d9e27298a949bcaae1694f634108a7d2b2d7ca5f397910c9d3920c943ff3638d9a04b43270ff896e0c9854604a80da47f896e0c985462b280d93a4ce5a3d847c77858af50c9c3fe25b80da3a48f6a427894649b83261f1526f4e495f11f1c7c6036525b32d9ef1495c54e5fe525315485665f852072fa9205469c55214e9a85259d1a6259451f1479865492da8e1479aa5490c7d648fdd6e34f9cb50ffd3920ff80da25b858a16081967a88a3246e43ff1e383fd259e6fa2599d11469e6fa154851e722496714e9c250ffc96e162858202680da0ff8e6e481934a259874a20681fe4e4a5b204991a5034c0d296d454b152a599280cf620029265152ca02157854a7304acb18a809e25b80da91e8ac948edcca76a8d3676b52271189bfd488c4b61b24ed334c9bad07fced207f51b72afa109461c4ba1b250f324c90f10aac2aa8dc4ec70c08ec544fd18655c9505441c0067b79aad43cc3124ac50c72ce94e13fdc96e9854f932418e393dcc84231a8e393adceb66ad873a6d74eb71c9872269b46d34d186d24d94d4b1e6847a4d748c74e393e2231940915fc132048857d15ad1b6162419f1da87de067876a36c834a2b3856a3ac8126025804e3ad8582313847a3524eb71a8959e1a44eb30cc858a3ef869296e456b1da834a013856a3ef8c4e96e847a02884ea352ceb21f4456b1da834a15a8eb61399f9213a819e1da8db24af804e17c861e1858d4a1f48f5b2f392b115ac76a0d28eb61da834a067a56e17c861e151809615a92653ade6121f44eb324b8bf22f38d664ac419f3b2876a387819e1f44e8f11ea5b91eecbce1ee4e5f3dc8f1a8fc4e438538e7538ce0822aca10a8654dfb19f85a52f0de32012455b1569b852e3cb8e7f547f737e930e15485426e841eb))) (q (q (ReplayFast.packedGroup 6 0x1b1424f34081bd08dc58234081be0cc822f16081824c1822300d8221089cde293342238aaa3068aa86028ae41e7a1f82e506fcab2279a67299b8586182a68d06ec0da0608e3a0e581861938156453a6721618606079415f49ca1e247c41574bb89de4be41230cc8ba2060411b249859d020c5120c09885017c08201785a5033c3263b6405f0339cba048805e0218082046a14668c411b033823672e405f04680ce72e805e76299a216282226899a31048c252627411b033906e72e4103182a7f9034c49e1b28579033c0ce16c989d033c05e762825608a9d7268c860a29a968675e405f0349d727d8805e02081be12780cd017c0d275c8102668824e033811a62780da017808204884a21a941230349f65046c0d275c81226f79f62033856e0469c4d048c1220559cba7dd80d27869d71055c0d2191412304099a20349d7201780ce339808268c811629382261159bde048989e02c8422713856e7d841230ec808e11f82c1040c0d275c80ce15e9f61034c10262780d272e8252430805e02086a616d80cd040d0c203384aa04880be034810228e8589048c0d2040858a1229a3272e9c4e1688caa01780ce33980821048c5e18f9f2612a8155040c0d272e805e033812215d99a20579bde31784aa06e9a3264682220458f663c0810106ec08e12a8ffd057c0ce020848275e412303384aa04841571949289048c0d272e8122092823666891a268c412301780821a940d343080ce034856e02086bd034c0d2713410301780ce020928e0e58101046c05e033857a203811a66840d3034989e033849e430805e03380821b2857a668823e1a940d301780ce020808e12890c203486ca6688ffe68c821e5a8811a0339fa20878f8a3c28103055800601d89fe7b69d65017c45a0208122017810268c80ce03499a208785a5017c122033822e017856e713405f0338122116810268c81ba08b989e668805e08680b20209fa21088f8a2928a4e3c29d7205789fe2b0422f116808206fd0c21b241bb02081bd048c10268c845a033808272e812206e989e02c822e415912a75e857647a8c46a1d9c4e1d29aca0ea811e7e89d2a01883c906ec45a0208109048c10268c9cba6688222123410311680ce040989e04881ba72e914616241bb033810262781221169d7a323808203390c21b2989e7dd9bde02d81ba6688bfe107859617b86027139d4e32a811a1368f823b9842a1dd877a74a874a8bb95c5107cbfa0338c466279f766f780b6668805e11a9c4e32a811a1708466107446b47b856d119c082324441f2ff8c46a1d9aca7dd9bde0e9841e1d295c604b80264c48715107dc4e74a881a70d829e13891de3ba43cb4ad8f81048c45a020812272e81bf15e86221b24123116846675e91226f7410311680ce02080ef02f808e04040d3430896215e40cf6dd80ee03380d2116812262780be06f8546124833106fc45a28e412311a84620f240d312685461609cba1fc80ce03b80825ed841e06f9bde0348122627825216940d34f48a66034837a8ae41bf10785ce126854603b81be62785fa93641bf126854672e80ce6dd81be43845fb12685ce10780ee1fc9cba15185fa753858203397b62c48a660de45fb223895617e989e048a2ba936441f173849a151858272e87f203380ee6dd8596184861a1399bde753895617e989e048a2ba10781bf3d98f4e06f441f0209cba255868e17e989e036841e1b795421309d791b7c3922a5468f036868e4a192ae3e888be3b9841d17ec2523e645cf1269cba0208df9126c49a17390c202086c106ecc5e06e45cf12680824199d790dec1320de880a0cd449b6dd859616c989e03b85fa6f7a3ee3d98f4e019808203385ee0cc81be1269d6630e83d61c7812e75e84ba459449b28c809e48740cf03b80ce6279f6612d849292f8331124d0c202085ee1b143cb72e81bb75e9f766f740cf9f180ce1919cba03b9b767dd9bde11883ca06e9c4d0f2c46203680660048f4a0f2871e98541bb12e80da75c808215c99a209186a5033c64672e80ee33980829f181ba17b84ba03386c906ec0820cc84ba1b2896e2da40ef68c80ee72e81ba627822e123c08216941bf0f49d7a45d9d6506ec0ee72e8646123808603b858204a9cba68c9b7602081ba6f780ba117906a3d98f4e06f83d25d89d6506fc0ee020862906ec48e1269d7903bc48e68c80ee62781ba15c9c4e7e88f823b981be823448b1249bdd06fc45a12281bd06ec0ee6278082430922103bc48e68c9b76020862206e80ee1b241bb15c9c4e04785ce7e88f823e29ebe3c69d7a1b783d2759917675c8a4e06e46df51e9d79188c08225b85af04b871e52f8b69123da326dd99a2151833275e862262790c2086808216b848e6f785da4a645af02c821a045859617a85e675385ae6f7462315185b34639d790b0c2c24a445af1188e5e8fb445702e85da9fb42631d28d4906fe3da6f740834c3808103bc4ba75e40830989a3272e808276281be115845a16b9bde8f68f66) (ReplayFast.packedGroup 6 0x8588dc650246471278f69190c4ea162463f0229275188c08a1b2856d185c08a53d83965ae46132de8e7517ed5a27a7436702283663e445d304d85c1173c08a1f445c30228d5916dc85a49e45b30228c961b19ce9136ca9a26b8dba9af904640789ce261925d04dc08a13692e60228d021368136501448363f8b3904dc4822ce98fe04d4483136848204d8856022849a4fe45af2158499120c08a136a6a21698b52120938e3d096c9120c08a136a6a245ba36a2d481362e78d0244384824f2a2e649d44db16b83964b7893204d85b220f85b61698aae1a28e6272c9d6e12e84d916dc3120e5a482a06838a4bb92d65da8a7116bc5ae16cc39634092f516bcdce3de813616b846a20f889225785b20228dcea18839637f86663ee90d252aa6a23dba1fa52845b324d867a1a29d4a16984c237745af20f8869168d03e408a0d5161d8aa62687ea61844e372087ee750413704d9fe61384137161839604d92f5138c4e2161c1360228d025014137022813616193e1167cdce93b4587138813704d85a63cb9e9e1618fea139458704d85860e592d646f813616186620e58ce614190ae41ca0524b745870228fa616185966218ce61699e9e24992ba2ab8f4235393fe42b8d0e41c8f2e8bd93ca3fe9cf698c45870229e9e40a84e64e3455702292e5153caae77a452b03a846904dc13613f451f0fc854513fc08a4f884e30e592e1133c08a13344db3259d6d133c65e11a449b334805d124ccd6123c866017432f26c832d122c85201744870228eda2c082de3af44830228b527a88eda27098be581446b02292ce0e59341119c08a1f744573f7888110dca0a66744236248a0a5f94087021808e151439f02299910c9c54649985810b0c08a38e424f185858107fc2c2093805d06fc08a1b4410302287d9036c08a0ec83ba040408b03681fe02240db0c980d904bcc960c640db04b87ca2da81be0e780d9078c1e274541bf10d84220c981be036443713f80da4278f6a46e894619084360c98e6e238917d10dc4fe10880da3da84361d2812d10dc4ce29044230c985ad107cb462d28c810f2c54e155805d0c5c3160179a8a1499a990e3c38e14798790e3c53a15498550c5d1a649242e749498790b0c2c255999990b0c5664c0424f73b854e6714237335805d08bd20649941e31548ac506fceba93c41bb687853a681407b01e81020c9815e29ba7e61e38b6901ec07a040815e1f28c9600f412375b9c7214a9b9d040c58209381e204085820cc822e01e8d0206e9326160833205786c2169919a06f8e6a04985161e493fe08a88ba455893e33d9409040c1e2340812216981020e48639048c582997812108bc17e09982829a89ef62cc837e0489b62a1641e33408396160864e05541bf39ea06a78c8e22423871a1dca6b27ec83c906eca1201e415f06e85820578ff604841bb599815f04b807a16091862e8410305799f2545407b0048eca01e401316081021a4801208b82360cc80da06e81be34a8e8623192e675483566b540d703591ae6af41030cc81820368e3a03687da0cc818216086c6004864e061810206f8daa81e85d232582e6107860a2759bf9040c0da1f683120cc818200481869588389035c0d669a87266d640d71ce9ab101ece7e0cc8e3239189fe08d801201e8e762dc8e7e456a23e08b833206181760608582036a546865a2fa4c180d60e3a14604082c210881e210d8692295982663598a21159845078c0da38b8e861fa869229598a1035c0da0c48c1a22a8c060e59e5e27584220b0407b6b69b8e7199d5a1159db5004c0d688f833239f8e3208da546865822e06089fe16083160368e460b0842211a807a00481e20178d8a425909a7b59ebe7e8a26e1199a39004ce466bf9afa36286964259a820048462116a7b911ac0da3919b9a6f08c9a4259bb67b586967e89b1267f8012119c6027e241e3036873a1159dd64bf8f4a7b59fa269786020788ae5108dd966f19e0a1159b010b0dc5a0b09c910c5c60634a42c36cc9a9671b9c8e4008c2a088cca23d740d73b280d5078d7261b140d707880d608b83320608582036822224a82c1088c0da160893a1a487d9078c1e20cc40d70cc80d6078c0da0608e39035c0da49d8332160823608b8eca06f84220c580da3b2804e061818206f8222078893a37d80d61088176306a78e1ea884e79f8d6a06e99162eb926e6bb43170cc804e160818206f822237d81760618c1a08b8236036837e2e0a06a3309ece1f787d206e845a1a484b6121831649b8e8626e86760ff8a326459ae267a9a7e69d8bd26a442e725e839657b89de57a422f08b9e321d49f460ce8da20cc8186160a192a168a8a34081be06080da06e82e5115d42a4004423181901108bce2a108833e0cc8ada800822d108de320cc81820368e3a38a833a245441f34081b90b9c2e60368d02193818206e85a618e8d4e2c783924298a5a54242e7169863a0e48df108dc2360cc81860f28a32079a46a0b943cb7a8a6b10b0c7c2)) (q (ReplayFast.packedGroup 6 0x189f0266e89760ea99ca66780b201a811266387ee1378f823e1801a3f7829e640a5ba6748e4e1ca8881044c57a02b98ea02c80ee085856e655811e01899ca329999e1b382123a3811264ea53a10285be42099d22fb8f8a1d08f1a65081b61e5836e66c421303b869a15e80ae63a806215b9956084938264e85c64b099b1044c0a264080266678742674a3427b38796227a7f503bc56e15e995602b98ea6728062329999e169862264e811216f80ba4208f823b980ee5fd8e8600980a264087421c999d266380ea8d0877610640ef0188a3902bc0627c0857a02b82ee03b97f50bbc2ee15e80627c080ae1b1860a673856e65599ca329862264e99ba25d8c2a39b8f8e4248d563178f823b985960448e8602d802610a87161b5998d0bbc57a0189f0202b86c618299ce15b99566728ca6188993a66e897630a8e6e3e390923558c5e3e08ee6180859620680ee5fd8e8602d802610a87761c440af09d826e670939e5fd406315e99ca135993a188806263a827618b99c234c99cd018c57a135993a188869a1c7856e65583aa672999e04782ee66387ee1378f823e18fae3f7888239399d296e99020a783ae1b987762f795ba11197f602b806200642ef15e84d664e86221a683f21c799ca667856e65597d66748e4e11599b21fa82ee17244576679f2e1ed8bfe31d844667380367e8871a3e187e211544d715b857a655999e3ae871e044869a0fc856e15e99566728ca60ec8e8242084d616e98ea67399b209d874a67586323ab81d207687de25a9f46170411308483f215b857a65599ca32983b23ad97f618187563a0908213798ea04480be49fa5cd1d5c57a15b8756655460715e821215b9956672999e3b68e6d084c57a672999e15b99567c08ad61b18e6e3e08f863eb82123f788823918e4e674a5ba2219902663829e8c7a50d084c56e15e99566728e6e3e08ee6165999e1f887ea1fb99b266382121dd860218198ea67380ba31784292b5d9ba1a6938216f98ea09d826e67089ca5fd488715b857a65599ca32997d635980261c587121e587e2667995666ca7f616e8e460bb46231b2857a667862265599ca3b799b21fa85ca3e18fde397998e3a38ad622083f23918e4e221a7f66744e8f663999e1c78e8e6748742640879a96f8bee6504e8f1c797d61e6a729397d9ca655999e66c87ea1b38e5e20688861ca87266748e8e6404e5f66787ee1c785ca3e18fde39745cb1729ae6673862e63a4ad71b2857a667862265599ca5f599d23938ede66c87ea2208fd67b585ca2b599cd3b7c5f61b14eb73a186ca15e999e18899566728eb63b6ce823aec7ee1d2998d3adc6ca15e862265599ca39b86c53a1c6c61b2857a7c099ba01a89761028bee18899560ea99ca329999e16985963a187e21fa87ee66c998e18085f61c598ea64e829a04792c53a1d99e94e99d2393840a2fb99569c98f863f788821d0872a66399421e6877664e80b603a9eed3a0cf863f7999e1c78e5f39788811d5d99e1f887ee66387565f599022be99d21d287423234e6f329999e165907642087ea63a860266c4ce3329999e0238f8e3bc8ce256b840a6748c227d54ce36678ce2397ce4e1d999d1338c71e3e18fde3e38ef2329999e338888230987ee674875a6634e3b21094562d28aa6262911e76f8aba2354e331398eb138bc0ce8da41b306c9a4937dce363fa91f537cd0ca378c7c21b148d723583965144ba71b38ba5377d2ea0e588bd36ec62a2ea4dab54a83962454d8b160827a0cc48731f8887135ad01a21a88925ba8d7a3718d5b875898a22f40d34cb93b9022c08a0344d4b0229029343c08a3f04cc3022913d32ac08a4614c9b0228f71324c08a3e44ad70228ad5062c08a06245230228521067c08a06748c702288c5053c08a0534c8f022936522dc08a22d4c8b0229331320c08a4c4494b022894931ac08a4ce48370228835210c08a2104c3b0229245221c08a2214c1b02290e52f4c08a4644bc70229261230c08a2304ba7022922d2dac08a5ad4b4b022945d2d1c08a37c4b2f02299692c7c08a55a490702289052c4c08a5aa4ae702297d918ec08a18e4ac70228e852a5c08a46c4a730228c89260c08a2604a6f0228fc522ac08a22a489b0228899299c08a3cc4a5b0228edd205c08a2054a570228ba5212c08a2124a4f022916528ec08a98a4a130229155275c08a31a49bb0229c6125ec08a74d496f0229061258c08a46a46cb02286c91aec08a1ae46c702286c51b0c08a1b0495f02296dd255c08a5b54943022967124fc08a5a9493b022950924cc08a59d491702296e123fc08a59148e702293fd235c08a56248bf02293f9224c08a501488f02293c921ac08a502485b0229505214c08a545480f02293ad1f7c08a25047db02296411f4c08a58e47cb022938d1eac08a527478f02294491dec08a55d46df02295591b4c08a56446bf022955d1a9c08a4c5469702296811a3c08a592466302296c1140cada1408575197ce661318469194c08a) (ReplayFast.packedGroup 6 0x93185426e5411f045855e3b4411763189ca77140b725c9ded022c9520db86dd019cb2e21e878d016c55621e8891014c11e017401b019801a02d80522d993ba0a08089014c066006805208c805a4bc8282045405b019801a01482321e480b601789ca0164117019801a01482321e485a6284813d016db6a14c9c41014c01a02d81164ee805a019801a02d81164ee828201485e61b04117997806502cd4a60e588fd014c052006806614b80b20a08caa2e840b3017853234c9c45014db7a2e8806600680524bc84ba293405334c805d006c13a02d822601783b200689ca1ac401b02d822601783b20cc813a5fb80660f5805208b821609d885e02c89c600684ba1ae401b04585625d397462828c2a25d859617985ea17c9b0a6d982120e9836e3288c5e06d8f163c48ee6402801a7ab8f0210a907e0bf86da374815a0a88ee108bc33216986c208685ee21740535c483d601780b60898332019822e5ce8256238805261b834108bc2260cc822e01943d708983190ecd9961589b69098c49e1ae42270ec822602d9d61089c22602d83b26f691ba098805e04e806610d999e0f5973a50483f21a8894642787bd0fcc13a02d93ba019999e0f5827668b8aba5ce805e10d88e20bb91c23b285da34a9d7d0f5c5a61b0821a17b9a2d0ecc3ae019426301982620ebc4a63254263098805d089c06611d8f22017822600784063118263712853e667422701984763c886ca0eb86ba09d82262f9845281e8c4ea0785f6652805e02d826220683d6336a6de861889a210422701984763c886ca0eb86ba09d83b210082621d98fb620683d681a83860fc85221148e1e08943f311089950f5c05e33584550ebc0b645e93b904ec13a42142d712786c9095c6a2325413b02d97e60178422626806615898323c8984a02d989201d84a631186ba1b2840616585ea17b8216028988e602981a02e81160d4836e3bf815902dc0b6019813a1b283ae02d806604e822f16986c217b939902dc06604e82d61b08a3216980b617b822e095822a68a40b702d82d628c813a169879209592f10b5c13a065413f08a88b904ec06604e809e0a09ea201a813e31089aa0b2ca2e449413f9f282322e8413b04e813e0198e7a38a82ca02a8c521c09f2226842cb0cc90160b28c420c6413f0178cd633683d60198abe28f89ee04f806a0cc413f017913240386a23da82d504ec05e3368cd631283f20f5813a0cc8426084897e008813e1c08a3d109cd322af86b104ec05e3358cda0fc83d6019915e3da84a61d68426125813a2afa7c9125d1b63ca413b403813a4058f6a1a88abe7c892123ab8821109cf6a0eb80650fcc0661918d020cc8c4a01982ca17c8d2a2ae92110b2c332017831a0b282d71ac8d3208442cb1c08c9661b80220a6c6a2142421366985626de40b71918065025cf3a0e58ac5019c3f21699102025806602683f23f440670fc85a64c282522bd83f24c285a603a80661258469019c09608483f2160878272b9b3604a930a01790b26f39cb627191fe11a9a9a02da47a13580669b38c0a3558d663d292667259f2a1f8a52d019dbce1608c3e18d9cbe317805e3289a9a72b89766cd8c2e0e897825e284d636da6ce01987521f08f4a0e59c962f8888e374877e2c840b76a69b361528b0a93087462ce80676a680b66cd8066160805e9b38f4a3d59f063c982d69e282ca9309c960a68c3e359863672f8c5e8fb842616585d61dd90a26ce44d730f9b361c7872e8889c95084c3f208485a5115d34e22443f301783f248f82ce42284d602543f30fc8abe11544d74718581115c05e0258af68ed845672d43f302583f21608abe09a805e336812a61b9266142a0ae08e43f347180950f5d3be29540970f583f24ed858a01780965ce8aba79288e2336828a04c89d623c88422e1833a46243f315188ce02543d70a580950dcc8f239e4097169809609483f2169409719f9869016c65e01685962f1405b19782824668ed628a89fe01791622e8823279c805a0258a7662697b26f69d7e6dc9ac60dca3ee30b8f663d383d61c7872e74988127b344571499c49047c11e75f441b09483f308f996506ac76606a43af12783310eac8164d8428b0a28a6216942cf0b38d3e34c9cbd0b3c2ce72c42ef4b487d90b3cd3675d423b275884108bd89608e9809084c21208b425f626822a68b422f72c825661a42130978252625411f34d9cb5044dcae2879ce103be2aa3bb40af2a6893901adea23ca406301886ca3da806a0a0827a4ee80ae03b89ca771853a71a823234c9dc903bc0623da86ca01a827a0a093ba099a5527779de6691853a3939c7290e822e17aa0b24a0836e2549e321b440af01886ca01a827a0a0939690e82321f1406b018999e01a9202454990267487422be8c8d01ac74a67280623da99ba66387621d999020b399d1018c57a15b99566728ca60189f0266e80ae63a80ee1a6806a5fd808e0a1840a6708be62818bd664e8ce2420406b15b857a65580ae63a811e)))) (q (q (q (ReplayFast.packedGroup 6 0x26808a162814e04e809a005808a04c8e7a3ef801a0a885a65ac867e08f90b60554133026808a23c81320a2414f3b2814d04ec09a0068016169808a16282a204e8fee05481fe091825a65e8d3265f4153340809a022858a04e813223c8e7a3ef8fee00682a205380161698bae37e823e963997e63e941a33d8cfa0d59eda04782ee21682261db81fa3d1413b0268016169808a298409b04e808a006838e00585a6094813a022801a0e3809a00585a608a8fd206e414f005814e57c814e00585a6022824204c8909053c08a163413b00595f1034dcea61d89ca7374017034808a005814e04e827e489819504ec2321604017034812a053808a483a3b6066801600680c2027813a16d814e91e822d053c0d2022817205380c208380d2022814e030815208cc01a47187d5083c7660dc4153022814e03080d205f81721fc827e41e840e316847e05481971f5924201741532b6808a030840e0fb87f223c83721408d420e08d923ef82fe4cda85a90f8cb20ae861e107414f03481720658372054827e053415302280d205f81720658372442932a1fc815231e88f22af82920ed81ce19791320d08a362fe820d065c0d2022858215a915e39e9e328be883609f8019054cada00d80d205f817202287f223c815245a957e006896a20d415303481720dc814f02280d205f910a7a8812f5979e262bd4123252839624140d3034808a40d82e5034c546022c0d2022812e048807a3b592f1048c0d202281220539c72777853a75b414f04b809a1f38122022828209585a64e5822a3b0412f048808a03492b20cc82560c3412302280d202d81220cc84a60c941232d9807a3b540b74ac8b664bc40a30e68841022c08a02d80a257ca3b61a8828210340a302d82d602d80a203483ae2d69ddd028c0b602286a23da85ee17a83ba19382560068abe3258d0246e89d60188e3a159a81a82c88da76a88aa0288af902dc08a02d81221a8812d048c0d202d86b202285ee169885e087822a048896e0c641231cd801902dc12a23c8e7a02d80d202285161698d7200685ee9978e02437904e9bb855e67d822a60f40b704a851602285e603486a20a0846a325a6e5022c14e04880d21b0808a0a0815202d91820254153022905a2fa86c244ca3b60269125022c6ba1b080d2022828612886b1022c6ba1b0814e034801a12781521ac827644e885e0dd851a022836e25485de1e3936e0d686f5054c1523c1414f03482324058cb617c8e2a0d086c205486b23c18286006412305386c22ae814e1b0812206586ba034823b12786b1071d1320c18a7a29f8d062cd8341065d13209982823d8412305386c2065828204889e6922a39d048c14e1b081960a091ca09991d64738122054809a015966a47981c63898e1e26c8d21048c19605386ba1b0828209e801a08e80d2048423b03484a64e2419705386ba12e803e098814f034814e1a881962ae823a32583aa75b423b2ae81de17c8a81065c14e1a8846a0b28022034827a0a0809a06585e60a6a6e5065c2ca026814e0a080d24bc414f08e82ca0e985ee99781961b285a60c684a20fa801a16d814e5fd822a63a43a706586ca0e984a60cc43a706586ca127803d0b2c23a03482ca0e986ca06592b20cc8256129830d0ead9c214d9c710e9c6a2034832605082824bc8c96018432703492b20cc8256325830f4cb80190b2c23a0ee85f217a85ee0c382ca2db8b7a27d8e924798e7a0c982c10e0c75a44243271a8829a5f583190b2c3ba17b85f217a830e2ba82c108ecab2279823a01e82ca1a88f6a2ad42cb279823a0b58079034c0d249b423b17c85ee29f40d30348aa62a6811e9208239047c9fa25540d32a288de0c980d20dc900e0e0831a09e817e006811e31282c90e0ca8a23780d20dc82fe3138a462d0a85a4528706416875a16640d30c98a8a01e849e01e8f6a1038b1603443272a288de0a6807a1298b660e0429b325986e0a642ff3ca8da245742e729783ca386999d0a8c2e64949255089c2260f2856673842570a184a21b2422f0ea886e330422765b99be1549995084c1be00641e313b858106dd8d28db9bb5056c58203084ed04fc3964b240c32bd854604f930a160812a3a5920e0568546160813e4c2916a483812a3a587f646880861fca0827a893362a680c227588d5056e6a28f2413f160854604a813e027819a0398a3218a815a31082c9056c582151865e1b888c904fc0e600681b6306815a37e8d4a04f415b06d80e6006815a19e8059056c1b6078a46a039801a04e8c1a160854604a813e3fa815a272850a1fd89222af826a2389b3a0059a1e576836e51541e3160854604a81e2084801691e42130788212039801a04e89ca2af87f5084c582151812a47fa479078caf683c81b7039801a4ca8582151812a23c8d4206d821204e89ca2bd87f60788d9e3649e2618d986e31b850a1d4891e0b0826a2af8aba7e942138658e79078c582151812a0dc41b70c9815b61b8af504fc0ce078413b9318552) (ReplayFast.packedGroup 6 0x10784562a3893637d8bae13f885612095fa36996060ef8c060ee8c865dd431331480c2160854613aa3dd07bc4e613f408f107837a02384560c481ee1f0846a0e280ce03a98a10e2c37a2708c960838aa23989d6d0c4c3d621583fd07bc7c2107810a0de408f107808e456908d023c41e08c84fe005892a0de831210986920e281ee17b843692f808e03e443711a842f32580ea161408f0238331109c41e00587f2109924e3af44271079ed21fc84862ce8b9208c84fe0ca9ed20e58a1a07f820e2c388bd108cf2e13f441f0e580121f2440f21584fd101e3de0c544032b484fd0ffd0ca13f43f308c84fd0f5c01621e84550f2c4be0ce43c700480b10b5c61a39e8d8e0ff88fa32f82d61f743c321680120bb43b732380124e043b399384fd0ebc12a8f743ab20f84fd0e9c81a13f438f20887e613f438312785890a5c30e0a5437b075a079078c1e20f79e15031c0c603e437726b8a9a3f343730c39f090d9c1d60a2429706082950d6c22e00641c3005818228f40ef07080ed0d4c9360758389085cde624b8bf210b8d661ee40ff08580fd0d0c2162b040fb08580f9081c216081410b08581090cec2161b1420b08582090c9c2161b242970a585a50a3c28e16942930a485a5060c18216943171a685a505fc17e169430f2af85a50c1caba169426b09a85a509dc27616942830a085a5099c26616942870a185a509ec27a169427f09f85a503dc0f616941df07785a5075c1d616942ff1ab85a503cc0f216942f71a885a5073c1ce16941d307485a5076c1da16941c307085a505bc16e169417b05e85a505cc172169426f09b85a50b9cb9685542d71868379020c3ba02042d30f080190b2c72272c411b0ce81190b0c53e441416714f81650a8cde6376429b4c899ad019c016019405b0058059098c016238425b35888a5095cc122f2420340e8201092c01645c42471da92bd090c0163bd4213005821106fc01606f4233005914108bc016306422b24f8396536422722383964b7413f04f86a5083d35223941ff21a83964be41cb40e8cad003c7f2003416b2198019055c9b29c641531398829053c8f66ed41370e58c91004c1560538152004816a04d8f2e1854137054839605aa38a04d891505ac1ca0048312165816a93a81fe368820e36980da265420f368a46a7b68b020b7a4823788db907fc01205a813692081ca165820e07f922a1bc8df20fd881d083cb52033a39107fc4562d481360c4a4ea0339ec27619dfa3348b6905ac012083a16e07fa48216981ca004859619a8ab292085a62ab85b208980ce05a854d089c01688083de5d696b201e8bea05d851107fc012072a48216985960e58136089a20207f42270e58d69083c13692085a60ce85960e581ff08b8869072c0120c4804e072a48216981fe04d866a08382262b38b5293a822a98ba47a97d8d720ff89860d889f22e1833a06e8cfa2aba1aa42b850508ac0120c481ca089a4ea2b3a482169813608381fe01385960e5822a91a83fe27c8e262e1833a06e822f2318b1906ec39606e422b8058c9e029a73a39e8ace0138e2a0d8833699a8c522008331089cb3a7db863d083c136115933e18f41ff04d831d072c15200481363cb8d0e0c741bb1a5884619841530548a9233f89ae8639046407a02e2ce8b5285c419737189ae977a6e28574153292839606e81ca054839218e4153169819637781ba05485a5065cdde2af8a4a16581ba34a83962b18016497806a0658c962a69de1072c1ba37780121658f4216996663cb8abe07280ce01e801696182f506ecd0207e813606e41fb1158cd621e805d06ecdde340845633f8a4a165839606e81fa1de88562a68f421698abe2a1968675d41fb0048a4a165a64e37796862a68f421698abe0608a860d699c106ecdde3d084da16941237a89455004c012048414f0e586a5048c1220b04013053801216981ba2348b1906ec1360e5886906ace2e2ce4013920859600481360e5814e58585962b1903e3ea9112506a18e24540130e58abe9a89ef604d85d22ce8b262cc897a07280164978b923ec80120608986866a1d649a8335065c0161ab818215141570e58365054cabe170414f0e5888d04bc12e9f6413b48f805d04cc25209297f504bc25209297fd041c73e779408b024808a267409b0d4873a905408b0228106119408b0228092005809a00586ae04b4107022809200589a2832a0ee2fda5f281a8ace38a810604c8d8a48680f204a8c0104ccbaaa0296561a483360cc410702489a22faa0ee041810a362850e04bd2a27a841131e8879d026c4b62ea408b314a17e06a8d6d005c09a0228112151920a0228112162854602680163138e7a59588f1044c11204a809a0058e9501fc07e0b441130228582026801639184aa86088ee1d28f6a2f48946259a62e04483162b88b3a30c9ca2702853a725409b02681320228ece04e80c2005858204a959e0278e6a4ca83c691e812d04ec132026808a39d858204a88f104cc08a151809b)) (q (ReplayFast.packedGroup 6 0x129ece91e82b60ac8a26095a3aa323825a00b9d86044c8321554033004800a2d48ace35c8ab20c38d02005803291e82ae1d78f2e044815e139880634a809606988c20829a3d044e34e07940330058ab23408a8a2618a32289a1aa20490ae057858a7c0864e1a48096353400b359800a3128db5002de96005815e00c89ea38984f60024033004815e3598ab23408016597827234780323908a428538bae2db811213988060258f7e2309dad044e7527b38036010c9be04440330058a2a15c8aca32e881239a8d827b34013010814a2ce803200484fe34084562c7a0a5010c01213f80320e5831e211880d004c14a00484562ce8b9200c9e3235c8d020e58b1e194401300c8396054803205282ea391801207e90d636c8b3a87283b5004c14a00c83960ba80123408db22ce8456872880d004c0120e587ca010814a07e803213981561159e327a5815d055c39600c81530c78876203414b05281fa00c80120e5815206a815698b977e35990d61f2415701081ba2648b528208be606a8156054814a2b381fa00c8ea226f82021bf836a99385cd080c9263aa891a8a88b4d06ec1aa00c81520d28b5206e9dba24685cd06ec1aa054814a2d4804200c804e95ba1c236b90be0c091e299b80323a881aa054814a2d48ace07e89be2d3a2a2246a64e1bf921506ac14a11584fe38480322128b9e0108b522b789fe06a8c2299a89022648c4e0178d727589b7233190f625d83a22638dca370900506ac0320528b522b381aa3218c662ffa1c25df82a68cc41ab00c85ce052815201081aa0c39ea106ac03221284fe11583962ab9d6e39883925dc86bd055c032054834a0528b52055884a7618902062cc7e32141570108b522ec830e2a2a392054814a115803200483967f881560ed83c617e87d235f89ae2d786dd055dfe200c834a01081fa3058922139a80299a41530528ade06a414b2d48d020528bb28b58155052c14a366804200c8d022d481fa7a8815610784e6054815e0c4a47a1028a320804153010814a39a8d0200c9ea205581fa38c8152061a739055c0422ac830e00c831e13f81baa198d0d054c24205489121d7414b00c8042340831e01380120e59e3291aa66a26584fe06281ba26183760cb884624c404337780320e5880e055814a01082622d481fa00c9ea27d28a8a0c1831e0ca88460c5824a13f415705280420988b5207e8032013a3167d2831e21184fe38aa5f27a88a8a0c1834e268832a00da47a13997f24b6414b09880320108b527d2831e21184fe01080120e587ca08c8149010c1561158cd2010826207e803200483960178876212938224c86fe845892231a415700c839625088b60c7845605584fe0e580325dc8941055c3960f0803209881fa24886fd010c982115826207e80320e582de01089424cf82ce0d289c29958a7224f8d7e0be84fe2488f1e0a890f9010c2de26084560988b5207e8032013839633482ce017884a13983120d38036010833e02386960d58352268a47a91a8eb20aba3de05482c60778b7a05543530d488b10d5c2622d4831207e833210185810d4cd72937434f0988b5200ca3320b8a5910c4e34e8c583310b3c2ce11542df115803200483961f683b633482cf21d805d098c0320b382623918396250936226ea2c10b3c26239180320e589ba7ef8b390a3cd02115426311580320988d020c7426333b839600c89422949361080c69209241fb00581f9075c57215e8079052c3921a941470b3805d04dc4fe139858103bc17a147400f2f98bee003408f248820100cc03204d40470779e7500cc1460b78032052808e0048396011817a1f2831607587f28aa82620a4404705182de052841e0c581d60a3403300c8022011a49203b42df051814a2a2830e0c1834e0c582de05b86410b7c1460528a8a0c383060d383161fc835258181d60e592960b78b820518a8a0c383060d381d682b84fe0238b9a16b845635083110d4c31605e80860d9434f00483961f683c60ca8d02115a4a63348ce601791be103432b0f189e200483961a380960d3819611543132cea0ae13f830e0e583122cc8bae0d4837e25e8b820eea6c2356431382b84fe0c1830e0e583ba7d2831221a832a0e58b0e23943130e5822a7dc895d0b7c956878895d098c05603c8101052c01605283d6098805d052c30e17441470de814a00582624678146115414b0de808e0e58aae0e28d720b786ee107831222f888e07f901a052898a37589d2083a84e13f8b122b9832a3858e8a445a0463f282be0d58ba61ff43130e28d720b78e7243a8b3a0ee84fd0b7c38a35ca46a0de8b5261c82de268808e00483961f283121a481010e2c37a02380120e587ca22f888e0e2901a7a88342270a84e07fa24a13f438b0e580121f289d241788e641489c2a138faa0e243bb63f84550e2cae607f437b02380120e5837a34087ca07f823213f8b1289f437b0e585d22ac88e60de808e2ab84560e580ce06a897a2eea2422cc90ce85e81fd0dec5d2) (ReplayFast.packedGroup 6 0xc083420ce87c226d811a07c82f9046c2fa13c8d0a0468ded0c0c06a26881260cc82de115804220f84fe13c88622678ace3128c222fd9f0a0bc830609d8f5233782a23938cd228888410a8d9ca6ea82a269441272678ace0bc82de0a0a3de04980422d4845620f84fe38d80ce2ee42fb0e6813d0bcc2de1158a8a01a92360bc8c4231285461608142027812a267a3de2b3830609f9e4a1979e6e0be883e25484fe20292390becb5222f8cd2105a17240c42f3268809e15142df1158a8a01a89860b7830e0c182f2268809e151864e3778cd2603a6350bcc06a310805e334811e0ba83160da82ee33f9d7d0bac546160805209f9e6e19742df11582de0178cd237742df01a8a3248d83320b7833a17b810a4e642df01a92361a48ab202ac20e3d081a501acc5202a82ca7c082de01a89a228c830e0ba80421a2849e659841a087986a68580be03f42eb115863e21880410b8dd6e72d8d3a75f42df0029ed90b3d1e213f42cb0f782b302a8c5201282b1096c456406825a2e342c762287ee61842c373f9cb63939d050adc68603a99a90acc9a664ba5be61c42af0c080cd0aae53e11542a724684fd062ce1e3b2818901fc36e25486a5004c01201f42a3004a41502bc01202b429700482c1059c012059427300484cd098c0124e8425b0048c39095c01254842530048b45092c0123a642430048a6d08dc0122f642330048a65085c0122964203004976907ec01263841f70048889079c01225841d7004887d001c01200141bb004949506ac01254941a700492d5058c01254c415f00494a9055c01250f414b13e84fd04cc1320e9403f17b803e1a441330c887ea1f99c39044c3e60ce404b2d489a500dc45606f8235002c00a00b804a04180369f3804a00b833a1278012002804e28fa16a00d802e3238112597a6f22ab9b9e75b873a6ba4113004800a0138a4628fa16a31289ea00b8c8e4d68aae327867500dcc9612e8c9612b801232580160f8802e0128106323800a15181762ab91365e382ca72c9b4230f8d6600d873a3218db63198af26a74107004868a19a87a9012c01601286923258012002804a0138a3e32380161a4a16a35c8e024338faa2919f0201e84e613f85f282da7ca20c893a44b8d02214404f00581d5012c01200b8c8e002804e0128e7a8be81120cb89963148c422ab9b9e0418139044c0120028e7a39c8e263819e3213f802e3238132044813904cd81e051811320c8151012c46600480160f88d7200b8c8e002804e012a2fa28d89e627a89ee0448c3e38090ce3ea813212b807a13984fe051883224e839e44b8852085819e9d4867504ccd02607411328d89e635c88ca33980cb004a7ce380868a43390de1688939012c01200583e235c802e002804e2618c4a60d804a2328ce603289a63639562153885239a83767f0893a38581f613f40cb002802e1a2a7cd012c0123128016323800a12b807a13984fe7a6804220c8145010c012155402f00281c285a801606084660bf82968608545002c30e004804a35c8c8e002846a00b80122ac8d021a180161fe8daa24e80ca0bc81ed002c00a2ac8e763888b72012802e8da8041002c04a005800a0bf8d721938692032cd022ac809660e8505002c01201281121518c8e002813221380160f8817635c8a8a0138ab22eb8e0243790220328c3e17380122f3814a13180e680e935224e414b1ec882d032c012012800a044854600583e205d8ab204c923691e965e2eb8c8e213804e36d8c8635785ce2f38b4e20b80ca1314133012811215180160f88a2a39aa7569ce8b85044c30e012a18200b801615d856e12b810f04ca7d1012c0120128e7a3819e3213f8e72002830e2ac8c96323846a05480ea1a188326268a3a052404b0048e7a3819e3213f8e7200280160c38ab232381521a288320bc8daa3d094b21a481567309c961cc9b3500bc012002801601e802e043a16a058804a0f98112269a18615e8c8e055ce7a3818e722ac81521a284ae052415300488521e28939012c07a043a16a39e8e2678c84fe39c800a0059f0229081822ac8049052dcb6741872a727410f119801201e8c4e00b800a013811260da2ea59783623408ab23218d1e323814a0d7957e01482aa12aa3d204382521c99c9d043d8220949aa100bcb5201e802e0438a320e09f01052c38201e402f01e831294e802e2bf8a320e0411300581820bf858900bc3129ce82e20a9807a94e8ace0e0800a0139f4613f807a3138d02095957e096802e1389d85012c012323807a058801611a840a9d79f021a18be62908d1e15e805220c8b467299c21010e23e184915a0058db65978c3e8eb8a42797857232e403701382b22f3a341002c0120138ab20028a0278c8e7a2f08e7e1c5a62e2eb8026323803686189a63ca8c4200c40371c582b200d870e5d784fe2f0804a2f98041012c0123238016013899600b8dea2d38c7200c857a044805100cda727609af61ce9bb1002c012340804e0028ace2d48d9a00c84fe))) (q (q (ReplayFast.packedGroup 6 0x761403b042810612d9d0900ac03a00a80fd01cc016016c4563358492016805d011ccd6122401b139801900bc54616283de08c401b02389228c440070c380e202d801a01189fe29180fa05a86ba010807239181c200ba16a031871e35c87e238090ce3ea80b26709d6e0018fe222040b32a680b234090ee36a407301180b603880fa006816a01086ba02b89fe11580722a6820d01cddde6709d6e6e78cca001886201c83d905ac2fe0058456335805e21988e62a6823903ec0e202d801a32582fe12984be00586b21158a9a05a88e503dd84e13f40e300696b102dc01a011858a03e821502bc06a291406713d84fd006c01a060801611580460198cd603d9ced019c182005845605f8066468835a05a81e602b85c22ed8bbe279a6720748e9e25aa881019c1820058456335801a038829212381b27a8a3c9006c0e20608016115817205f8046099827a006835a05a81e6337806602d80ae2798b8902dc7ca02da6f6239803206b40b74a980b506ce08202b40e3060817205f8046038826609e801a005845605a835a0798cde01987ca1ae8cd61278ba23cf81c623980ae06c40e3011818203d80e272d40f719e86561f240e306080161158cd601188661f2865673f40470978276084801603882e203d804634680cd03ddcb62a1867a23940e308482760b1846a005845621981e606f822e01180ce38d892290f80e2303817e0fa9989038c92238da43e03da5fa07384320fb87660389e1d03dc0f203d8c0d0b1c0161158cd619c9cfd09dc3160058456335805e0c580161158866016404700584560848bb27619dea2ca88662a6804623942130978c960bd903603084c2084425f0608316085c216291424f030803503ed13228f40c700581c201aa5860cc40bb43680fd000c1aa0c58692093800202e802201a8aae07a89a6310846a9b980bf02f80f902ec0c600081aa1a4831600880ba19285723259a4608799c102ec1aa1a48c9606a85ea000802203181aa1a485967789bf26919c7231780ba7e88f823b9842a1dd8101031c1aa2ab8315000c1aa0c58aae06a824e1a48316031802200081aa1a4852a0c5424f06a806a027824e1798331093c24e06a8692325424f06a86920c5802201a846a0248aae9b94233139884906ac02206a81ea847821701a854507ac0227a841ab31088c9049c5fe093409b20f849901ec83e01bd1be13f40331f28cfe239402301a803200892360228d0202887f215185820c1817a0dca35e05b82ea035865e78c913681a9e6e183929648e895208c86a5008c0322a2806a2618d02008809a0c5869211a80ea276902243780d639f8e7a2eb8b72049899e01e8ab201b80fa4368dbe37f4127026869200c80220358e7e3258e7a3888bae78c84fe85a846a2a289860c580ea276901e42b864e3408d4e339806a61c81260228342268989a60f98ce2fd873e18f82da07a84ea46582c5049c6920c5807a2ac810a01b40d7312a1922688da2002409b0088032340864e2a2898602681262ac80d5049c032340899e2d48236141883a42b409b0088032340806a0c383060bf82820a183722688d2a025846a0cc9bfa2f98bea312844e78ca4b5008c032340806a02780a6008830e0c182fe0c5827634a80963258dde75f9df269599ce6eb9af23338099008c06a02783320248032340864e2a289860088ab201b80d7025850642e902627389ae083406f17985ea1a485f211a8c966fe855a29d80272548251008c06a0278332029803200885e617a85ee1a4846a03a80262668b0211940270298092027806a310855a60898125fd806e614402301a809e0cc802200c80262fa8c4a78c8511009c33a0d0806a02783320298092009802a0088032340864e2a289862668ace2c0a62e35c8d8e86a911a42b8506339812639a80d623e89b212e843a17340d718f8ace13f851208587162fe9f7e0358c8621a82d620c825d049e2d64568335028c546160809e0eb40331158a8a26182de0bc80320c38ab20498e4e028846a03a9e85028c2de11589860bc803228c830e2ac806a0cc81263948e4e1938a8a1a4898686a9eba41190ae3538ce602580a220f84fe13c84f699382fa06a839a235899202042fb26b8f4287a8dce06e41f302f8205049c64e2a28d5242e902627680ea046c46a1a480a9028c7ca2a788e500cc2f219382de1158a8a01a8986046809e02980320c182763778cd22e58d5242a902e3db8a0e3fc89e235c88e698b8862266970a30882a100cc11a02782f219382de1158a8a01a898600c846a0ce80ea276901e42b8d52334833222f84e60ea4033046809e0bc82de2a2806a00c83323128d721a480221938456261a1aa446903242b90fe35485063fc8e4a33988be0bb834620f941a13f84f602080a100cc2f204680a61938a8a01aa62e5c2812600c863d049c4561f08dde334958293b8dce431411b0bc82de115806a268899e2f98bee2fd8c4a2b38b5261c81260cc8042218883e18f84fe0b684f21398056) (ReplayFast.packedGroup 6 0x53401335c801205c804f11a868604c4013860824611981021c787521dd80e635c845611a8e0243490de3db8f762d4804e00480ce2eb817e060ccd27a340136be9bb67619d4277e9dce400829e3328cd20048f4a01c950e903417f01c868211c841243c958e0474173860817215182862ed417309f8bb504cc45604f8e023348aaa80d411717985f604c40d30349dea34f8115058c5aa694413f01b807102bcea6033409f02780ad03ec15e33e8161028c1569b48b4901bc176028868a0e6807a04f842208980fa1158cd235490a63e58faa3e781fe05c80be01b817e06984ca33981a217840fb10882260fc80fa06981fe228a02105dcaaa01e40a31a2a06201e81fe5d5828d005c0161248455000c002028416700089a1022c002022415b0008229054c0020bb41470008c99047c002210410b00091f903ac00209540db00096e9035c0022a540cb0008f3502bc0020664093000941101ec0023774077000811d01cc00222f404f000a21900fc08603f402b000809e26789a2312a62d009dcda2569d5d003dd3e1f99da9000c00e00085d20008006115400b7469cc63939d15001c0429fa813d000c00e0018016002802601380ae28f8a460cca16a3128d9200a863600084ba0ce402b00380260138a3e85a89ee82d8a4600580ae0018aae035801e02499c262c821a03a9a4611a803e081402700a8006005800e39e800a01ca2fa0b28026232812604e871e3918aae9f39de68859dde6e7868a30981f500ac02a00380722328ce600980da002800635c8c1e34580c900ac026002801600389ea00a815901cc026036800a005807231880760788c1d01dc0da0038e7a2c1899501ccc960038016002924e06a8a3685a807a051871e39180061168aae6e480721a281f66e98d366e840730039b92002871e0058e4627f81ae73b9cf26d08ca23d783d1009c016003800a493871e3918006041802601c8bfa318814601d807a21c88823f69ebe042845a2ab9cee0f39b41042cc96009407b0f7992d01dc016003821605d800a44d8e7a0b2a2f901cc026005800e0858176036807244d8c4626540730098076321402b0b28a35009c00e00181069f3400f01e8006003833a01e8006042802a11a400f003807201e846a009804e15c800603a810a32598d20408166033892e161407b0038072061800605484562ac807a01086921fc868a060a7ea581813d054cab2062800a01c8006340810610080061a2886a385815106bdce26cf9ce60f38c2e088418b2ac8d02060c1fe277820d006c01a13f417f2cf84fd05ccdf613f416b19684fd059cc8a13f412f32084fd046c1ca13f411390f84fd043d23213f40ff39684fd03eca1613f40e334b84fd031c7e221240bf7a784fd02ec6fa13f40b786c84fd02cc96a13f40ab7f884fd025ce3613f408f20184fd021c6ea13f407f218883e100863d009c02600ac45a0ad8005009c45a0428005003c07200980228539ffe00a808e0038006021807e02a8e7a02540ab0018072009802a008a14e7ff808e003808601f8076025c0ce2ac91be082400f001809617b84e600385460028c462128051025c58a0cc86921808c460fe846a20980ea13f80be161408f2f98a6a0da8ffa1828589021cbea9dc858a044833101fc0260218c3e01c807e0f9800615184b6675823e6344087009807201f83e615186920088e421158006315829a0f2823e4c6407f01c8022390845600a8026001807e3118c4e00e407f151833217b833901dcd9e002402b01c8ab200a8546001811a01c802a0cc85460089ffe001845a0ce85ea0e18c9600a83321518006116833a17a8076087999e01f99b101dc00611680ea042981100ac072008802600189fe0f98c4601d856e0ce8596018821e6909a5200a9a0d01dc07200983f600284560f9846a3138c4600186860b0403b94f9d8500ac0760594027009802a2ac8072001803a01e8692106810e0218d021158c8634484fe20f8041021c0060a291d2607812e09489525fa861a162407b2ac80aa001403b009802a2ac80722a2800600e808606284563218c6202384ba041828a04b986a082807a00c408f1a48d120a284fe068808e23989ae80e90222d590de18f87c2814888d023c68a20f9869021cab201c80866078d2a1a491d1021c00601c8ab20218692098812d021c10602584ba61f403b009802a2ac8072001803a5fd810e634821e1a48bae604820a398808608098c9021c20a5bf90123a998aa365824208184f27a7403b00a80262ac8072001810e1a4809634a98c9009c02a2ac800611a80ea00e8d0232597f600984d100ec00600a8039009c46a03a989a9ba833a180860a62a8026632403b11a80ea325a7129ba97f608780ce0ce9812040860218285ee993842e13f402b01c802286f8ab2001810a023802a0028d020f785461a481f20258d2a695821e673402b001810a023802a01c802229089ea2db803a2eb82ae02e84b6021408f12c84be151403b042803a1a4802e)) (q (ReplayFast.packedGroup 6 0x115801a412800a2a98592028401b5638041004c06e010400f2a98079002c1da0028b7e0c1a68e2ed400b0c181da69e8bb5001ce46000c0069978001001c05a001800a07aa469002c4560028cd201e400b003806e01680021158006017883e0048582014800a033929e7839e0a35e80f9002c05a115805e20f806e0148006006801e002401b115805e20f8582016806e0148002006857e0078952733401b0168456017883e01b8052000886218f80ee6d880060068c220079d127389d0e6d28d7635e89760e892fe0578f4a33c8cea2f8401f1998152560815d006c456017883e0ec8096218863e001805a1608066151812a01b80521fc80823b1808e1dc82be006866606ea256057401b7448d7a006401340d8001003c05a000845600180723348b96017800e18f80c635f9e0e7448e0203390d240b9e4e3db8e562d880124068aee1ce9bbe31184ae19b91ea05a8271004e46a261806a0648545003c00e1c7845601c8cd20178b960168006406824a0968e024349e4e3db8aee04c8e560758e0e3f69ebe3eb92fe94b9bbe1d29d45003c05a01340031158006004898600e800200d8016011825a033a62e2d480961d8810a0c6400300080121158006008802e00a80061158012008802e00e813a23282c234f80ce3ab9e8e76a894e01c400300484560ac800200d80c21ae80462e8831a052809d000c0120ac846a1158006008800223282c21a0827201c81263349bf61179ba9000c0120088456000831600c805e0ac846a001803a6ea9df65f28c361cf863e01598c61189bf6007879a1e9800e00f401f111a5a2112801e2f98049015c26e09e82a100fc0220018086033877202583b20a980a6043869e044803e03d811a3d6a3ce79b403300c84560018cd234c8072054803a0159d829f2818e03a8eae7528d7e228889622b863e05680e20474057001845600482b2015803a3348072000846a393886277f863e02b8062382a406a0787ae23a80de79f9c3d018c26e09e9a5a07e99d1015db723939bb100cc456001802d000c2b204f81760008cd20c98022777402f75b870a7794013001802e004845600b807233480062b7824a2629dd100bc00600c802e1158d7a015806e12482fe7609d0601f86660544057560845500bc032001802e3158456124806e11a868235e8e0200e9d827419df643780ce218883e0c58cd2413863e035815202e9e2a01d83061ad9de634c9dfd014c31604d4033001802e1158032014a46a0248cd2017886218f87721158092026812d014c00691a802e01b845612482fe1608006024809a07b815e19982c100cc0061158032218883e18f874e91a82aa03382ce38f403311580060178cd291a809100bc456001802e00c876218f8d862189d8100cc06e115800600c846a1a0849235e87be77d878620f8cd215b80620a59c7d00cc4920f7863e21887bd00bc456124800600b83de18f886235f9d8100bc456124846a1a082c200e856e033a46a024809a02f8e3d00ac1760bf401b5639455004e46a406400735c80061158e02434801200684ae151814200a813e2aa8cd20b9402b004800600684ae093854630f817a321816658da7f2870401b3258005004e65e001c0aa004845600b800618f80360bf817a00a826a00883060158cba01480ce0318862006807200ca4a6239405795ba1c202d8db100ac13a218818201c400700b80aa115876600480ca0bf875235c858200a827e19783060139e6e0368e0232e90d20338f6e04c82ce001402b1d9801202a845600b87c203282fe232890e1fc817a05b87521da8d7200aa7f2380963603690d23db81321008d22349809603480f201580b20ae81122cc9e41034c8ca19780d28098eae03fa3cd032c0160308cd601c82827a3402f02a801200b8766151831a0bf402f11580aa0048db2870a56e18f80360bf854601a802e218813a014830602de47a349819e347402f00480aa00d82fe1518c4e86e806a11e9632860a56e162a1c236c845601c8cd201780c600b87ca02d8cba7459c060348ffa05840b72b380aa03380e634980ca02d40e70c19e8d02ac01235c80aa115813e33480e600d805e040802e0419cfd040c13e3348aaa193a031039c06e115813e3348aaa1d987c2151888e193859d02ac14235c845604f8aaa33482e6822404f07aa7f1004cd72115846a38090d23db801211981021d987520138b5203680e61e9813203d80aa56980ce7619e0232e811608d413305ca30902ac0aa0ec80f600f8bae79b812675a40e7115814e29d91da03381720a9404f004846a11581021198766039875235c8e02437904e4348f6e04c80ce0138a7639990f219381720ec8ce6351814505cce1220f807233486a9013c01211a810211987661d480e604c80ce1da8d7238090de3dd804e10487ae1e98172189817e049a61215188ca03080ee2e0826a0c2843d05fc64e11b82d20c541732dc8b765ec97a20e397bd04cdd865f481b605387ae0458625039c7b237980ce) (ReplayFast.packedGroup 2 0x48006000800e00581fe098820e0028195005cd0200040070c18005002c9e201e4007010806e001804201e8aa60078016115801a0a4808a009898a0028121007c01a00581da0778156001804201e8aa619984569e99cfa3b28b49005c00601e804200582fe11a8316))))) (ReplayFast.packedGroup 0 0x0))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z676:=zu 13 0 [12,9,5] (by decide)
  have Z679:=zu 13 0 [12,5,29] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z685:=zu 13 0 [15,5,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z729:=zu 14 0 [15,10,6] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z761:=zu 14 1 [12,10,6] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z779:=zu 15 0 [14,13,7] (by decide)
  have Z780:=zu 15 0 [14,13,31] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z791:=zu 15 0 [13,7,31] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z898:=zu 17 0 [19,25,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z928:=zu 17 1 [21,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1011:=zl 19 0 [18,17,23,27,51] (by decide)
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1121:=zl 21 0 [23,17,29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1270:=zu 24 0 [26,8,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1374:=zu 26 0 [24,18,10] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1450:=zu 27 1 [25,31,19] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1529:=zu 29 0 [28,13,61] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1535:=zu 29 0 [31,13,61] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1539:=zu 29 0 [21,13,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1596:=zl 30 0 [31,28,22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1789:=zu 34 0 [35,38,42] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1968:=zl 37 0 [36,33,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2736:=zu 53 0 [52,55,61] (by decide)
  have Z2745:=zu 53 0 [55,49,61] (by decide)
  have Z2746:=zu 53 0 [55,49,37] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2791:=zu 54 0 [55,52,22] (by decide)
  have Z2793:=zu 54 0 [55,50,38] (by decide)
  have Z2794:=zu 54 0 [55,50,22] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2862:=zl 55 0 [54,53,51,63,23] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2947:=zu 57 0 [56,59,61] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2982:=zu 57 1 [56,41,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  intro h12 h16 h36 h56 h60 h64 h76 h78 h92 h94 h110 h112 h118 h120 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u100 := (R u36 (m.sepC 35 (by decide)) 36)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u44 := (R u60 (R u43 (R u36 (zu 43 0 [42,35,59] (by decide)) 36) 43) 60)
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u111 := (R u112 (R u109 (R u107 (zu 46 1 [47,44,42] (by decide)) 107) 109) 112)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u52 := (R u60 (R u56 (R u36 (zu 51 0 [55,59,35] (by decide)) 36) 56) 60)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s30296 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(m.conC 11 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z931,(R (R (zp true [11,31,41] [] 0 0 (by decide)) u12 12) u76 76),Z931,Z931⟩,⟨Z1490,(R (zp false [3,5,63] [] 0 0 (by decide)) u64 64),Z1490,Z1490⟩,⟨bk113.1.1.2.1.2.1,(R (R (zp false [18,51,63] [] 0 0 (by decide)) u52 52) u64 64),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨(R Z190 u100 100),(zb 61 3 (by decide)),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1089,(R (zp true [13,28,62] [] 0 0 (by decide)) u78 78),Z1089,Z1089⟩,⟨Z1605,(R (zp false [5,9,51] [] 0 0 (by decide)) u52 52),Z1605,Z1605⟩,⟨Z2807,(R (zp false [23,51,54] [] 0 0 (by decide)) u52 52),Z2807,Z2807⟩⟩,⟨⟨Z348,(zp true [31,61] [16] 1 0 (by decide)),Z348,Z348⟩,⟨Z1182,(zp true [21,25,37] [] 0 0 (by decide)),Z1182,Z1182⟩,⟨Z1949,(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),Z1949,Z1949⟩,⟨(R (R u60 (R (R (R Z3078 u28 28) u44 44) u52 52) 60) u64 64),(R (R (zp false [51,54,63] [] 0 0 (by decide)) u52 52) u64 64),(R (R u60 (R (R (R Z3078 u28 28) u44 44) u52 52) 60) u64 64),(R (R u60 (R (R (R Z3078 u28 28) u44 44) u52 52) 60) u64 64)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (zp true [11,14,21] [] 0 0 (by decide)) u12 12) u76 76),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1293,(zp false [5,9] [40] 1 0 (by decide)),Z1293,Z1293⟩,⟨(R Z2204 u110 110),(R (zp false [9,54,63] [] 0 0 (by decide)) u64 64),(R Z2204 u110 110),(R Z2204 u110 110)⟩,(zb 5 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zb 38 1 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z980,(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),Z980,Z980⟩,⟨Z1524,(R (zp false [3,17,53] [] 0 0 (by decide)) u118 118),Z1524,Z1524⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z247,(zp true [7,31] [16] 1 0 (by decide)),Z247,Z247⟩,⟨Z1106,(zp true [14,19,31] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨Z1622,(zp false [5,20,24] [] 0 0 (by decide)),Z1622,Z1622⟩,⟨(R (R u56 (R Z2861 u52 52) 56) u64 64),(R (R (zp false [24,51,63] [] 0 0 (by decide)) u52 52) u64 64),(R (R u56 (R Z2861 u52 52) 56) u64 64),(R (R u56 (R Z2861 u52 52) 56) u64 64)⟩⟩,⟨⟨Z365,(R (R (zp true [7,11,31] [] 0 0 (by decide)) u12 12) u76 76),Z365,Z365⟩,⟨Z1198,(zp true [22,31,37] [] 0 0 (by decide)),Z1198,Z1198⟩,⟨(R (R Z1994 u110 110) u118 118),(R (zp false [6,33,51] [] 0 0 (by decide)) u52 52),(R (R Z1994 u110 110) u118 118),(R (R Z1994 u110 110) u118 118)⟩,(zl 60 1 [61,62,56,52,28] (by decide))⟩,⟨⟨bk109.1.1.1.2.2.1,(R (R (zp true [11,19,31] [] 0 0 (by decide)) u12 12) u76 76),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1326,(zp false [17,24] [40] 1 0 (by decide)),Z1326,Z1326⟩,⟨bk107.1.2.1.2.2.2,(zp false [17,23,39] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(zb 14 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(m.conC 4 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1019,(R (zp true [13,21,37] [] 0 0 (by decide)) u78 78),Z1019,Z1019⟩,⟨Z1541,(R (zp false [3,23,63] [] 0 0 (by decide)) u64 64),Z1541,Z1541⟩,⟨Z2626,(R (R (zp false [20,51,63] [] 0 0 (by decide)) u52 52) u64 64),Z2626,Z2626⟩⟩,⟨⟨Z289,(R (R (zp true [11,41] [32] 0 1 (by decide)) u12 12) u76 76),Z289,Z289⟩,⟨(R (R Z1143 u94 94) u118 118),(zp true [14,28,62] [] 0 0 (by decide)),(R (R Z1143 u94 94) u118 118),(R (R Z1143 u94 94) u118 118)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [5,23,57] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨(R u60 Z2962 60),(R (R (zp false [29,51,57] [] 0 0 (by decide)) u52 52) u94 94),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z395,(zp true [7,14,28] [] 0 0 (by decide)),Z395,Z395⟩,⟨(R u56 Z1219 56),(zp true [25,31,62] [] 0 0 (by decide)),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R Z2047 u111 111),(R (zp false [9,18,63] [] 0 0 (by decide)) u64 64),(R Z2047 u111 111),(R Z2047 u111 111)⟩,(m.sepC 62 (by decide))⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R (R (zp true [11,22,25] [] 0 0 (by decide)) u12 12) u76 76),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R Z1381 u28 28),(R (zp false [23,29] [40] 0 0 (by decide)) u94 94),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨bk109.2.1.2.1.1,(R (R (zp false [17,29,63] [] 0 0 (by decide)) u64 64) u94 94),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zb 20 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 57 3 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R u92 Z1035 92),(R (zp true [13,25,38] [] 0 0 (by decide)) u78 78),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1585,(R (zp false [3,39,63] [] 0 0 (by decide)) u64 64),Z1585,Z1585⟩,⟨(R Z2731 u118 118),(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨Z328,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),Z328,Z328⟩,⟨Z1161,(zp true [19,25,28] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨(R u36 Z1838 36),(R (zp false [5,39,51] [] 0 0 (by decide)) u52 52),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u60 bk43.2.2.2.2.1.1 60),(R (zp false [33,39,53] [] 0 0 (by decide)) u118 118),(R u60 bk43.2.2.2.2.1.1 60),(R u60 bk43.2.2.2.2.1.1 60)⟩⟩,⟨⟨Z466,(zp true [7,31,61] [] 0 0 (by decide)),Z466,Z466⟩,⟨(R Z1251 u120 120),(zp true [28,31,62] [] 0 0 (by decide)),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R (R Z2098 u100 100) u120 120),(R (zp false [9,29,39] [] 0 0 (by decide)) u94 94),(R (R Z2098 u100 100) u120 120),(R (R Z2098 u100 100) u120 120)⟩,(R (zl 62 1 [63,58,54,46,30] (by decide)) u111 111)⟩,⟨⟨Z883,(R (R (zp true [11,25,62] [] 0 0 (by decide)) u12 12) u76 76),Z883,Z883⟩,⟨(R u92 Z1441 92),(R (zp false [33,53] [40] 1 0 (by decide)) u118 118),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u112 (R (R Z2486 u80 80) u111 111) 112),(R (R (zp false [17,53,63] [] 0 0 (by decide)) u64 64) u118 118),(R u112 (R (R Z2486 u80 80) u111 111) 112),(R u112 (R (R Z2486 u80 80) u111 111) 112)⟩,(zb 26 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 33 4 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z936,(R (R (zp true [11,37,41] [] 0 0 (by decide)) u12 12) u76 76),Z936,Z936⟩,⟨Z1509,(R (zp false [3,6,51] [] 0 0 (by decide)) u52 52),Z1509,Z1509⟩,⟨bk113.1.1.2.2.2.1,(zp false [20,23,30] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨Z194,(m.conC 6 (by decide)),Z194,Z194⟩,⟨Z1094,(R (zp true [13,31,61] [] 0 0 (by decide)) u78 78),Z1094,Z1094⟩,⟨Z1609,(zp false [5,17,23] [] 0 0 (by decide)),Z1609,Z1609⟩,⟨Z2831,(R (zp false [23,53,57] [] 0 0 (by decide)) u118 118),Z2831,Z2831⟩⟩,⟨⟨Z352,(zp true [37,41] [32] 0 1 (by decide)),Z352,Z352⟩,⟨Z1186,(zp true [21,25,62] [] 0 0 (by decide)),Z1186,Z1186⟩,⟨Z1965,(R (zp false [6,20,53] [] 0 0 (by decide)) u118 118),Z1965,Z1965⟩,⟨bk45.2.2.2.1.1,(R (zp false [54,57,63] [] 0 0 (by decide)) u64 64),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (zp true [11,14,28] [] 0 0 (by decide)) u12 12) u76 76),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1304,(R (zp false [5,29] [40] 1 0 (by decide)) u94 94),Z1304,Z1304⟩,⟨bk43.1.2.2.1.2.2,(R (zp false [17,18,63] [] 0 0 (by decide)) u64 64),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,(zb 6 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 41 0 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z986,(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),Z986,Z986⟩,⟨Z1528,(R (zp false [3,18,51] [] 0 0 (by decide)) u52 52),Z1528,Z1528⟩,⟨bk113.1.2.1.2.1,(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z267,(R (R (R (zp true [11,13] [32] 0 1 (by decide)) u12 12) u76 76) u78 78),Z267,Z267⟩,⟨Z1110,(zp true [14,19,62] [] 0 0 (by decide)),Z1110,Z1110⟩,⟨(R u16 Z1628 16),(zp false [5,20,39] [] 0 0 (by decide)),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R (R u56 (R Z2866 u52 52) 56) u64 64),(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),(R (R u56 (R Z2866 u52 52) 56) u64 64),(R (R u56 (R Z2866 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u16 Z370 16),(R (R (zp true [7,11,61] [] 0 0 (by decide)) u12 12) u76 76),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1204,(zp true [22,41,61] [] 0 0 (by decide)),Z1204,Z1204⟩,⟨Z2017,(R (R (zp false [6,51,53] [] 0 0 (by decide)) u52 52) u118 118),Z2017,Z2017⟩,(zu 61 0 [53,45,29] (by decide))⟩,⟨⟨(R u16 Z682 16),(R (R (zp true [11,19,61] [] 0 0 (by decide)) u12 12) u76 76),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u92 Z1337 92),(R (zp false [17,53] [40] 1 0 (by decide)) u118 118),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u112 bk107.2.1.2.1.2.2 112),(R (zp false [17,23,63] [] 0 0 (by decide)) u64 64),(R u112 bk107.2.1.2.1.2.2 112),(R u112 bk107.2.1.2.1.2.2 112)⟩,(zb 17 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 48 5 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R u92 Z1023 92),(R (zp true [13,22,25] [] 0 0 (by decide)) u78 78),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1573,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),Z1573,Z1573⟩,⟨(R (R Z2678 u100 100) u124 124),(R (zp false [20,54,63] [] 0 0 (by decide)) u64 64),(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨Z296,(R (zp true [13,14] [16] 1 0 (by decide)) u78 78),Z296,Z296⟩,⟨(R (R Z1147 u94 94) u118 118),(zp true [14,31,61] [] 0 0 (by decide)),(R (R Z1147 u94 94) u118 118),(R (R Z1147 u94 94) u118 118)⟩,⟨Z1774,(R (zp false [5,29,30] [] 0 0 (by decide)) u94 94),Z1774,Z1774⟩,⟨Z2979,(R (R (R (zp false [29,53,63] [] 0 0 (by decide)) u64 64) u94 94) u118 118),Z2979,Z2979⟩⟩,⟨⟨(R Z404 u80 80),(zp true [7,19,38] [] 0 0 (by decide)),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1228,(zp true [25,41,61] [] 0 0 (by decide)),Z1228,Z1228⟩,⟨(R u56 Z2052 56),(zp false [9,20,54] [] 0 0 (by decide)),(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R (zl 62 0 [63,58,54,46,30] (by decide)) u64 64)⟩,⟨⟨(R u16 Z779 16),(R (R (zp true [11,22,37] [] 0 0 (by decide)) u12 12) u76 76),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R Z1385 u28 28),(R (zp false [23,51] [40] 1 0 (by decide)) u52 52),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨bk45.2.1.2.1.2.2,(zp false [17,33,39] [] 0 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,(zb 21 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 59 1 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1063,(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),Z1063,Z1063⟩,⟨Z1590,(R (R (zp false [3,51,63] [] 0 0 (by decide)) u52 52) u64 64),Z1590,Z1590⟩,⟨(R u56 Z2748 56),(zp false [23,30,54] [] 0 0 (by decide)),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z333,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),Z333,Z333⟩,⟨Z1165,(zp true [19,26,38] [] 0 0 (by decide)),Z1165,Z1165⟩,⟨(R (R u36 Z1859 36) u44 44),(R (zp false [5,51,57] [] 0 0 (by decide)) u52 52),(R (R u36 Z1859 36) u44 44),(R (R u36 Z1859 36) u44 44)⟩,⟨bk43.2.2.1.2.2.2,(R (zp false [33,53,57] [] 0 0 (by decide)) u118 118),bk43.2.2.1.2.2.2,bk43.2.2.1.2.2.2⟩⟩,⟨⟨Z484,(R (R (R (zp true [11,13,21] [] 0 0 (by decide)) u12 12) u76 76) u78 78),Z484,Z484⟩,⟨Z1255,(zp true [28,61,62] [] 0 0 (by decide)),Z1255,Z1255⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (R (zp false [9,29,63] [] 0 0 (by decide)) u64 64) u94 94),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,(R u112 (zu 63 1 [62,47,31] (by decide)) 112)⟩,⟨⟨Z906,(R (R (zp true [11,26,38] [] 0 0 (by decide)) u12 12) u76 76),Z906,Z906⟩,⟨(R (R u92 (R Z1462 u76 76) 92) u124 124),(R (R (zp false [51,63] [40] 1 0 (by decide)) u52 52) u64 64),(R (R u92 (R Z1462 u76 76) 92) u124 124),(R (R u92 (R Z1462 u76 76) 92) u124 124)⟩,⟨bk49.1.1.2.1.2.1,(zp false [18,23,30] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zb 28 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 35 3 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z959,(R (R (zp true [11,38,61] [] 0 0 (by decide)) u12 12) u76 76),Z959,Z959⟩,⟨(R Z1515 u94 94),(R (zp false [3,9,51] [] 0 0 (by decide)) u52 52),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨Z2522,(zp false [20,23,54] [] 0 0 (by decide)),Z2522,Z2522⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 62 4 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1098,(R (zp true [13,37,62] [] 0 0 (by decide)) u78 78),Z1098,Z1098⟩,⟨Z1613,(zp false [5,17,33] [] 0 0 (by decide)),Z1613,Z1613⟩,⟨(R Z2835 u120 120),(R (zp false [24,29,39] [] 0 0 (by decide)) u94 94),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z356,(R (R (R (zp true [7,11,13] [] 0 0 (by decide)) u12 12) u76 76) u78 78),Z356,Z356⟩,⟨Z1190,(zp true [21,38,62] [] 0 0 (by decide)),Z1190,Z1190⟩,⟨Z1969,(R (zp false [6,23,63] [] 0 0 (by decide)) u64 64),Z1969,Z1969⟩,bk109.2.2.2.1.2.1⟩,⟨⟨bk45.1.1.1.1.1,(R (R (zp true [11,14,41] [] 0 0 (by decide)) u12 12) u76 76),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1312,(zp false [9,17] [40] 1 0 (by decide)),Z1312,Z1312⟩,⟨(R (R u43 Z2225 43) u44 44),(zp false [17,20,39] [] 0 0 (by decide)),(R (R u43 Z2225 43) u44 44),(R (R u43 Z2225 43) u44 44)⟩,(zb 9 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 41 4 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z992,(R (zp true [13,19,22] [] 0 0 (by decide)) u78 78),Z992,Z992⟩,⟨Z1532,(R (zp false [3,20,51] [] 0 0 (by decide)) u52 52),Z1532,Z1532⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [20,30,53] [] 0 0 (by decide)) u118 118),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z271,(R (R (zp true [11,25] [16] 1 0 (by decide)) u12 12) u76 76),Z271,Z271⟩,⟨Z1114,(zp true [14,25,41] [] 0 0 (by decide)),Z1114,Z1114⟩,⟨(R u92 Z1656 92),(R (zp false [5,20,63] [] 0 0 (by decide)) u64 64),(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨bk113.2.2.2.2.1.1,(R (R (zp false [29,33,51] [] 0 0 (by decide)) u52 52) u94 94),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨Z380,(R (zp true [7,13,25] [] 0 0 (by decide)) u78 78),Z380,Z380⟩,⟨Z1209,(zp true [25,28,31] [] 0 0 (by decide)),Z1209,Z1209⟩,⟨Z2025,(zp false [9,17,24] [] 0 0 (by decide)),Z2025,Z2025⟩,(R (zl 61 0 [60,63,53,45,29] (by decide)) u64 64)⟩,⟨⟨Z696,(R (R (zp true [11,21,26] [] 0 0 (by decide)) u12 12) u76 76),Z696,Z696⟩,⟨(R u92 Z1347 92),(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨bk45.1.2.1.2.2.1,(zp false [17,24,57] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(zb 18 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(m.conC 3 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1027,(R (zp true [13,22,37] [] 0 0 (by decide)) u78 78),Z1027,Z1027⟩,⟨Z1577,(R (R (zp false [3,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z1577,Z1577⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [23,24,53] [] 0 0 (by decide)) u118 118),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z300,(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),Z300,Z300⟩,⟨Z1152,(zp true [14,38,41] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨(R Z1780 u100 100),(R (R (zp false [5,29,53] [] 0 0 (by decide)) u94 94) u118 118),(R Z1780 u100 100),(R Z1780 u100 100)⟩,⟨Z2991,(R (zp false [30,39,51] [] 0 0 (by decide)) u52 52),Z2991,Z2991⟩⟩,⟨⟨Z429,(zp true [7,25,61] [] 0 0 (by decide)),Z429,Z429⟩,⟨Z1233,(zp true [26,28,62] [] 0 0 (by decide)),Z1233,Z1233⟩,⟨(R u56 Z2059 56),(R (zp false [9,23,51] [] 0 0 (by decide)) u52 52),(R u56 Z2059 56),(R u56 Z2059 56)⟩,(zu 62 1 [63,60,30] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [11,22,62] [] 0 0 (by decide)) u12 12) u76 76),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u92 Z1390 92),(R (zp false [24,51] [40] 1 0 (by decide)) u52 52),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [17,39,53] [] 0 0 (by decide)) u118 118),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 23 2 (by decide))⟩⟩,⟨⟨⟨Z139,(zb 59 4 (by decide)),Z139,Z139⟩,⟨Z1068,(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),Z1068,Z1068⟩,⟨Z1594,(zp false [5,6,23] [] 0 0 (by decide)),Z1594,Z1594⟩,⟨Z2759,(R (zp false [23,33,53] [] 0 0 (by decide)) u118 118),Z2759,Z2759⟩⟩,⟨⟨Z340,(zp true [22,31] [32] 0 1 (by decide)),Z340,Z340⟩,⟨Z1172,(zp true [19,28,61] [] 0 0 (by decide)),Z1172,Z1172⟩,⟨bk45.1.1.2.2.1,(R (R (zp false [5,53,63] [] 0 0 (by decide)) u64 64) u118 118),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [39,51,54] [] 0 0 (by decide)) u52 52),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R (R (zp true [11,13,28] [] 0 0 (by decide)) u12 12) u76 76) u78 78),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1276,(zp true [31,38,62] [] 0 0 (by decide)),Z1276,Z1276⟩,⟨Z2175,(zp false [9,33,54] [] 0 0 (by decide)),Z2175,Z2175⟩,(zb 0 2 (by decide))⟩,⟨⟨Z921,(R (R (zp true [11,28,31] [] 0 0 (by decide)) u12 12) u76 76),Z921,Z921⟩,⟨Z1466,(zp false [3,5,23] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨(R u49 Z2505 49),(R (R (zp false [18,29,63] [] 0 0 (by decide)) u64 64) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 29 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 37 2 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z968,(R (R (zp true [11,61,62] [] 0 0 (by decide)) u12 12) u76 76),Z968,Z968⟩,⟨Z1520,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),Z1520,Z1520⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [20,24,51] [] 0 0 (by decide)) u52 52),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (zp true [7,13] [16] 1 0 (by decide)) u78 78),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1102,(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),Z1102,Z1102⟩,⟨Z1617,(zp false [5,17,54] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨(R u56 Z2843 56),(R (zp false [24,29,57] [] 0 0 (by decide)) u94 94),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z360,(R (R (zp true [7,11,22] [] 0 0 (by decide)) u12 12) u76 76),Z360,Z360⟩,⟨Z1194,(zp true [22,25,38] [] 0 0 (by decide)),Z1194,Z1194⟩,⟨Z1982,(R (R (zp false [6,29,53] [] 0 0 (by decide)) u94 94) u118 118),Z1982,Z1982⟩,bk109.2.2.2.2.2.1⟩,⟨⟨bk109.1.1.1.2.1,(R (R (zp true [11,19,22] [] 0 0 (by decide)) u12 12) u76 76),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1316,(R (zp false [9,53] [40] 1 0 (by decide)) u118 118),Z1316,Z1316⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [17,20,63] [] 0 0 (by decide)) u64 64),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(zb 13 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 42 4 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨(R (R Z1014 u28 28) u52 52),(R (zp true [13,19,61] [] 0 0 (by decide)) u78 78),(R (R Z1014 u28 28) u52 52),(R (R Z1014 u28 28) u52 52)⟩,⟨Z1537,(zp false [3,23,39] [] 0 0 (by decide)),Z1537,Z1537⟩,⟨bk113.2.1.1.2.1,(R (zp false [20,39,51] [] 0 0 (by decide)) u52 52),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z277,(R (R (zp true [11,31] [32] 0 1 (by decide)) u12 12) u76 76),Z277,Z277⟩,⟨Z1124,(zp true [14,26,62] [] 0 0 (by decide)),Z1124,Z1124⟩,⟨(R (R Z1675 u80 80) u94 94),(zp false [5,23,39] [] 0 0 (by decide)),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨Z2946,(R (R (zp false [29,39,53] [] 0 0 (by decide)) u94 94) u118 118),Z2946,Z2946⟩⟩,⟨⟨Z386,(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),Z386,Z386⟩,⟨(R u56 Z1214 56),(zp true [25,31,37] [] 0 0 (by decide)),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2041,(R (zp false [9,17,51] [] 0 0 (by decide)) u52 52),Z2041,Z2041⟩,(R (R (zl 61 1 [60,63,57,45,29] (by decide)) u94 94) u110 110)⟩,⟨⟨Z750,(R (R (zp true [11,21,38] [] 0 0 (by decide)) u12 12) u76 76),Z750,Z750⟩,⟨(R Z1358 u94 94),(R (zp false [20,53] [40] 1 0 (by decide)) u118 118),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨bk109.1.2.2.1.1,(R (R (zp false [17,29,51] [] 0 0 (by decide)) u52 52) u94 94),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zb 18 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 55 3 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1031,(R (zp true [13,22,62] [] 0 0 (by decide)) u78 78),Z1031,Z1031⟩,⟨Z1581,(R (zp false [3,39,51] [] 0 0 (by decide)) u52 52),Z1581,Z1581⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z320,(R (zp true [13,37] [16] 1 0 (by decide)) u78 78),Z320,Z320⟩,⟨Z1156,(zp true [19,22,26] [] 0 0 (by decide)),Z1156,Z1156⟩,⟨bk107.1.1.2.2.2.2,(R (zp false [5,30,51] [] 0 0 (by decide)) u52 52),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨(R Z2995 u124 124),(R (zp false [30,51,57] [] 0 0 (by decide)) u52 52),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [7,28,38] [] 0 0 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1241,(zp true [26,41,62] [] 0 0 (by decide)),Z1241,Z1241⟩,⟨(R u112 Z2077 112),(zp false [9,24,30] [] 0 0 (by decide)),(R u112 Z2077 112),(R u112 Z2077 112)⟩,(zu 62 1 [60,54,30] (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (zp true [11,25,37] [] 0 0 (by decide)) u12 12) u76 76),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R u92 Z1395 92),(R (R (zp false [29,51] [40] 1 0 (by decide)) u52 52) u94 94),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u112 (R (R Z2482 u110 110) u111 111) 112),(R (zp false [17,51,57] [] 0 0 (by decide)) u52 52),(R u112 (R (R Z2482 u110 110) u111 111) 112),(R u112 (R (R Z2482 u110 110) u111 111) 112)⟩,(zb 24 3 (by decide))⟩⟩,⟨⟨⟨Z173,(zb 61 0 (by decide)),Z173,Z173⟩,⟨Z1076,(R (zp true [13,28,37] [] 0 0 (by decide)) u78 78),Z1076,Z1076⟩,⟨Z1601,(R (zp false [5,6,63] [] 0 0 (by decide)) u64 64),Z1601,Z1601⟩,⟨(R u56 Z2794 56),(zp false [23,39,54] [] 0 0 (by decide)),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z344,(zp true [31,37] [16] 1 0 (by decide)),Z344,Z344⟩,⟨Z1178,(zp true [19,37,62] [] 0 0 (by decide)),Z1178,Z1178⟩,⟨bk109.1.1.2.2.2.2,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R (R u60 (R (R Z3073 u44 44) u52 52) 60) u64 64),(R (R (zp false [51,53,54] [] 0 0 (by decide)) u52 52) u118 118),(R (R u60 (R (R Z3073 u44 44) u52 52) 60) u64 64),(R (R u60 (R (R Z3073 u44 44) u52 52) 60) u64 64)⟩⟩,⟨⟨(R Z510 u78 78),(R (R (R (zp true [11,13,41] [] 0 0 (by decide)) u12 12) u76 76) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1284,(zp true [38,41,61] [] 0 0 (by decide)),Z1284,Z1284⟩,⟨Z2197,(R (zp false [9,51,54] [] 0 0 (by decide)) u52 52),Z2197,Z2197⟩,(m.conC 5 (by decide))⟩,⟨⟨Z926,(R (R (zp true [11,28,61] [] 0 0 (by decide)) u12 12) u76 76),Z926,Z926⟩,⟨Z1477,(zp false [3,5,39] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [18,39,51] [] 0 0 (by decide)) u52 52),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 33 0 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨Z932,(R (R (zp true [11,31,61] [] 0 0 (by decide)) u12 12) u76 76),Z932,Z932⟩,⟨Z1503,(zp false [3,6,23] [] 0 0 (by decide)),Z1503,Z1503⟩,⟨bk113.1.1.2.1.1,(R (R (zp false [18,53,63] [] 0 0 (by decide)) u64 64) u118 118),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(zb 61 4 (by decide)),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1090,(R (zp true [13,31,37] [] 0 0 (by decide)) u78 78),Z1090,Z1090⟩,⟨Z1606,(R (zp false [5,9,53] [] 0 0 (by decide)) u118 118),Z1606,Z1606⟩,⟨Z2827,(R (zp false [23,51,57] [] 0 0 (by decide)) u52 52),Z2827,Z2827⟩⟩,⟨⟨Z349,(zp true [31,62] [16] 1 0 (by decide)),Z349,Z349⟩,⟨Z1183,(zp true [21,25,38] [] 0 0 (by decide)),Z1183,Z1183⟩,⟨Z1955,(zp false [6,20,23] [] 0 0 (by decide)),Z1955,Z1955⟩,⟨Z3105,(R (R (zp false [51,57,63] [] 0 0 (by decide)) u52 52) u64 64),Z3105,Z3105⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (R (zp true [11,14,22] [] 0 0 (by decide)) u12 12) u76 76),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1299,(zp false [5,17] [40] 1 0 (by decide)),Z1299,Z1299⟩,⟨Z2205,(R (zp false [9,57,63] [] 0 0 (by decide)) u64 64),Z2205,Z2205⟩,(zb 5 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 38 2 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z983,(R (zp true [13,14,28] [] 0 0 (by decide)) u78 78),Z983,Z983⟩,⟨Z1525,(R (zp false [3,17,63] [] 0 0 (by decide)) u64 64),Z1525,Z1525⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z261,(zp true [7,31] [32] 0 1 (by decide)),Z261,Z261⟩,⟨Z1107,(zp true [14,19,38] [] 0 0 (by decide)),Z1107,Z1107⟩,⟨Z1624,(R (zp false [5,20,29] [] 0 0 (by decide)) u94 94),Z1624,Z1624⟩,⟨(R (R u56 (R Z2862 u52 52) 56) u64 64),(R (zp false [24,53,57] [] 0 0 (by decide)) u118 118),(R (R u56 (R Z2862 u52 52) 56) u64 64),(R (R u56 (R Z2862 u52 52) 56) u64 64)⟩⟩,⟨⟨Z366,(R (R (zp true [7,11,37] [] 0 0 (by decide)) u12 12) u76 76),Z366,Z366⟩,⟨Z1199,(zp true [22,31,38] [] 0 0 (by decide)),Z1199,Z1199⟩,⟨(R (R Z1995 u110 110) u118 118),(R (zp false [6,39,51] [] 0 0 (by decide)) u52 52),(R (R Z1995 u110 110) u118 118),(R (R Z1995 u110 110) u118 118)⟩,(m.sepC 61 (by decide))⟩,⟨⟨(R Z665 u78 78),(R (R (zp true [11,19,37] [] 0 0 (by decide)) u12 12) u76 76),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1327,(R (zp false [17,29] [40] 0 0 (by decide)) u94 94),Z1327,Z1327⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [17,23,51] [] 0 0 (by decide)) u52 52),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(zb 14 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(m.conC 10 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨(R u92 Z1020 92),(R (zp true [13,21,38] [] 0 0 (by decide)) u78 78),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1544,(zp false [3,24,39] [] 0 0 (by decide)),Z1544,Z1544⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),(R (zp false [20,53,54] [] 0 0 (by decide)) u118 118),(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z292,(R (R (zp true [11,61] [16] 1 0 (by decide)) u12 12) u76 76),Z292,Z292⟩,⟨(R Z1144 u118 118),(zp true [14,31,37] [] 0 0 (by decide)),(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨Z1731,(R (zp false [5,23,63] [] 0 0 (by decide)) u64 64),Z1731,Z1731⟩,⟨Z2965,(R (R (R (zp false [29,51,63] [] 0 0 (by decide)) u52 52) u64 64) u94 94),Z2965,Z2965⟩⟩,⟨⟨Z398,(zp true [7,14,31] [] 0 0 (by decide)),Z398,Z398⟩,⟨(R u56 Z1220 56),(zp true [25,37,61] [] 0 0 (by decide)),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R Z2048 u111 111),(zp false [9,20,23] [] 0 0 (by decide)),(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R (zl 62 0 [63,60,58,54,46] (by decide)) u64 64)⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R (R (zp true [11,22,26] [] 0 0 (by decide)) u12 12) u76 76),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R Z1382 u28 28),(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),(R (zp false [17,30,51] [] 0 0 (by decide)) u52 52),(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,(zb 20 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 57 4 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1038,(R (zp true [13,25,41] [] 0 0 (by decide)) u78 78),Z1038,Z1038⟩,⟨Z1587,(R (R (zp false [3,51,53] [] 0 0 (by decide)) u52 52) u118 118),Z1587,Z1587⟩,⟨(R u56 Z2736 56),(R (R (zp false [23,29,63] [] 0 0 (by decide)) u64 64) u94 94),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z330,(R (zp true [13,61] [16] 1 0 (by decide)) u78 78),Z330,Z330⟩,⟨Z1162,(zp true [19,25,41] [] 0 0 (by decide)),Z1162,Z1162⟩,⟨(R u36 Z1841 36),(R (zp false [5,39,53] [] 0 0 (by decide)) u118 118),(R u36 Z1841 36),(R u36 Z1841 36)⟩,⟨(R u60 bk43.2.2.2.2.1.2 60),(R (R (zp false [33,51,53] [] 0 0 (by decide)) u52 52) u118 118),(R u60 bk43.2.2.2.2.1.2 60),(R u60 bk43.2.2.2.2.1.2 60)⟩⟩,⟨⟨Z478,(zp true [7,37,61] [] 0 0 (by decide)),Z478,Z478⟩,⟨(R Z1252 u120 120),(zp true [28,37,61] [] 0 0 (by decide)),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (R (zp false [9,29,51] [] 0 0 (by decide)) u52 52) u94 94),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(R (zl 62 1 [60,58,54,46,30] (by decide)) u111 111)⟩,⟨⟨Z898,(R (R (zp true [11,26,28] [] 0 0 (by decide)) u12 12) u76 76),Z898,Z898⟩,⟨(R u92 Z1444 92),(zp false [33,57] [40] 1 0 (by decide)),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [17,54,63] [] 0 0 (by decide)) u64 64),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zb 28 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 35 0 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨Z941,(R (R (zp true [11,37,61] [] 0 0 (by decide)) u12 12) u76 76),Z941,Z941⟩,⟨Z1510,(R (zp false [3,6,63] [] 0 0 (by decide)) u64 64),Z1510,Z1510⟩,⟨bk113.1.2.1.1.2.2,(zp false [20,23,33] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 62 1 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1095,(R (zp true [13,31,62] [] 0 0 (by decide)) u78 78),Z1095,Z1095⟩,⟨Z1610,(zp false [5,17,24] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨Z2832,(R (R (zp false [23,53,63] [] 0 0 (by decide)) u64 64) u118 118),Z2832,Z2832⟩⟩,⟨⟨Z353,(zp true [37,61] [32] 0 1 (by decide)),Z353,Z353⟩,⟨Z1187,(zp true [21,28,37] [] 0 0 (by decide)),Z1187,Z1187⟩,⟨Z1966,(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),Z1966,Z1966⟩,bk45.2.2.2.2.1.2⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (zp true [11,14,31] [] 0 0 (by decide)) u12 12) u76 76),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1305,(zp false [5,33] [40] 1 0 (by decide)),Z1305,Z1305⟩,⟨bk43.1.2.1.2.2.2,(zp false [17,20,23] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,(zb 6 2 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 41 1 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z988,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),Z988,Z988⟩,⟨Z1529,(zp false [3,20,23] [] 0 0 (by decide)),Z1529,Z1529⟩,⟨(R Z2574 u118 118),(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),(R Z2574 u118 118),(R Z2574 u118 118)⟩⟩,⟨⟨Z268,(R (R (zp true [11,14] [32] 0 1 (by decide)) u12 12) u76 76),Z268,Z268⟩,⟨Z1111,(zp true [14,22,25] [] 0 0 (by decide)),Z1111,Z1111⟩,⟨(R u16 Z1633 16),(R (zp false [5,20,51] [] 0 0 (by decide)) u52 52),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨Z2893,(R (zp false [29,30,57] [] 0 0 (by decide)) u94 94),Z2893,Z2893⟩⟩,⟨⟨(R u16 Z371 16),(R (R (zp true [7,11,62] [] 0 0 (by decide)) u12 12) u76 76),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u56 Z1205 56),(zp true [22,61,62] [] 0 0 (by decide)),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2018,(R (zp false [6,51,54] [] 0 0 (by decide)) u52 52),Z2018,Z2018⟩,(R (zl 61 0 [60,63,57,53,45] (by decide)) u64 64)⟩,⟨⟨(R u16 Z683 16),(R (R (zp true [11,19,62] [] 0 0 (by decide)) u12 12) u76 76),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1341,(zp false [18,20] [40] 1 0 (by decide)),Z1341,Z1341⟩,⟨bk45.1.2.2.2.1,(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(zb 17 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 53 0 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨(R u92 Z1024 92),(R (zp true [13,22,26] [] 0 0 (by decide)) u78 78),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1574,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),Z1574,Z1574⟩,⟨(R (R (R Z2679 u100 100) u120 120) u124 124),(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R (R Z2679 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R Z297 u78 78),(R (zp true [13,21] [16] 1 0 (by decide)) u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1148,(zp true [14,31,62] [] 0 0 (by decide)),Z1148,Z1148⟩,⟨Z1775,(R (zp false [5,29,33] [] 0 0 (by decide)) u94 94),Z1775,Z1775⟩,⟨Z2982,(R (R (zp false [29,54,63] [] 0 0 (by decide)) u64 64) u94 94),Z2982,Z2982⟩⟩,⟨⟨(R Z405 u80 80),(zp true [7,22,26] [] 0 0 (by decide)),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1229,(zp true [25,41,62] [] 0 0 (by decide)),Z1229,Z1229⟩,⟨Z2053,(R (zp false [9,20,63] [] 0 0 (by decide)) u64 64),Z2053,Z2053⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩,⟨⟨(R u16 Z780 16),(R (R (zp true [11,22,38] [] 0 0 (by decide)) u12 12) u76 76),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u92 Z1387 92),(R (zp false [23,53] [40] 1 0 (by decide)) u118 118),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨bk45.2.1.2.1.2.1,(R (zp false [17,33,53] [] 0 0 (by decide)) u118 118),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,(zb 22 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 59 2 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1064,(R (zp true [13,26,31] [] 0 0 (by decide)) u78 78),Z1064,Z1064⟩,⟨Z1591,(R (R (zp false [3,53,63] [] 0 0 (by decide)) u64 64) u118 118),Z1591,Z1591⟩,⟨(R u56 Z2749 56),(zp false [23,30,57] [] 0 0 (by decide)),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z334,(zp true [14,31] [16] 1 0 (by decide)),Z334,Z334⟩,⟨Z1166,(zp true [19,26,62] [] 0 0 (by decide)),Z1166,Z1166⟩,⟨(R (R (R u36 Z1862 36) u44 44) u52 52),(R (R (zp false [5,51,63] [] 0 0 (by decide)) u52 52) u64 64),(R (R (R u36 Z1862 36) u44 44) u52 52),(R (R (R u36 Z1862 36) u44 44) u52 52)⟩,⟨bk43.2.2.2.2.2.1,(R (R (zp false [33,53,63] [] 0 0 (by decide)) u64 64) u118 118),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R Z485 u12 12),(R (R (R (zp true [11,13,22] [] 0 0 (by decide)) u12 12) u76 76) u78 78),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1258,(zp true [31,37,38] [] 0 0 (by decide)),Z1258,Z1258⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [9,30,54] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,(R u112 (zu 63 1 [61,47,31] (by decide)) 112)⟩,⟨⟨Z907,(R (R (zp true [11,26,41] [] 0 0 (by decide)) u12 12) u76 76),Z907,Z907⟩,⟨(R (R u92 (R Z1463 u76 76) 92) u124 124),(R (zp false [53,57] [40] 1 0 (by decide)) u118 118),(R (R u92 (R Z1463 u76 76) 92) u124 124),(R (R u92 (R Z1463 u76 76) 92) u124 124)⟩,⟨bk49.1.1.2.1.2.2,(R (zp false [18,23,51] [] 0 0 (by decide)) u52 52),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,(zb 29 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 35 4 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z960,(R (R (zp true [11,38,62] [] 0 0 (by decide)) u12 12) u76 76),Z960,Z960⟩,⟨(R Z1516 u94 94),(R (zp false [3,9,63] [] 0 0 (by decide)) u64 64),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨bk49.1.2.2.2.1,(zp false [20,23,57] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(R (R (zp true [7,11] [16] 1 0 (by decide)) u12 12) u76 76),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1099,(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),Z1099,Z1099⟩,⟨Z1614,(zp false [5,17,39] [] 0 0 (by decide)),Z1614,Z1614⟩,⟨(R Z2836 u120 120),(R (R (zp false [24,29,51] [] 0 0 (by decide)) u52 52) u94 94),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨Z357,(R (R (zp true [7,11,14] [] 0 0 (by decide)) u12 12) u76 76),Z357,Z357⟩,⟨Z1191,(zp true [22,25,26] [] 0 0 (by decide)),Z1191,Z1191⟩,⟨Z1970,(R (zp false [6,24,29] [] 0 0 (by decide)) u94 94),Z1970,Z1970⟩,bk109.2.2.2.1.1⟩,⟨⟨bk45.1.1.1.2.1,(R (R (zp true [11,14,61] [] 0 0 (by decide)) u12 12) u76 76),bk45.1.1.1.2.1,bk45.1.1.1.2.1⟩,⟨Z1313,(zp false [9,20] [40] 1 0 (by decide)),Z1313,Z1313⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [17,20,51] [] 0 0 (by decide)) u52 52),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(zb 9 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 41 5 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z995,(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),Z995,Z995⟩,⟨Z1534,(R (zp false [3,20,53] [] 0 0 (by decide)) u118 118),Z1534,Z1534⟩,⟨bk113.2.1.2.2.1,(R (zp false [20,30,63] [] 0 0 (by decide)) u64 64),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z272,(R (R (zp true [11,28] [16] 1 0 (by decide)) u12 12) u76 76),Z272,Z272⟩,⟨Z1115,(zp true [14,25,61] [] 0 0 (by decide)),Z1115,Z1115⟩,⟨(R u92 Z1658 92),(R (zp false [5,23,29] [] 0 0 (by decide)) u94 94),(R u92 Z1658 92),(R u92 Z1658 92)⟩,⟨bk113.2.2.2.1.2.1,(R (R (zp false [29,33,53] [] 0 0 (by decide)) u94 94) u118 118),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z382,(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),Z382,Z382⟩,⟨(R u56 Z1210 56),(zp true [25,28,41] [] 0 0 (by decide)),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2026,(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),Z2026,Z2026⟩,(R (zl 61 0 [63,57,53,45,29] (by decide)) u64 64)⟩,⟨⟨Z724,(R (R (zp true [11,21,28] [] 0 0 (by decide)) u12 12) u76 76),Z724,Z724⟩,⟨(R u92 Z1348 92),(zp false [20,30] [40] 1 0 (by decide)),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨bk45.2.1.1.2.2.2,(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(zb 18 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 55 0 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1028,(R (zp true [13,22,38] [] 0 0 (by decide)) u78 78),Z1028,Z1028⟩,⟨Z1578,(zp false [3,30,39] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨bk49.2.1.2.2.2.2,(zp false [23,24,54] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z308,(R (zp true [13,28] [16] 1 0 (by decide)) u78 78),Z308,Z308⟩,⟨Z1153,(zp true [14,41,61] [] 0 0 (by decide)),Z1153,Z1153⟩,⟨(R Z1781 u100 100),(R (zp false [5,29,54] [] 0 0 (by decide)) u94 94),(R Z1781 u100 100),(R Z1781 u100 100)⟩,⟨Z2992,(zp false [30,39,57] [] 0 0 (by decide)),Z2992,Z2992⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [7,26,28] [] 0 0 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1235,(zp true [26,31,37] [] 0 0 (by decide)),Z1235,Z1235⟩,⟨(R u56 (R u36 Z2061 36) 56),(R (zp false [9,23,53] [] 0 0 (by decide)) u118 118),(R u56 (R u36 Z2061 36) 56),(R u56 (R u36 Z2061 36) 56)⟩,(zu 62 1 [63,58,54] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [11,25,26] [] 0 0 (by decide)) u12 12) u76 76),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u92 Z1391 92),(R (zp false [24,53] [40] 1 0 (by decide)) u118 118),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [17,39,54] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zb 24 0 (by decide))⟩⟩,⟨⟨⟨Z141,(zb 59 5 (by decide)),Z141,Z141⟩,⟨Z1070,(R (zp true [13,26,61] [] 0 0 (by decide)) u78 78),Z1070,Z1070⟩,⟨Z1596,(R (zp false [5,6,29] [] 0 0 (by decide)) u94 94),Z1596,Z1596⟩,⟨Z2787,(zp false [23,33,54] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨Z341,(zp true [22,62] [32] 0 1 (by decide)),Z341,Z341⟩,⟨Z1175,(zp true [19,28,62] [] 0 0 (by decide)),Z1175,Z1175⟩,⟨bk109.1.1.2.1.1,(R (zp false [5,57,63] [] 0 0 (by decide)) u64 64),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [39,51,57] [] 0 0 (by decide)) u52 52),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R (R (zp true [11,13,31] [] 0 0 (by decide)) u12 12) u76 76) u78 78),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1279,(zp true [31,41,61] [] 0 0 (by decide)),Z1279,Z1279⟩,⟨(R Z2176 u44 44),(R (zp false [9,33,63] [] 0 0 (by decide)) u64 64),(R Z2176 u44 44),(R Z2176 u44 44)⟩,(m.conC 2 (by decide))⟩,⟨⟨Z922,(R (R (zp true [11,28,37] [] 0 0 (by decide)) u12 12) u76 76),Z922,Z922⟩,⟨Z1467,(R (zp false [3,5,29] [] 0 0 (by decide)) u94 94),Z1467,Z1467⟩,⟨bk113.1.1.1.2.1,(R (zp false [18,30,51] [] 0 0 (by decide)) u52 52),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 30 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 37 3 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z970,(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),Z970,Z970⟩,⟨Z1521,(zp false [3,17,33] [] 0 0 (by decide)),Z1521,Z1521⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [20,24,53] [] 0 0 (by decide)) u118 118),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1103,(R (zp true [13,61,62] [] 0 0 (by decide)) u78 78),Z1103,Z1103⟩,⟨Z1618,(R (zp false [5,17,63] [] 0 0 (by decide)) u64 64),Z1618,Z1618⟩,⟨(R u56 Z2844 56),(R (zp false [24,30,53] [] 0 0 (by decide)) u118 118),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u16 Z361 16),(R (R (zp true [7,11,25] [] 0 0 (by decide)) u12 12) u76 76),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1195,(zp true [22,25,41] [] 0 0 (by decide)),Z1195,Z1195⟩,⟨(R (R Z1990 u110 110) u118 118),(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),(R (R Z1990 u110 110) u118 118),(R (R Z1990 u110 110) u118 118)⟩,bk109.2.2.2.2.1⟩,⟨⟨bk109.1.1.1.1.2,(R (R (zp true [11,19,25] [] 0 0 (by decide)) u12 12) u76 76),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1317,(zp false [9,57] [40] 1 0 (by decide)),Z1317,Z1317⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(zb 13 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 44 0 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z1016,(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),Z1016,Z1016⟩,⟨Z1538,(R (zp false [3,23,51] [] 0 0 (by decide)) u52 52),Z1538,Z1538⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [20,39,53] [] 0 0 (by decide)) u118 118),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z283,(R (R (zp true [11,37] [16] 1 0 (by decide)) u12 12) u76 76),Z283,Z283⟩,⟨Z1127,(zp true [14,28,31] [] 0 0 (by decide)),Z1127,Z1127⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp false [5,23,51] [] 0 0 (by decide)) u52 52),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨(R u60 Z2947 60),(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z389,(R (zp true [7,13,61] [] 0 0 (by decide)) u78 78),Z389,Z389⟩,⟨Z1215,(zp true [25,31,38] [] 0 0 (by decide)),Z1215,Z1215⟩,⟨(R Z2043 u111 111),(zp false [9,17,54] [] 0 0 (by decide)),(R Z2043 u111 111),(R Z2043 u111 111)⟩,(R (R (R (zl 61 1 [60,63,53,45,29] (by decide)) u94 94) u110 110) u118 118)⟩,⟨⟨Z761,(R (R (zp true [11,21,41] [] 0 0 (by decide)) u12 12) u76 76),Z761,Z761⟩,⟨Z1360,(zp false [20,54] [40] 1 0 (by decide)),Z1360,Z1360⟩,⟨bk109.1.2.1.2.2.1,(R (R (zp false [17,29,53] [] 0 0 (by decide)) u94 94) u118 118),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zb 19 3 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(m.conC 9 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R u92 Z1032 92),(R (zp true [13,25,28] [] 0 0 (by decide)) u78 78),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z1582,(R (zp false [3,39,53] [] 0 0 (by decide)) u118 118),Z1582,Z1582⟩,⟨bk113.2.2.1.2.2.1,(R (R (zp false [23,29,51] [] 0 0 (by decide)) u52 52) u94 94),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z321,(R (zp true [13,37] [32] 0 1 (by decide)) u78 78),Z321,Z321⟩,⟨Z1158,(zp true [19,22,31] [] 0 0 (by decide)),Z1158,Z1158⟩,⟨bk107.1.1.2.2.2.1,(R (zp false [5,30,53] [] 0 0 (by decide)) u118 118),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨(R Z2996 u124 124),(R (R (zp false [30,53,63] [] 0 0 (by decide)) u64 64) u118 118),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zp true [7,28,61] [] 0 0 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1244,(zp true [28,31,37] [] 0 0 (by decide)),Z1244,Z1244⟩,⟨Z2079,(zp false [9,24,39] [] 0 0 (by decide)),Z2079,Z2079⟩,(R (zl 62 1 [63,60,58,54,46] (by decide)) u111 111)⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (zp true [11,25,38] [] 0 0 (by decide)) u12 12) u76 76),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1397,(R (R (zp false [29,53] [40] 1 0 (by decide)) u94 94) u118 118),Z1397,Z1397⟩,⟨(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112),(R (R (zp false [17,51,63] [] 0 0 (by decide)) u52 52) u64 64),(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112)⟩,(zb 26 0 (by decide))⟩⟩,⟨⟨⟨Z179,(zb 61 1 (by decide)),Z179,Z179⟩,⟨Z1077,(R (zp true [13,28,38] [] 0 0 (by decide)) u78 78),Z1077,Z1077⟩,⟨Z1602,(zp false [5,9,20] [] 0 0 (by decide)),Z1602,Z1602⟩,⟨(R u56 Z2795 56),(zp false [23,39,57] [] 0 0 (by decide)),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z345,(zp true [31,37] [32] 0 1 (by decide)),Z345,Z345⟩,⟨Z1179,(zp true [19,38,62] [] 0 0 (by decide)),Z1179,Z1179⟩,⟨bk109.1.1.2.2.2.1,(R (zp false [6,17,51] [] 0 0 (by decide)) u52 52),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R (R u60 (R (R Z3075 u28 28) u44 44) 60) u64 64),(R (R (zp false [51,53,57] [] 0 0 (by decide)) u52 52) u118 118),(R (R u60 (R (R Z3075 u28 28) u44 44) 60) u64 64),(R (R u60 (R (R Z3075 u28 28) u44 44) 60) u64 64)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (R (R (zp true [11,13,61] [] 0 0 (by decide)) u12 12) u76 76) u78 78),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨Z1286,(zp true [38,61,62] [] 0 0 (by decide)),Z1286,Z1286⟩,⟨Z2201,(R (zp false [9,51,57] [] 0 0 (by decide)) u52 52),Z2201,Z2201⟩,(m.conC 10 (by decide))⟩,⟨⟨Z927,(R (R (zp true [11,28,62] [] 0 0 (by decide)) u12 12) u76 76),Z927,Z927⟩,⟨Z1487,(R (zp false [3,5,51] [] 0 0 (by decide)) u52 52),Z1487,Z1487⟩,⟨bk113.1.1.1.1.2.1,(R (R (zp false [18,51,53] [] 0 0 (by decide)) u52 52) u118 118),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zb 31 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 33 2 (by decide)),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨Z933,(R (R (zp true [11,31,62] [] 0 0 (by decide)) u12 12) u76 76),Z933,Z933⟩,⟨Z1506,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),Z1506,Z1506⟩,⟨bk113.1.2.1.1.1,(zp false [20,23,24] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(zb 61 5 (by decide)),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1091,(R (zp true [13,31,38] [] 0 0 (by decide)) u78 78),Z1091,Z1091⟩,⟨Z1607,(R (zp false [5,9,63] [] 0 0 (by decide)) u64 64),Z1607,Z1607⟩,⟨Z2828,(R (R (zp false [23,51,63] [] 0 0 (by decide)) u52 52) u64 64),Z2828,Z2828⟩⟩,⟨⟨Z350,(zp true [37,38] [32] 0 1 (by decide)),Z350,Z350⟩,⟨Z1184,(zp true [21,25,41] [] 0 0 (by decide)),Z1184,Z1184⟩,⟨Z1962,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),Z1962,Z1962⟩,⟨bk45.2.2.2.2.1.1,(R (R (zp false [53,54,63] [] 0 0 (by decide)) u64 64) u118 118),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (zp true [11,14,25] [] 0 0 (by decide)) u12 12) u76 76),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1301,(zp false [5,20] [40] 1 0 (by decide)),Z1301,Z1301⟩,⟨(R Z2206 u110 110),(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),(R Z2206 u110 110),(R Z2206 u110 110)⟩,(zb 5 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 38 3 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z984,(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),Z984,Z984⟩,⟨Z1526,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),Z1526,Z1526⟩,⟨bk113.2.1.1.1.1,(R (R (zp false [20,29,51] [] 0 0 (by decide)) u52 52) u94 94),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z262,(zp true [7,37] [32] 0 1 (by decide)),Z262,Z262⟩,⟨Z1108,(zp true [14,19,41] [] 0 0 (by decide)),Z1108,Z1108⟩,⟨Z1625,(zp false [5,20,30] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨(R (R u56 Z2864 56) u64 64),(R (R (zp false [29,30,51] [] 0 0 (by decide)) u52 52) u94 94),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R u16 Z367 16),(R (R (zp true [7,11,38] [] 0 0 (by decide)) u12 12) u76 76),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1200,(zp true [22,31,62] [] 0 0 (by decide)),Z1200,Z1200⟩,⟨Z1996,(R (zp false [6,39,53] [] 0 0 (by decide)) u118 118),Z1996,Z1996⟩,(zu 61 0 [60,53,29] (by decide))⟩,⟨⟨Z676,(R (R (zp true [11,19,38] [] 0 0 (by decide)) u12 12) u76 76),Z676,Z676⟩,⟨(R u92 Z1335 92),(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [17,23,53] [] 0 0 (by decide)) u118 118),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(zb 17 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 48 0 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1021,(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),Z1021,Z1021⟩,⟨Z1545,(R (zp false [3,24,51] [] 0 0 (by decide)) u52 52),Z1545,Z1545⟩,⟨(R (R Z2676 u120 120) u124 124),(R (zp false [20,53,57] [] 0 0 (by decide)) u118 118),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R Z294 u78 78),(R (R (zp true [11,61] [32] 0 1 (by decide)) u12 12) u76 76),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R Z1145 u94 94) u118 118),(zp true [14,31,38] [] 0 0 (by decide)),(R (R Z1145 u94 94) u118 118),(R (R Z1145 u94 94) u118 118)⟩,⟨(R u36 Z1742 36),(R (zp false [5,24,29] [] 0 0 (by decide)) u94 94),(R u36 Z1742 36),(R u36 Z1742 36)⟩,⟨Z2971,(R (R (zp false [29,53,54] [] 0 0 (by decide)) u94 94) u118 118),Z2971,Z2971⟩⟩,⟨⟨(R Z400 u80 80),(zp true [7,19,22] [] 0 0 (by decide)),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u56 Z1221 56),(zp true [25,38,41] [] 0 0 (by decide)),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2049,(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),Z2049,Z2049⟩,(R (zl 62 0 [63,60,58,46,30] (by decide)) u64 64)⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R (R (zp true [11,22,28] [] 0 0 (by decide)) u12 12) u76 76),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R Z1383 u28 28),(R (zp false [23,29] [46] 0 0 (by decide)) u94 94),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨bk45.2.1.2.2.1,(R (zp false [17,30,53] [] 0 0 (by decide)) u118 118),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zb 20 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(m.conC 2 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1042,(R (zp true [13,25,61] [] 0 0 (by decide)) u78 78),Z1042,Z1042⟩,⟨Z1588,(R (zp false [3,51,54] [] 0 0 (by decide)) u52 52),Z1588,Z1588⟩,⟨(R u56 Z2745 56),(R (zp false [23,30,51] [] 0 0 (by decide)) u52 52),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z331,(R (zp true [13,61] [32] 0 1 (by decide)) u78 78),Z331,Z331⟩,⟨Z1163,(zp true [19,25,61] [] 0 0 (by decide)),Z1163,Z1163⟩,⟨(R u36 Z1850 36),(R (R (zp false [5,51,53] [] 0 0 (by decide)) u52 52) u118 118),(R u36 Z1850 36),(R u36 Z1850 36)⟩,⟨(R u60 bk43.2.2.2.1.2.2 60),(R (zp false [33,51,54] [] 0 0 (by decide)) u52 52),(R u60 bk43.2.2.2.1.2.2 60),(R u60 bk43.2.2.2.1.2.2 60)⟩⟩,⟨⟨(R Z480 u12 12),(R (R (R (zp true [11,13,14] [] 0 0 (by decide)) u12 12) u76 76) u78 78),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R Z1253 u120 120),(zp true [28,37,62] [] 0 0 (by decide)),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(R (R (zp false [9,29,53] [] 0 0 (by decide)) u94 94) u118 118),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,(R u112 (zu 63 1 [62,61,47] (by decide)) 112)⟩,⟨⟨Z904,(R (R (zp true [11,26,31] [] 0 0 (by decide)) u12 12) u76 76),Z904,Z904⟩,⟨(R u92 Z1450 92),(R (R (zp false [51,53] [40] 1 0 (by decide)) u52 52) u118 118),(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨bk49.1.1.1.2.1,(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(zb 28 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 35 1 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z957,(R (R (zp true [11,37,62] [] 0 0 (by decide)) u12 12) u76 76),Z957,Z957⟩,⟨(R Z1513 u94 94),(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨bk113.1.2.1.1.2.1,(R (zp false [20,23,51] [] 0 0 (by decide)) u52 52),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 62 2 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1096,(R (zp true [13,37,38] [] 0 0 (by decide)) u78 78),Z1096,Z1096⟩,⟨Z1611,(R (zp false [5,17,29] [] 0 0 (by decide)) u94 94),Z1611,Z1611⟩,⟨Z2833,(R (zp false [23,57,63] [] 0 0 (by decide)) u64 64),Z2833,Z2833⟩⟩,⟨⟨Z354,(zp true [37,62] [32] 0 1 (by decide)),Z354,Z354⟩,⟨Z1188,(zp true [21,28,38] [] 0 0 (by decide)),Z1188,Z1188⟩,⟨Z1967,(zp false [6,23,30] [] 0 0 (by decide)),Z1967,Z1967⟩,bk45.2.2.1.2.2.1⟩,⟨⟨(R Z559 u76 76),(R (R (zp true [11,14,37] [] 0 0 (by decide)) u12 12) u76 76),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1306,(R (zp false [5,53] [40] 1 0 (by decide)) u118 118),Z1306,Z1306⟩,⟨bk43.1.2.1.2.2.1,(zp false [17,20,24] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,(zb 6 4 (by decide))⟩⟩,⟨⟨⟨Z35,(zb 41 2 (by decide)),Z35,Z35⟩,⟨Z989,(R (zp true [13,14,61] [] 0 0 (by decide)) u78 78),Z989,Z989⟩,⟨Z1530,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),Z1530,Z1530⟩,⟨Z2575,(R (R (zp false [20,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z2575,Z2575⟩⟩,⟨⟨Z269,(R (R (zp true [11,19] [32] 0 1 (by decide)) u12 12) u76 76),Z269,Z269⟩,⟨Z1112,(zp true [14,22,31] [] 0 0 (by decide)),Z1112,Z1112⟩,⟨(R u16 Z1639 16),(R (zp false [5,20,53] [] 0 0 (by decide)) u118 118),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨bk49.2.2.2.1.1,(R (R (zp false [29,30,63] [] 0 0 (by decide)) u64 64) u94 94),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z372,(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),Z372,Z372⟩,⟨Z1207,(zp true [25,26,28] [] 0 0 (by decide)),Z1207,Z1207⟩,⟨Z2020,(R (zp false [6,51,57] [] 0 0 (by decide)) u52 52),Z2020,Z2020⟩,(R (zl 61 0 [60,63,57,53,29] (by decide)) u64 64)⟩,⟨⟨(R u16 Z685 16),(R (R (zp true [11,21,22] [] 0 0 (by decide)) u12 12) u76 76),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1342,(zp false [20,23] [40] 1 0 (by decide)),Z1342,Z1342⟩,⟨bk45.2.1.1.1.1,(zp false [17,24,30] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(zb 17 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 53 2 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z1025,(R (zp true [13,22,28] [] 0 0 (by decide)) u78 78),Z1025,Z1025⟩,⟨Z1575,(R (R (zp false [3,29,51] [] 0 0 (by decide)) u52 52) u94 94),Z1575,Z1575⟩,⟨(R (R (R Z2680 u100 100) u120 120) u124 124),(zp false [23,24,39] [] 0 0 (by decide)),(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R (R Z2680 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R Z298 u78 78),(R (zp true [13,25] [16] 1 0 (by decide)) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1149,(zp true [14,37,61] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨(R Z1778 u100 100),(R (zp false [5,29,39] [] 0 0 (by decide)) u94 94),(R Z1778 u100 100),(R Z1778 u100 100)⟩,⟨Z2989,(R (R (zp false [29,57,63] [] 0 0 (by decide)) u64 64) u94 94),Z2989,Z2989⟩⟩,⟨⟨Z406,(zp true [7,22,31] [] 0 0 (by decide)),Z406,Z406⟩,⟨Z1230,(zp true [25,61,62] [] 0 0 (by decide)),Z1230,Z1230⟩,⟨(R u56 (R u36 Z2055 36) 56),(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),(R u56 (R u36 Z2055 36) 56),(R u56 (R u36 Z2055 36) 56)⟩,(zu 62 1 [63,60,58] (by decide))⟩,⟨⟨(R u16 Z785 16),(R (R (zp true [11,22,41] [] 0 0 (by decide)) u12 12) u76 76),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u92 Z1388 92),(R (zp false [24,29] [40] 1 0 (by decide)) u94 94),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨bk45.2.1.2.1.1,(R (zp false [17,33,63] [] 0 0 (by decide)) u64 64),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,(zb 23 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(m.conC 8 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1065,(R (zp true [13,26,37] [] 0 0 (by decide)) u78 78),Z1065,Z1065⟩,⟨Z1592,(R (zp false [3,57,63] [] 0 0 (by decide)) u64 64),Z1592,Z1592⟩,⟨(R u56 Z2750 56),(zp false [23,33,39] [] 0 0 (by decide)),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z335,(zp true [21,37] [32] 0 1 (by decide)),Z335,Z335⟩,⟨Z1167,(zp true [19,28,38] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨(R (R (R u36 Z1863 36) u44 44) u52 52),(R (zp false [5,53,54] [] 0 0 (by decide)) u118 118),(R (R (R u36 Z1863 36) u44 44) u52 52),(R (R (R u36 Z1863 36) u44 44) u52 52)⟩,⟨bk107.2.2.2.1.1,(R (zp false [33,54,63] [] 0 0 (by decide)) u64 64),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨Z495,(R (R (R (zp true [11,13,25] [] 0 0 (by decide)) u12 12) u76 76) u78 78),Z495,Z495⟩,⟨Z1270,(zp true [31,37,61] [] 0 0 (by decide)),Z1270,Z1270⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [9,30,63] [] 0 0 (by decide)) u64 64),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,(R (R (zl 63 1 [62,61,59,55,31] (by decide)) u120 120) u124 124)⟩,⟨⟨Z908,(R (R (zp true [11,26,61] [] 0 0 (by decide)) u12 12) u76 76),Z908,Z908⟩,⟨(R (R u92 (R Z1464 u76 76) 92) u124 124),(zp false [3,5,6] [] 0 0 (by decide)),(R (R u92 (R Z1464 u76 76) 92) u124 124),(R (R u92 (R Z1464 u76 76) 92) u124 124)⟩,⟨bk49.1.1.2.2.2.2,(R (R (zp false [18,29,51] [] 0 0 (by decide)) u52 52) u94 94),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,(zb 29 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 37 0 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z962,(R (R (zp true [11,41,61] [] 0 0 (by decide)) u12 12) u76 76),Z962,Z962⟩,⟨(R Z1517 u94 94),(zp false [3,17,20] [] 0 0 (by decide)),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [20,23,63] [] 0 0 (by decide)) u64 64),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(R (R (zp true [7,11] [32] 0 0 (by decide)) u12 12) u76 76),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1100,(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),Z1100,Z1100⟩,⟨Z1615,(R (zp false [5,17,51] [] 0 0 (by decide)) u52 52),Z1615,Z1615⟩,⟨(R Z2837 u120 120),(R (R (zp false [24,29,53] [] 0 0 (by decide)) u94 94) u118 118),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨(R u16 Z358 16),(R (R (zp true [7,11,19] [] 0 0 (by decide)) u12 12) u76 76),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1192,(zp true [22,25,28] [] 0 0 (by decide)),Z1192,Z1192⟩,⟨Z1973,(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),Z1973,Z1973⟩,bk109.2.2.1.2.2.2⟩,⟨⟨bk45.1.1.1.1.2.1,(R (R (zp true [11,14,62] [] 0 0 (by decide)) u12 12) u76 76),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1314,(zp false [9,24] [40] 1 0 (by decide)),Z1314,Z1314⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [17,20,53] [] 0 0 (by decide)) u118 118),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(zb 9 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 42 0 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1001,(R (zp true [13,19,28] [] 0 0 (by decide)) u78 78),Z1001,Z1001⟩,⟨Z1535,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),Z1535,Z1535⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [20,33,51] [] 0 0 (by decide)) u52 52),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z273,(R (R (zp true [11,28] [32] 0 1 (by decide)) u12 12) u76 76),Z273,Z273⟩,⟨Z1121,(zp true [14,26,28] [] 0 0 (by decide)),Z1121,Z1121⟩,⟨Z1660,(zp false [5,23,30] [] 0 0 (by decide)),Z1660,Z1660⟩,⟨bk113.2.2.2.2.2.2,(R (R (zp false [29,33,63] [] 0 0 (by decide)) u64 64) u94 94),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z383,(R (zp true [7,13,28] [] 0 0 (by decide)) u78 78),Z383,Z383⟩,⟨(R u56 Z1211 56),(zp true [25,28,61] [] 0 0 (by decide)),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z2032,(zp false [9,17,30] [] 0 0 (by decide)),Z2032,Z2032⟩,(zu 61 1 [60,63,57] (by decide))⟩,⟨⟨(R u16 Z729 16),(R (R (zp true [11,21,31] [] 0 0 (by decide)) u12 12) u76 76),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u92 Z1349 92),(zp false [20,33] [40] 1 0 (by decide)),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u45 Z2312 45),(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(zb 18 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 55 1 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R u92 Z1029 92),(R (zp true [13,22,41] [] 0 0 (by decide)) u78 78),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1579,(R (zp false [3,30,51] [] 0 0 (by decide)) u52 52),Z1579,Z1579⟩,⟨bk49.2.2.1.2.1,(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z309,(R (zp true [13,31] [16] 1 0 (by decide)) u78 78),Z309,Z309⟩,⟨Z1154,(zp true [14,41,62] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨Z1782,(R (zp false [5,29,57] [] 0 0 (by decide)) u94 94),Z1782,Z1782⟩,⟨(R Z2993 u124 124),(R (R (zp false [30,51,53] [] 0 0 (by decide)) u52 52) u118 118),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [7,26,62] [] 0 0 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1238,(zp true [26,31,62] [] 0 0 (by decide)),Z1238,Z1238⟩,⟨(R u56 Z2065 56),(zp false [9,23,57] [] 0 0 (by decide)),(R u56 Z2065 56),(R u56 Z2065 56)⟩,(zu 62 1 [63,58,30] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (zp true [11,25,28] [] 0 0 (by decide)) u12 12) u76 76),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R u92 Z1393 92),(zp false [24,57] [40] 1 0 (by decide)),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (R (zp false [17,51,53] [] 0 0 (by decide)) u52 52) u118 118),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 24 1 (by decide))⟩⟩,⟨⟨⟨(R u36 Z160 36),(m.conC 0 (by decide)),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1071,(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),Z1071,Z1071⟩,⟨Z1599,(R (zp false [5,6,51] [] 0 0 (by decide)) u52 52),Z1599,Z1599⟩,⟨(R u56 Z2791 56),(R (zp false [23,39,51] [] 0 0 (by decide)) u52 52),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z342,(zp true [25,31] [16] 1 0 (by decide)),Z342,Z342⟩,⟨Z1176,(zp true [19,31,38] [] 0 0 (by decide)),Z1176,Z1176⟩,⟨bk109.1.1.2.2.1,(zp false [6,9,54] [] 0 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨bk107.2.2.1.2.2.1,(R (R (zp false [39,51,63] [] 0 0 (by decide)) u52 52) u64 64),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R (R (R (zp true [11,13,37] [] 0 0 (by decide)) u12 12) u76 76) u78 78),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1281,(zp true [31,41,62] [] 0 0 (by decide)),Z1281,Z1281⟩,⟨(R Z2177 u44 44),(R (zp false [9,39,51] [] 0 0 (by decide)) u52 52),(R Z2177 u44 44),(R Z2177 u44 44)⟩,(zb 0 4 (by decide))⟩,⟨⟨Z923,(R (R (zp true [11,28,38] [] 0 0 (by decide)) u12 12) u76 76),Z923,Z923⟩,⟨Z1468,(zp false [3,5,30] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨bk113.1.1.1.2.2.1,(zp false [18,30,54] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 30 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 37 4 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z971,(R (zp true [13,14,21] [] 0 0 (by decide)) u78 78),Z971,Z971⟩,⟨Z1522,(zp false [3,17,39] [] 0 0 (by decide)),Z1522,Z1522⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [20,24,63] [] 0 0 (by decide)) u64 64),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zp true [7,22] [32] 0 1 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1104,(zp true [14,19,22] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨Z1620,(R (zp false [5,18,51] [] 0 0 (by decide)) u52 52),Z1620,Z1620⟩,⟨(R u56 Z2850 56),(R (zp false [24,30,63] [] 0 0 (by decide)) u64 64),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u16 Z362 16),(R (R (zp true [7,11,26] [] 0 0 (by decide)) u12 12) u76 76),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1196,(zp true [22,26,31] [] 0 0 (by decide)),Z1196,Z1196⟩,⟨(R Z1991 u110 110),(R (R (zp false [6,29,63] [] 0 0 (by decide)) u64 64) u94 94),(R Z1991 u110 110),(R Z1991 u110 110)⟩,bk109.2.2.1.2.2.1⟩,⟨⟨bk109.1.1.1.1.1,(R (R (zp true [11,19,26] [] 0 0 (by decide)) u12 12) u76 76),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1324,(zp false [17,20] [40] 1 0 (by decide)),Z1324,Z1324⟩,⟨bk107.1.2.2.1.2.2,(zp false [17,23,30] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(zb 13 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 44 1 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨(R u92 Z1017 92),(R (zp true [13,21,25] [] 0 0 (by decide)) u78 78),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1539,(R (zp false [3,23,53] [] 0 0 (by decide)) u118 118),Z1539,Z1539⟩,⟨bk113.2.1.1.2.2.2,(R (R (zp false [20,51,53] [] 0 0 (by decide)) u52 52) u118 118),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z285,(R (R (zp true [11,37] [32] 0 1 (by decide)) u12 12) u76 76),Z285,Z285⟩,⟨Z1133,(zp true [14,28,41] [] 0 0 (by decide)),Z1133,Z1133⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp false [5,23,53] [] 0 0 (by decide)) u118 118),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨(R u60 Z2958 60),(R (R (R (zp false [29,51,53] [] 0 0 (by decide)) u52 52) u94 94) u118 118),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z391,(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),Z391,Z391⟩,⟨(R u56 Z1216 56),(zp true [25,31,41] [] 0 0 (by decide)),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R Z2044 u111 111),(zp false [9,17,57] [] 0 0 (by decide)),(R Z2044 u111 111),(R Z2044 u111 111)⟩,(R (R (R (zl 61 1 [60,57,53,45,29] (by decide)) u94 94) u110 110) u118 118)⟩,⟨⟨Z764,(R (R (zp true [11,21,61] [] 0 0 (by decide)) u12 12) u76 76),Z764,Z764⟩,⟨Z1371,(zp false [20,57] [40] 1 0 (by decide)),Z1371,Z1371⟩,⟨bk109.1.2.1.2.1,(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zb 20 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 55 4 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R u92 Z1033 92),(R (zp true [13,25,31] [] 0 0 (by decide)) u78 78),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z1583,(zp false [3,39,54] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨bk113.2.1.2.2.2.2,(R (R (zp false [23,29,53] [] 0 0 (by decide)) u94 94) u118 118),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z323,(R (zp true [13,38] [16] 1 0 (by decide)) u78 78),Z323,Z323⟩,⟨Z1159,(zp true [19,22,38] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨bk107.1.2.1.1.1,(R (zp false [5,33,51] [] 0 0 (by decide)) u52 52),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨(R Z2998 u124 124),(R (zp false [30,54,63] [] 0 0 (by decide)) u64 64),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z455,(zp true [7,28,62] [] 0 0 (by decide)),Z455,Z455⟩,⟨(R Z1249 u120 120),(zp true [28,31,38] [] 0 0 (by decide)),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u112 Z2084 112),(zp false [9,24,57] [] 0 0 (by decide)),(R u112 Z2084 112),(R u112 Z2084 112)⟩,(R (zl 62 1 [63,60,58,46,30] (by decide)) u111 111)⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (zp true [11,25,41] [] 0 0 (by decide)) u12 12) u76 76),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1412,(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),Z1412,Z1412⟩,⟨(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112),(R (zp false [17,53,54] [] 0 0 (by decide)) u118 118),(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112)⟩,(zb 26 1 (by decide))⟩⟩,⟨⟨⟨(R Z188 u76 76),(m.conC 7 (by decide)),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1082,(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),Z1082,Z1082⟩,⟨Z1603,(zp false [5,9,23] [] 0 0 (by decide)),Z1603,Z1603⟩,⟨(R u56 Z2796 56),(R (zp false [23,39,63] [] 0 0 (by decide)) u64 64),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z346,(zp true [31,38] [16] 1 0 (by decide)),Z346,Z346⟩,⟨Z1180,(zp true [19,61,62] [] 0 0 (by decide)),Z1180,Z1180⟩,⟨Z1939,(R (zp false [6,17,53] [] 0 0 (by decide)) u118 118),Z1939,Z1939⟩,⟨(R u60 (R (R (R Z3076 u28 28) u44 44) u52 52) 60),(R (R (R (zp false [51,53,63] [] 0 0 (by decide)) u52 52) u64 64) u118 118),(R u60 (R (R (R Z3076 u28 28) u44 44) u52 52) 60),(R u60 (R (R (R Z3076 u28 28) u44 44) u52 52) 60)⟩⟩,⟨⟨Z512,(R (R (R (zp true [11,13,62] [] 0 0 (by decide)) u12 12) u76 76) u78 78),Z512,Z512⟩,⟨Z1287,(zp false [3,20] [40] 1 0 (by decide)),Z1287,Z1287⟩,⟨(R Z2202 u110 110),(R (R (zp false [9,51,63] [] 0 0 (by decide)) u52 52) u64 64),(R Z2202 u110 110),(R Z2202 u110 110)⟩,(zb 3 0 (by decide))⟩,⟨⟨Z928,(R (R (zp true [11,31,37] [] 0 0 (by decide)) u12 12) u76 76),Z928,Z928⟩,⟨Z1488,(R (zp false [3,5,53] [] 0 0 (by decide)) u118 118),Z1488,Z1488⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [18,51,54] [] 0 0 (by decide)) u52 52),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.2.2,(zb 33 3 (by decide)),bk1.1.1.1.1.2.2,bk1.1.1.1.1.2.2⟩,⟨Z934,(R (R (zp true [11,37,38] [] 0 0 (by decide)) u12 12) u76 76),Z934,Z934⟩,⟨Z1507,(zp false [3,6,39] [] 0 0 (by decide)),Z1507,Z1507⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(zb 62 0 (by decide)),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1093,(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),Z1093,Z1093⟩,⟨Z1608,(zp false [5,17,20] [] 0 0 (by decide)),Z1608,Z1608⟩,⟨Z2830,(R (zp false [23,53,54] [] 0 0 (by decide)) u118 118),Z2830,Z2830⟩⟩,⟨⟨Z351,(zp true [37,41] [16] 1 0 (by decide)),Z351,Z351⟩,⟨Z1185,(zp true [21,25,61] [] 0 0 (by decide)),Z1185,Z1185⟩,⟨Z1964,(R (zp false [6,20,51] [] 0 0 (by decide)) u52 52),Z1964,Z1964⟩,⟨bk45.2.2.2.1.2.2,(R (R (zp false [53,57,63] [] 0 0 (by decide)) u64 64) u118 118),bk45.2.2.2.1.2.2,bk45.2.2.2.1.2.2⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (zp true [11,14,26] [] 0 0 (by decide)) u12 12) u76 76),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1302,(zp false [5,23] [40] 1 0 (by decide)),Z1302,Z1302⟩,⟨bk43.1.2.2.1.2.1,(R (zp false [17,18,51] [] 0 0 (by decide)) u52 52),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,(zb 6 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 38 4 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z985,(R (zp true [13,14,37] [] 0 0 (by decide)) u78 78),Z985,Z985⟩,⟨Z1527,(zp false [3,18,39] [] 0 0 (by decide)),Z1527,Z1527⟩,⟨bk113.1.2.2.2.2.2,(R (R (zp false [20,29,53] [] 0 0 (by decide)) u94 94) u118 118),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z263,(R (R (R (zp true [11,13] [16] 1 0 (by decide)) u12 12) u76 76) u78 78),Z263,Z263⟩,⟨Z1109,(zp true [14,19,61] [] 0 0 (by decide)),Z1109,Z1109⟩,⟨Z1627,(zp false [5,20,33] [] 0 0 (by decide)),Z1627,Z1627⟩,⟨(R (R u56 (R Z2865 u52 52) 56) u64 64),(R (R (zp false [29,30,53] [] 0 0 (by decide)) u94 94) u118 118),(R (R u56 (R Z2865 u52 52) 56) u64 64),(R (R u56 (R Z2865 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u16 Z368 16),(R (R (zp true [7,11,41] [] 0 0 (by decide)) u12 12) u76 76),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1201,(zp true [22,38,61] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨Z2006,(zp false [6,39,54] [] 0 0 (by decide)),Z2006,Z2006⟩,(zu 61 0 [57,53,29] (by decide))⟩,⟨⟨Z679,(R (R (zp true [11,19,41] [] 0 0 (by decide)) u12 12) u76 76),Z679,Z679⟩,⟨(R u92 Z1336 92),(R (zp false [17,29] [46] 0 0 (by decide)) u94 94),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R (R u107 Z2241 107) u111 111),(zp false [17,23,57] [] 0 0 (by decide)),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,(zb 17 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 48 2 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1022,(R (zp true [13,21,62] [] 0 0 (by decide)) u78 78),Z1022,Z1022⟩,⟨Z1572,(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),Z1572,Z1572⟩,⟨(R (R Z2677 u100 100) u120 120),(R (R (zp false [20,53,63] [] 0 0 (by decide)) u64 64) u118 118),(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩⟩,⟨⟨(R Z295 u78 78),(R (R (zp true [11,62] [32] 0 1 (by decide)) u12 12) u76 76),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R Z1146 u94 94) u118 118),(zp true [14,31,41] [] 0 0 (by decide)),(R (R Z1146 u94 94) u118 118),(R (R Z1146 u94 94) u118 118)⟩,⟨Z1756,(R (zp false [5,24,51] [] 0 0 (by decide)) u52 52),Z1756,Z1756⟩,⟨Z2978,(R (R (zp false [29,53,57] [] 0 0 (by decide)) u94 94) u118 118),Z2978,Z2978⟩⟩,⟨⟨(R Z403 u80 80),(zp true [7,19,31] [] 0 0 (by decide)),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1222,(zp true [25,38,61] [] 0 0 (by decide)),Z1222,Z1222⟩,⟨(R u36 Z2050 36),(R (zp false [9,20,53] [] 0 0 (by decide)) u118 118),(R u36 Z2050 36),(R u36 Z2050 36)⟩,(R (zl 62 0 [63,60,54,46,30] (by decide)) u64 64)⟩,⟨⟨(R Z776 u111 111),(R (R (zp true [11,22,31] [] 0 0 (by decide)) u12 12) u76 76),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R Z1384 u28 28),(zp false [23,39] [40] 1 0 (by decide)),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨bk45.2.1.2.2.2.1,(R (zp false [17,30,63] [] 0 0 (by decide)) u64 64),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,(zb 20 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 59 0 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1044,(R (zp true [13,25,62] [] 0 0 (by decide)) u78 78),Z1044,Z1044⟩,⟨Z1589,(R (zp false [3,51,57] [] 0 0 (by decide)) u52 52),Z1589,Z1589⟩,⟨(R u56 Z2746 56),(R (zp false [23,30,53] [] 0 0 (by decide)) u118 118),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z332,(R (zp true [13,62] [16] 1 0 (by decide)) u78 78),Z332,Z332⟩,⟨Z1164,(zp true [19,26,28] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨(R (R (R u36 Z1858 36) u44 44) u52 52),(R (zp false [5,51,54] [] 0 0 (by decide)) u52 52),(R (R (R u36 Z1858 36) u44 44) u52 52),(R (R (R u36 Z1858 36) u44 44) u52 52)⟩,⟨(R u60 bk43.2.2.2.1.2.1 60),(R (R (zp false [33,51,63] [] 0 0 (by decide)) u52 52) u64 64),(R u60 bk43.2.2.2.1.2.1 60),(R u60 bk43.2.2.2.1.2.1 60)⟩⟩,⟨⟨(R Z483 u12 12),(R (R (R (zp true [11,13,19] [] 0 0 (by decide)) u12 12) u76 76) u78 78),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1254,(zp true [28,38,61] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [9,29,57] [] 0 0 (by decide)) u94 94),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(zu 63 1 [62,61,31] (by decide))⟩,⟨⟨Z905,(R (R (zp true [11,26,37] [] 0 0 (by decide)) u12 12) u76 76),Z905,Z905⟩,⟨(R (R u92 Z1461 92) u124 124),(R (zp false [51,54] [40] 1 0 (by decide)) u52 52),(R (R u92 Z1461 92) u124 124),(R (R u92 Z1461 92) u124 124)⟩,⟨bk49.1.1.1.2.2.1,(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,(zb 28 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 35 2 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z958,(R (R (zp true [11,38,41] [] 0 0 (by decide)) u12 12) u76 76),Z958,Z958⟩,⟨(R Z1514 u94 94),(zp false [3,9,39] [] 0 0 (by decide)),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u113 Z2521 113),(R (zp false [20,23,53] [] 0 0 (by decide)) u118 118),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 62 3 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1097,(R (zp true [13,37,61] [] 0 0 (by decide)) u78 78),Z1097,Z1097⟩,⟨Z1612,(zp false [5,17,30] [] 0 0 (by decide)),Z1612,Z1612⟩,⟨(R Z2834 u120 120),(R (zp false [24,29,30] [] 0 0 (by decide)) u94 94),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u16 Z355 16),(zp true [41,61] [32] 0 1 (by decide)),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1189,(zp true [21,28,62] [] 0 0 (by decide)),Z1189,Z1189⟩,⟨Z1968,(R (zp false [6,23,53] [] 0 0 (by decide)) u118 118),Z1968,Z1968⟩,bk109.2.2.2.1.2.2⟩,⟨⟨Z618,(R (R (zp true [11,14,38] [] 0 0 (by decide)) u12 12) u76 76),Z618,Z618⟩,⟨Z1307,(zp false [5,57] [40] 1 0 (by decide)),Z1307,Z1307⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(zb 8 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 41 3 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z990,(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),Z990,Z990⟩,⟨Z1531,(zp false [3,20,39] [] 0 0 (by decide)),Z1531,Z1531⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [20,30,51] [] 0 0 (by decide)) u52 52),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z270,(R (R (zp true [11,22] [32] 0 1 (by decide)) u12 12) u76 76),Z270,Z270⟩,⟨Z1113,(zp true [14,25,31] [] 0 0 (by decide)),Z1113,Z1113⟩,⟨(R (R Z1647 u28 28) u64 64),(zp false [5,20,57] [] 0 0 (by decide)),(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R u16 Z373 16),(R (zp true [7,13,22] [] 0 0 (by decide)) u78 78),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨(R u56 Z1208 56),(zp true [25,26,41] [] 0 0 (by decide)),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2021,(R (R (zp false [6,53,63] [] 0 0 (by decide)) u64 64) u118 118),Z2021,Z2021⟩,(R (zl 61 0 [60,63,57,45,29] (by decide)) u64 64)⟩,⟨⟨Z688,(R (R (zp true [11,21,25] [] 0 0 (by decide)) u12 12) u76 76),Z688,Z688⟩,⟨Z1343,(zp false [20,24] [40] 1 0 (by decide)),Z1343,Z1343⟩,⟨bk45.1.2.2.1.1,(zp false [17,24,39] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(zb 17 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 53 5 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨(R u92 Z1026 92),(R (zp true [13,22,31] [] 0 0 (by decide)) u78 78),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1576,(R (R (zp false [3,29,53] [] 0 0 (by decide)) u94 94) u118 118),Z1576,Z1576⟩,⟨Z2681,(R (zp false [23,24,51] [] 0 0 (by decide)) u52 52),Z2681,Z2681⟩⟩,⟨⟨(R Z299 u78 78),(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1151,(zp true [14,37,62] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨(R Z1779 u100 100),(R (R (zp false [5,29,51] [] 0 0 (by decide)) u52 52) u94 94),(R Z1779 u100 100),(R Z1779 u100 100)⟩,⟨Z2990,(R (zp false [30,33,51] [] 0 0 (by decide)) u52 52),Z2990,Z2990⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [7,25,31] [] 0 0 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1232,(zp true [26,28,31] [] 0 0 (by decide)),Z1232,Z1232⟩,⟨(R u36 Z2056 36),(zp false [9,23,39] [] 0 0 (by decide)),(R u36 Z2056 36),(R u36 Z2056 36)⟩,(zu 62 1 [63,60,54] (by decide))⟩,⟨⟨(R u16 Z791 16),(R (R (zp true [11,22,61] [] 0 0 (by decide)) u12 12) u76 76),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u92 Z1389 92),(zp false [24,33] [40] 1 0 (by decide)),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨bk45.2.2.1.2.1,(R (zp false [17,39,51] [] 0 0 (by decide)) u52 52),bk45.2.2.1.2.1,bk45.2.2.1.2.1⟩,(zb 23 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 59 3 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1067,(R (zp true [13,26,38] [] 0 0 (by decide)) u78 78),Z1067,Z1067⟩,⟨Z1593,(zp false [5,6,17] [] 0 0 (by decide)),Z1593,Z1593⟩,⟨Z2754,(R (zp false [23,33,51] [] 0 0 (by decide)) u52 52),Z2754,Z2754⟩⟩,⟨⟨Z336,(zp true [22,28] [32] 0 0 (by decide)),Z336,Z336⟩,⟨Z1168,(zp true [19,28,41] [] 0 0 (by decide)),Z1168,Z1168⟩,⟨Z1890,(R (zp false [5,53,57] [] 0 0 (by decide)) u118 118),Z1890,Z1890⟩,⟨bk107.2.2.1.2.2.2,(R (R (zp false [39,51,53] [] 0 0 (by decide)) u52 52) u118 118),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z505,(R (R (R (zp true [11,13,26] [] 0 0 (by decide)) u12 12) u76 76) u78 78),Z505,Z505⟩,⟨Z1275,(zp true [31,37,62] [] 0 0 (by decide)),Z1275,Z1275⟩,⟨Z2155,(R (zp false [9,33,51] [] 0 0 (by decide)) u52 52),Z2155,Z2155⟩,(m.conC 0 (by decide))⟩,⟨⟨Z920,(R (R (zp true [11,26,62] [] 0 0 (by decide)) u12 12) u76 76),Z920,Z920⟩,⟨(R (R u92 (R Z1465 u76 76) 92) u124 124),(zp false [3,5,17] [] 0 0 (by decide)),(R (R u92 (R Z1465 u76 76) 92) u124 124),(R (R u92 (R Z1465 u76 76) 92) u124 124)⟩,⟨bk49.1.2.1.1.2.1,(R (R (zp false [18,29,53] [] 0 0 (by decide)) u94 94) u118 118),bk49.1.2.1.1.2.1,bk49.1.2.1.1.2.1⟩,(zb 29 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 37 1 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z967,(R (R (zp true [11,41,62] [] 0 0 (by decide)) u12 12) u76 76),Z967,Z967⟩,⟨Z1518,(zp false [3,17,23] [] 0 0 (by decide)),Z1518,Z1518⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [20,24,29] [] 0 0 (by decide)) u94 94),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(R (R (zp true [7,11] [32] 0 1 (by decide)) u12 12) u76 76),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1101,(R (zp true [13,41,61] [] 0 0 (by decide)) u78 78),Z1101,Z1101⟩,⟨Z1616,(R (zp false [5,17,53] [] 0 0 (by decide)) u118 118),Z1616,Z1616⟩,⟨(R Z2838 u120 120),(R (zp false [24,29,54] [] 0 0 (by decide)) u94 94),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨Z359,(R (R (zp true [7,11,21] [] 0 0 (by decide)) u12 12) u76 76),Z359,Z359⟩,⟨Z1193,(zp true [22,25,31] [] 0 0 (by decide)),Z1193,Z1193⟩,⟨Z1976,(R (R (zp false [6,29,51] [] 0 0 (by decide)) u52 52) u94 94),Z1976,Z1976⟩,bk109.2.2.2.2.2.2⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (zp true [11,19,21] [] 0 0 (by decide)) u12 12) u76 76),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1315,(R (zp false [9,29] [40] 1 0 (by decide)) u94 94),Z1315,Z1315⟩,⟨bk107.2.1.1.1.1,(zp false [17,20,54] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(zb 13 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 42 1 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨(R (R Z1011 u28 28) u52 52),(R (zp true [13,19,38] [] 0 0 (by decide)) u78 78),(R (R Z1011 u28 28) u52 52),(R (R Z1011 u28 28) u52 52)⟩,⟨Z1536,(zp false [3,23,30] [] 0 0 (by decide)),Z1536,Z1536⟩,⟨bk113.2.1.2.1.1,(R (zp false [20,33,63] [] 0 0 (by decide)) u64 64),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z276,(R (R (zp true [11,31] [16] 1 0 (by decide)) u12 12) u76 76),Z276,Z276⟩,⟨Z1122,(zp true [14,26,31] [] 0 0 (by decide)),Z1122,Z1122⟩,⟨(R u92 Z1669 92),(zp false [5,23,33] [] 0 0 (by decide)),(R u92 Z1669 92),(R u92 Z1669 92)⟩,⟨Z2942,(R (R (zp false [29,39,51] [] 0 0 (by decide)) u52 52) u94 94),Z2942,Z2942⟩⟩,⟨⟨Z385,(R (zp true [7,13,31] [] 0 0 (by decide)) u78 78),Z385,Z385⟩,⟨Z1213,(zp true [25,28,62] [] 0 0 (by decide)),Z1213,Z1213⟩,⟨Z2038,(zp false [9,17,39] [] 0 0 (by decide)),Z2038,Z2038⟩,(R (R (zl 61 1 [60,63,57,53,45] (by decide)) u110 110) u118 118)⟩,⟨⟨(R u16 Z732 16),(R (R (zp true [11,21,37] [] 0 0 (by decide)) u12 12) u76 76),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1353,(R (zp false [20,51] [40] 1 0 (by decide)) u52 52),Z1353,Z1353⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zb 18 3 (by decide))⟩⟩,⟨⟨⟨Z88,(zb 55 2 (by decide)),Z88,Z88⟩,⟨(R u92 Z1030 92),(R (zp true [13,22,61] [] 0 0 (by decide)) u78 78),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1580,(zp false [3,33,39] [] 0 0 (by decide)),Z1580,Z1580⟩,⟨bk113.2.2.2.1.1,(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z310,(R (zp true [13,31] [32] 0 1 (by decide)) u78 78),Z310,Z310⟩,⟨Z1155,(zp true [14,61,62] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨(R u43 (R u36 Z1789 36) 43),(R (R (zp false [5,29,63] [] 0 0 (by decide)) u64 64) u94 94),(R u43 (R u36 Z1789 36) 43),(R u43 (R u36 Z1789 36) 43)⟩,⟨(R Z2994 u124 124),(R (zp false [30,51,54] [] 0 0 (by decide)) u52 52),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [7,28,31] [] 0 0 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1239,(zp true [26,37,61] [] 0 0 (by decide)),Z1239,Z1239⟩,⟨(R u56 (R u36 Z2068 36) 56),(R (zp false [9,24,29] [] 0 0 (by decide)) u94 94),(R u56 (R u36 Z2068 36) 56),(R u56 (R u36 Z2068 36) 56)⟩,(zu 62 1 [63,54,30] (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (R (zp true [11,25,31] [] 0 0 (by decide)) u12 12) u76 76),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R u92 Z1394 92),(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u112 Z2478 112),(R (zp false [17,51,54] [] 0 0 (by decide)) u52 52),(R u112 Z2478 112),(R u112 Z2478 112)⟩,(zb 24 2 (by decide))⟩⟩,⟨⟨⟨(R Z162 u12 12),(m.conC 1 (by decide)),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1072,(R (zp true [13,28,31] [] 0 0 (by decide)) u78 78),Z1072,Z1072⟩,⟨Z1600,(R (zp false [5,6,53] [] 0 0 (by decide)) u118 118),Z1600,Z1600⟩,⟨(R u56 Z2793 56),(R (zp false [23,39,53] [] 0 0 (by decide)) u118 118),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨Z343,(zp true [28,31] [16] 1 0 (by decide)),Z343,Z343⟩,⟨Z1177,(zp true [19,31,62] [] 0 0 (by decide)),Z1177,Z1177⟩,⟨bk109.1.1.2.1.2,(zp false [6,17,20] [] 0 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨(R Z3047 u124 124),(R (zp false [39,53,54] [] 0 0 (by decide)) u118 118),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R Z509 u76 76),(R (R (R (zp true [11,13,38] [] 0 0 (by decide)) u12 12) u76 76) u78 78),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1283,(zp true [31,61,62] [] 0 0 (by decide)),Z1283,Z1283⟩,⟨(R Z2178 u44 44),(zp false [9,39,54] [] 0 0 (by decide)),(R Z2178 u44 44),(R Z2178 u44 44)⟩,(m.conC 4 (by decide))⟩,⟨⟨Z924,(R (R (zp true [11,28,41] [] 0 0 (by decide)) u12 12) u76 76),Z924,Z924⟩,⟨Z1471,(zp false [3,5,33] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [18,30,63] [] 0 0 (by decide)) u64 64),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 31 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 38 0 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z979,(R (zp true [13,14,22] [] 0 0 (by decide)) u78 78),Z979,Z979⟩,⟨Z1523,(R (zp false [3,17,51] [] 0 0 (by decide)) u52 52),Z1523,Z1523⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(zp true [7,26] [16] 1 0 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1105,(zp true [14,19,26] [] 0 0 (by decide)),Z1105,Z1105⟩,⟨Z1621,(zp false [5,20,23] [] 0 0 (by decide)),Z1621,Z1621⟩,⟨(R u56 Z2856 56),(R (R (zp false [24,51,53] [] 0 0 (by decide)) u52 52) u118 118),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u16 Z364 16),(R (R (zp true [7,11,28] [] 0 0 (by decide)) u12 12) u76 76),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1197,(zp true [22,28,31] [] 0 0 (by decide)),Z1197,Z1197⟩,⟨(R (R Z1993 u110 110) u118 118),(zp false [6,30,54] [] 0 0 (by decide)),(R (R Z1993 u110 110) u118 118),(R (R Z1993 u110 110) u118 118)⟩,bk109.2.2.1.2.1⟩,⟨⟨bk109.1.1.1.2.2.2,(R (R (zp true [11,19,28] [] 0 0 (by decide)) u12 12) u76 76),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1325,(zp false [17,23] [40] 1 0 (by decide)),Z1325,Z1325⟩,⟨bk107.1.2.2.1.1,(zp false [17,23,33] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(zb 14 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 44 4 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1018,(R (zp true [13,21,28] [] 0 0 (by decide)) u78 78),Z1018,Z1018⟩,⟨Z1540,(zp false [3,23,54] [] 0 0 (by decide)),Z1540,Z1540⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [20,51,57] [] 0 0 (by decide)) u52 52),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z286,(R (R (zp true [11,38] [32] 0 1 (by decide)) u12 12) u76 76),Z286,Z286⟩,⟨(R Z1142 u94 94),(zp true [14,28,61] [] 0 0 (by decide)),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [5,23,54] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨(R u60 Z2959 60),(R (R (zp false [29,51,54] [] 0 0 (by decide)) u52 52) u94 94),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z392,(zp true [7,14,26] [] 0 0 (by decide)),Z392,Z392⟩,⟨(R u56 Z1217 56),(zp true [25,31,61] [] 0 0 (by decide)),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R Z2046 u111 111),(zp false [9,18,54] [] 0 0 (by decide)),(R Z2046 u111 111),(R Z2046 u111 111)⟩,(R (R (R (zl 61 1 [63,57,53,45,29] (by decide)) u94 94) u110 110) u118 118)⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R (R (zp true [11,21,62] [] 0 0 (by decide)) u12 12) u76 76),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1374,(R (zp false [20,63] [40] 1 0 (by decide)) u64 64),Z1374,Z1374⟩,⟨bk109.1.2.1.1.2,(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zb 20 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 57 0 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1034,(R (zp true [13,25,37] [] 0 0 (by decide)) u78 78),Z1034,Z1034⟩,⟨Z1584,(zp false [3,39,57] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z325,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),Z325,Z325⟩,⟨Z1160,(zp true [19,22,62] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨(R Z1833 u100 100),(R (zp false [5,33,53] [] 0 0 (by decide)) u118 118),(R Z1833 u100 100),(R Z1833 u100 100)⟩,⟨Z2999,(R (zp false [33,39,51] [] 0 0 (by decide)) u52 52),Z2999,Z2999⟩⟩,⟨⟨Z459,(zp true [7,31,37] [] 0 0 (by decide)),Z459,Z459⟩,⟨(R Z1250 u120 120),(zp true [28,31,61] [] 0 0 (by decide)),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u112 Z2090 112),(R (zp false [9,29,30] [] 0 0 (by decide)) u94 94),(R u112 Z2090 112),(R u112 Z2090 112)⟩,(R (zl 62 1 [63,60,54,46,30] (by decide)) u111 111)⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [11,25,61] [] 0 0 (by decide)) u12 12) u76 76),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R u92 Z1440 92),(R (zp false [30,51] [40] 1 0 (by decide)) u52 52),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112),(R (zp false [17,53,57] [] 0 0 (by decide)) u118 118),(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112)⟩,(zb 26 2 (by decide))⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(zb 61 2 (by decide)),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1083,(R (zp true [13,28,61] [] 0 0 (by decide)) u78 78),Z1083,Z1083⟩,⟨Z1604,(R (zp false [5,9,29] [] 0 0 (by decide)) u94 94),Z1604,Z1604⟩,⟨(R u56 Z2797 56),(R (R (zp false [23,51,53] [] 0 0 (by decide)) u52 52) u118 118),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z347,(zp true [31,41] [32] 0 1 (by decide)),Z347,Z347⟩,⟨Z1181,(zp true [21,25,28] [] 0 0 (by decide)),Z1181,Z1181⟩,⟨Z1943,(R (zp false [6,17,63] [] 0 0 (by decide)) u64 64),Z1943,Z1943⟩,⟨(R (R u60 (R (R (R Z3077 u28 28) u44 44) u52 52) 60) u64 64),(R (zp false [51,54,57] [] 0 0 (by decide)) u52 52),(R (R u60 (R (R (R Z3077 u28 28) u44 44) u52 52) 60) u64 64),(R (R u60 (R (R (R Z3077 u28 28) u44 44) u52 52) 60) u64 64)⟩⟩,⟨⟨bk43.1.1.2.1.2.1,(R (R (zp true [11,14,19] [] 0 0 (by decide)) u12 12) u76 76),bk43.1.1.2.1.2.1,bk43.1.1.2.1.2.1⟩,⟨Z1292,(R (zp false [3,51] [40] 1 0 (by decide)) u52 52),Z1292,Z1292⟩,⟨(R Z2203 u110 110),(R (R (zp false [9,53,63] [] 0 0 (by decide)) u64 64) u118 118),(R Z2203 u110 110),(R Z2203 u110 110)⟩,(zb 5 0 (by decide))⟩,⟨⟨Z930,(R (R (zp true [11,31,38] [] 0 0 (by decide)) u12 12) u76 76),Z930,Z930⟩,⟨Z1489,(zp false [3,5,54] [] 0 0 (by decide)),Z1489,Z1489⟩,⟨bk113.1.1.2.2.1,(R (zp false [18,51,57] [] 0 0 (by decide)) u52 52),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 31 5 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
