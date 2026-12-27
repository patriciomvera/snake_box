import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s26921 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878294295977984016) (lf 57349) (lf 57349)) (node (lf 125906229502117) (lf 864790088797028380) (lf 125906229502117) (lf 125906229502117)) (node (lf 15503843527) (lf 1044912086343876620) (lf 15503843527) (lf 15503843527)) (lf 17114718415)) (node (node (lf 79791760605869319544422404) (lf 810742501865848876) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 59926403964941) (lf 9371873817837565493278) (lf 59926403964941) (lf 59926403964941)) (node (lf 130855776895118) (lf 8560081973902582349860) (lf 130855776895118) (lf 130855776895118)) (lf 17181917428)) (node (node (lf 13892722831) (lf 954842291477118992) (lf 13892722831) (lf 13892722831)) (node (lf 106114751766697) (lf 9371864829330008408128) (lf 106114751766697) (lf 106114751766697)) (node (lf 778267) (lf 107763951239216) (lf 778267) (lf 778267)) (lf 3473693)) (node (node (lf 10671546515) (lf 1144001175226662936) (lf 10671546515) (lf 10671546515)) (node (lf 35738356244511) (lf 91268592222216) (lf 35738356244511) (lf 35738356244511)) (node (lf 16443547845) (lf 17181868148) (lf 16443547845) (lf 16443547845)) (lf 3457357))) (node (node (node (lf 1335443) (lf 107213658325016) (lf 1335443) (lf 1335443)) (node (lf 57727112241161) (lf 954873077803057180) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595147973) (lf 12349194254) (lf 128106595147973) (lf 128106595147973)) (lf 1657384043480219696)) (node (node (lf 1006739467) (lf 1144013272338382900) (lf 1006739467) (lf 1006739467)) (node (lf 792728653582860428) (lf 9371864816135868874792) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1728707) (lf 855774094523088932) (lf 1728707) (lf 1728707)) (lf 1153061709118554302)) (node (node (lf 44533509398541) (lf 6862963493724590800912) (lf 44533509398541) (lf 44533509398541)) (node (lf 1089973376418857106) (lf 14161313828) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 6241820701) (lf 101167015788594) (lf 6241820701) (lf 6241820701)) (lf 3227943)) (node (node (lf 10671579275) (lf 918833285130780696) (lf 10671579275) (lf 10671579275)) (node (lf 17114325151) (lf 9127460872) (lf 17114325151) (lf 17114325151)) (lf 1908841) (lf 3490135))) (node (node (node (lf 11074084997) (lf 102265520603164) (lf 11074084997) (lf 11074084997)) (node (lf 97318121808009) (lf 6862963501421172195358) (lf 97318121808009) (lf 97318121808009)) (node (lf 13758980235) (lf 93468420816916) (lf 13758980235) (lf 13758980235)) (lf 16443547861)) (node (node (lf 24740957921293) (lf 927848738507571264) (lf 24740957921293) (lf 24740957921293)) (node (lf 11476983951) (lf 7379535397975390371892) (lf 11476983951) (lf 11476983951)) (node (lf 778329) (lf 1071957877524906022) (lf 778329) (lf 778329)) (lf 3482023)) (node (node (lf 82814444134824463330082835) (lf 7527136352371890192400) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 828761849185206420) (lf 14161526846) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1925349) (lf 104465953325118) (lf 1925349) (lf 1925349)) (lf 3309875)) (node (node (lf 10551960982613777367054) (lf 927851479636181016) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 17248559289) (lf 639588118269378572) (lf 17248559289) (lf 17248559289)) (lf 7315742763) (lf 3457393))) (node (node (node (lf 13355786375) (lf 810734797835231262) (lf 13355786375) (lf 13355786375)) (node (lf 10994736873683535806474) (lf 7527109338470707314718) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 112713566560397) (lf 1044916484390387732) (lf 112713566560397) (lf 112713566560397)) (lf 8523833451)) (node (node (lf 112711552835717) (lf 810727101253746704) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941055115281) (lf 7379562422871689527354) (lf 26941055115281) (lf 26941055115281)) (node (lf 1108004269683425430) (lf 107763548586026) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3440913)) (node (node (lf 83418980840614172431630340) (lf 102258473926680) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 34638576115755) (lf 6493884492663606050824) (lf 34638576115755) (lf 34638576115755)) (node (lf 7852597349) (lf 13153992772) (lf 7852597349) (lf 7852597349)) (lf 3547567)) (node (node (lf 1351843) (lf 1144001175226662940) (lf 1351843) (lf 1351843)) (node (lf 125908377215173) (lf 8707655913298387664908) (lf 125908377215173) (lf 125908377215173)) (lf 15906726093) (lf 3359103)))) (node (node (node (node (lf 1106053) (lf 837748700024881168) (lf 1106053) (lf 1106053)) (node (lf 8412526037914533249156) (lf 1144013269854748700) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 40136939708425) (lf 90169483231246) (lf 40136939708425) (lf 40136939708425)) (lf 7449976881)) (node (node (lf 110510650499207) (lf 864785690951942188) (lf 110510650499207) (lf 110510650499207)) (node (lf 59926403915789) (lf 7084324435803647606824) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436465225) (lf 12349374500) (lf 5436465225) (lf 5436465225)) (lf 2089087)) (node (node (lf 13892706439) (lf 6641539514444890226704) (lf 13892706439) (lf 13892706439)) (node (lf 1466419) (lf 7822338331533634011208) (lf 1466419) (lf 1466419)) (node (lf 1007691) (lf 130853695766576) (lf 1007691) (lf 1007691)) (lf 3408159)) (node (node (lf 10330573011789929414664) (lf 954855485616750616) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 69823350956063) (lf 96766150443016) (lf 69823350956063) (lf 69823350956063)) (node (lf 7047274535) (lf 9003056050843736145988) (lf 7047274535) (lf 7047274535)) (lf 3440975))) (node (node (node (lf 872488965) (lf 105564055535640) (lf 872488965) (lf 872488965)) (node (lf 57727649128457) (lf 1144026463994478620) (lf 57727649128457) (lf 57727649128457)) (node (lf 128106595131529) (lf 9530114062) (lf 128106595131529) (lf 128106595131529)) (lf 16443662515)) (node (node (lf 10403029131) (lf 900827140340645946) (lf 10403029131) (lf 10403029131)) (node (lf 1062946280693858444) (lf 7822257251347178405932) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 64327135043605) (lf 1071946878650286116) (lf 64327135043605) (lf 64327135043605)) (lf 17249067201)) (node (node (lf 79724190736521) (lf 6862999522521609830416) (lf 79724190736521) (lf 79724190736521)) (node (lf 64324987412501) (lf 1071972720797663268) (lf 64324987412501) (lf 64324987412501)) (node (lf 778271) (lf 129754318340146) (lf 778271) (lf 778271)) (lf 3195179)) (node (node (lf 837756402512576650) (lf 864793387331960856) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 21475369022) (lf 134149546344456) (lf 21475369022) (lf 21475369022)) (lf 860201) (lf 3318163))) (node (node (node (lf 13221601413) (lf 109962102112284) (lf 13221601413) (lf 13221601413)) (node (lf 128104447385737) (lf 7600833264370896437278) (lf 128104447385737) (lf 128104447385737)) (node (lf 1679437) (lf 12349243412) (lf 1679437) (lf 1679437)) (lf 1103514964915290292)) (node (node (lf 42334217805837) (lf 1144021520621748288) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040419471) (lf 9371783757939645825076) (lf 16040419471) (lf 16040419471)) (node (lf 581655) (lf 127554489745446) (lf 581655) (lf 581655)) (lf 3211529)) (node (node (lf 10403111059) (lf 7822320286348798918672) (lf 10403111059) (lf 10403111059)) (node (lf 1098979476296204436) (lf 15570985064) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1925351) (lf 130854232637520) (lf 1925351) (lf 1925351)) (lf 3424567)) (node (node (lf 10671546511) (lf 1144026463994478616) (lf 10671546511) (lf 10671546511)) (node (lf 581699) (lf 7231790286609372577804) (lf 581699) (lf 581699)) (lf 16846266603) (lf 3309941))) (node (node (node (lf 11208417415) (lf 900809546275553310) (lf 11208417415) (lf 11208417415)) (node (lf 11611234443) (lf 7379562407478526738462) (lf 11611234443) (lf 11611234443)) (node (lf 112713499443340) (lf 1153052356423565332) (lf 112713499443340) (lf 112713499443340)) (lf 2056427)) (node (node (lf 918828891648401546) (lf 918813493921251344) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3288702993) (lf 9371810782835944980538) (lf 3288702993) (lf 3288702993)) (node (lf 5973385241) (lf 130853293113386) (lf 5973385241) (lf 5973385241)) (lf 3277077)) (node (node (lf 98966046916740) (lf 113254932381720) (lf 98966046916740) (lf 98966046916740)) (node (lf 105015911276699) (lf 6493893499862860808200) (lf 105015911276699) (lf 105015911276699)) (node (lf 7315693637) (lf 15570108496) (lf 7315693637) (lf 7315693637)) (lf 3260741)) (node (node (lf 1351717) (lf 864783491727163420) (lf 1351717) (lf 1351717)) (node (lf 117111747289221) (lf 101164465651724) (lf 117111747289221) (lf 117111747289221)) (lf 130307497500845) (lf 3473791)))) (node (node (node (node (lf 1597573) (lf 878307490117713936) (lf 1597573) (lf 1597573)) (node (lf 15503532199) (lf 927843783054671900) (lf 15503532199) (lf 15503532199)) (node (lf 44535120437257) (lf 93468018163726) (lf 44535120437257) (lf 44535120437257)) (lf 7315726417)) (node (node (lf 110512261111941) (lf 954870334929666092) (lf 110512261111941) (lf 110512261111941)) (node (lf 130304007577771) (lf 7084387486198430908456) (lf 130304007577771) (lf 130304007577771)) (node (lf 5436448785) (lf 104464611000356) (lf 5436448785) (lf 5436448785)) (lf 1720444884026638398)) (node (node (lf 9346855575561) (lf 9371657637358869921808) (lf 9346855575561) (lf 9346855575561)) (node (lf 92487031319405306755432466) (lf 14161117196) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1728715) (lf 1153025970023153712) (lf 1728715) (lf 1728715)) (lf 3522847)) (node (node (lf 1261056275853246472) (lf 864785690750451736) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 8523341855) (lf 97865662087176) (lf 8523341855) (lf 8523341855)) (node (lf 16577798375) (lf 1099005860212703312) (lf 16577798375) (lf 16577798375)) (lf 3375445))) (node (node (node (lf 1409392645) (lf 116561319460888) (lf 1409392645) (lf 1409392645)) (node (lf 92919941079177) (lf 6346436652957855711262) (lf 92919941079177) (lf 92919941079177)) (node (lf 1044945627757707400) (lf 1044913185855504398) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 2007157)) (node (node (lf 11476787339) (lf 1144021520219095098) (lf 11476787339) (lf 11476787339)) (node (lf 16040468651) (lf 7822284272944942678060) (lf 16040468651) (lf 16040468651)) (node (lf 102762974708232082422267924) (lf 96768163708966) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3195139)) (node (node (lf 97316511015049) (lf 7822230214356251344912) (lf 97316511015049) (lf 97316511015049)) (node (lf 101716973740181) (lf 14161412144) (lf 101716973740181) (lf 101716973740181)) (node (lf 876645) (lf 12752191550) (lf 876645) (lf 876645)) (lf 3391789)) (node (node (lf 1279072873654468628) (lf 954865381221548056) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 106115691389105) (lf 8560145008904202862600) (lf 106115691389105) (lf 106115691389105)) (lf 128108474212521) (lf 3309923))) (node (node (node (lf 1105927) (lf 113254932439068) (lf 1105927) (lf 1105927)) (node (lf 128105521160329) (lf 7084360459103108497438) (lf 128105521160329) (lf 128105521160329)) (node (lf 59928551661581) (lf 9932767252) (lf 59928551661581) (lf 59928551661581)) (lf 206715971502168)) (node (node (lf 81000834017453136398098442) (lf 954875284275494988) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 855780697633505422) (lf 7822284277342989189172) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 2023641) (lf 1044926379995037734) (lf 2023641) (lf 2023641)) (lf 3195149)) (node (node (lf 1220629) (lf 9371864802941729341456) (lf 1220629) (lf 1220629)) (node (lf 170428463366166) (lf 2097363) (lf 170428463366166) (lf 170428463366166)) (node (lf 1990891) (lf 140753059119208) (lf 1990891) (lf 1990891)) (lf 3391803)) (node (node (lf 1302673) (lf 774706000279355420) (lf 1302673) (lf 1302673)) (node (lf 1613893) (lf 8707601870102859120652) (lf 1613893) (lf 1613893)) (lf 16040943819) (lf 3424633))) (node (node (node (lf 40133852209159) (lf 1144001175226703902) (lf 40133852209159) (lf 40133852209159)) (node (lf 15772115115) (lf 9371810767442782191646) (lf 15772115115) (lf 15772115115)) (node (lf 1695823) (lf 91270471270436) (lf 1695823) (lf 1695823)) (lf 17114816699)) (node (node (lf 43432789811215) (lf 711647907975233552) (lf 43432789811215) (lf 43432789811215)) (node (lf 4362477585) (lf 9371864826031473524794) (lf 4362477585) (lf 4362477585)) (node (lf 1777877) (lf 12349472816) (lf 1777877) (lf 1777877)) (lf 3408153)) (node (node (lf 954862087049461892) (lf 774706000279355416) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 855786745484361882) (lf 666607517010395144) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6778560549) (lf 2097232) (lf 6778560549) (lf 6778560549)) (lf 3375433)) (node (node (lf 88255274414894044227608610) (lf 1144006672784883740) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8412670170696942895236) (lf 104463000387596) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 8523735147) (lf 89619861536784)))) (node (node (node (node (lf 1597575) (lf 10938974232) (lf 1597575) (lf 1597575)) (node (lf 22542605918217) (lf 918839882200645660) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135164195684672269221896) (lf 7231916388498450808846) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 1657385143260479568)) (node (node (lf 7379454313395251101828) (lf 864790088797028387) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 97318390243469) (lf 7600923341861002149928) (lf 97318390243469) (lf 97318390243469)) (node (lf 696403) (lf 129753378816036) (lf 696403) (lf 696403)) (lf 141304358953151)) (node (node (lf 44531361898505) (lf 7600815242275805528080) (lf 44531361898505) (lf 44531361898505)) (node (lf 837768498751226002) (lf 14161133582) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1663131) (lf 8707908134668730171440) (lf 1663131) (lf 1663131)) (lf 3309861)) (node (node (lf 1946378251) (lf 1144008871808172056) (lf 1946378251) (lf 1946378251)) (node (lf 17114341567) (lf 1071957875511640072) (lf 17114341567) (lf 17114341567)) (node (lf 16040911047) (lf 1153052362060709992) (lf 16040911047) (lf 16040911047)) (lf 3359063))) (node (node (node (lf 4630683653) (lf 92369915805724) (lf 4630683653) (lf 4630683653)) (node (lf 101716168335497) (lf 7527028273677414498334) (lf 101716168335497) (lf 101716168335497)) (node (lf 1663051) (lf 90169885884436) (lf 1663051) (lf 1663051)) (lf 7852433461)) (node (node (lf 7453250302387237781643) (lf 900827140743299136) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12819243151) (lf 7822347323339725979692) (lf 12819243151) (lf 12819243151)) (node (lf 1098997070630109380) (lf 97867675353126) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3293443)) (node (node (lf 11879456909) (lf 7527109330774125920272) (lf 11879456909) (lf 11879456909)) (node (lf 101716973625493) (lf 1062965522348212272) (lf 101716973625493) (lf 101716973625493)) (node (lf 942187) (lf 15839199340) (lf 942187) (lf 942187)) (lf 3162419)) (node (node (lf 1302559) (lf 927847081589604376) (lf 1302559) (lf 1302559)) (node (lf 141300197744817) (lf 6493893502061884063756) (lf 141300197744817) (lf 141300197744817)) (lf 128108541313192) (lf 3285391))) (node (node (node (lf 4765048839) (lf 139648916504604) (lf 4765048839) (lf 4765048839)) (node (lf 8560118009301034123400) (lf 7822230222052832739358) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 100344827939109294114947084) (lf 134150351650836) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 25233784920)) (node (node (lf 112711552835723) (lf 79166716444688) (lf 112711552835723) (lf 112711552835723)) (node (lf 1071961176731336846) (lf 9371846808334429126708) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 1728663) (lf 12349423658) (lf 1728663) (lf 1728663)) (lf 3211535)) (node (node (lf 46731190542357) (lf 86863432089624) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416614568) (lf 1062977069569114216) (lf 12416614568) (lf 12416614568)) (node (lf 1990819) (lf 129755123646526) (lf 1990819) (lf 1990819)) (lf 3440961)) (node (node (lf 303139) (lf 900806791724777500) (lf 303139) (lf 303139)) (node (lf 97926681115943859833552900) (lf 828759097855049740) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 9224444023324234301610) (lf 3539321))) (node (node (node (lf 40133852274697) (lf 878304193193394216) (lf 40133852274697) (lf 40133852274697)) (node (lf 26941055131661) (lf 9371846796239801221150) (lf 26941055131661) (lf 26941055131661)) (node (lf 100949364644900102929465358) (lf 765702101975515172) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 17249034477)) (node (node (lf 113809185431691) (lf 837748699420655632) (lf 113809185431691) (lf 113809185431691)) (node (lf 11879686289) (lf 7822320312737077985344) (lf 11879686289) (lf 11879686289)) (node (lf 761939) (lf 1062950678941237296) (lf 761939) (lf 761939)) (lf 3522841)) (node (node (lf 2080579607) (lf 900806791724777496) (lf 2080579607) (lf 2080579607)) (node (lf 1126002723126591642) (lf 90169080578056) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15638241445) (lf 130857722298476) (lf 15638241445) (lf 15638241445)) (lf 3539273)) (node (node (lf 99517413531813) (lf 900814488306286620) (lf 99517413531813) (lf 99517413531813)) (node (lf 98531217785703672605851654) (lf 129751768203276) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16040943823) (lf 79169333723152))))) (node (node (node (node (node (lf 90117) (lf 810737552788455440) (lf 90117) (lf 90117)) (node (lf 6641602578041397330052) (lf 900818886352863260) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13893165191) (lf 1071933684510752780) (lf 13893165191) (lf 13893165191)) (lf 1144045712696983758)) (node (node (lf 79791760605869320014209030) (lf 837764099630121004) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 26941055082509) (lf 9371900839435329765406) (lf 26941055082509) (lf 26941055082509)) (node (lf 130855776862350) (lf 8707655926492527198244) (lf 130855776862350) (lf 130855776862350)) (lf 17181917420)) (node (node (lf 10671480971) (lf 1143993478645252112) (lf 10671480971) (lf 10671480971)) (node (lf 97318390276241) (lf 7822347334334842257472) (lf 97318390276241) (lf 97318390276241)) (node (lf 680011) (lf 11811815472) (lf 680011) (lf 680011)) (lf 3490077)) (node (node (lf 10671546503) (lf 774711497837576216) (lf 10671546503) (lf 10671546503)) (node (lf 69823350956091) (lf 8560036922513145774088) (lf 69823350956091) (lf 69823350956091)) (node (lf 16443547813) (lf 882809985938522174) (lf 16443547813) (lf 16443547813)) (lf 3490125))) (node (node (node (lf 1597587) (lf 98966985670680) (lf 1597587) (lf 1597587)) (node (lf 26940786647049) (lf 1144024264971190300) (lf 26940786647049) (lf 26940786647049)) (node (lf 110514274869385) (lf 101164599869454) (lf 110514274869385) (lf 110514274869385)) (lf 7852679219)) (node (node (lf 2885787659) (lf 864793387331960867) (lf 2885787659) (lf 2885787659)) (node (lf 1062946280693907620) (lf 9371900844932887904296) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1990867) (lf 882795692287361060) (lf 1990867) (lf 1990867)) (lf 1153061708850118846)) (node (node (lf 44533509398537) (lf 7084324422609508073488) (lf 44533509398537) (lf 44533509398537)) (node (lf 1482805) (lf 950363985986175012) (lf 1482805) (lf 1482805)) (node (lf 6241755165) (lf 140749837844530) (lf 6241755165) (lf 6241755165)) (lf 3309863)) (node (node (lf 12550660251) (lf 927840484519739416) (lf 12550660251) (lf 12550660251)) (node (lf 1144019871287689374) (lf 127552476479496) (lf 1144019871287689374) (lf 1144019871287689374)) (lf 860263) (lf 3359067))) (node (node (node (lf 13221568645) (lf 107214866432028) (lf 13221568645) (lf 13221568645)) (node (lf 128104984289445) (lf 7084324430306089467934) (lf 128104984289445) (lf 128104984289445)) (node (lf 15772278987) (lf 96766955749396) (lf 15772278987) (lf 15772278987)) (lf 16443547829)) (node (node (lf 42333143965709) (lf 954868685058244672) (lf 42333143965709) (lf 42333143965709)) (node (lf 16040419495) (lf 7527109350565335220276) (lf 16040419495) (lf 16040419495)) (node (lf 729159) (lf 104464745218086) (lf 729159) (lf 729159)) (lf 3514795)) (node (node (lf 10134659219) (lf 7600923328666862616592) (lf 10134659219) (lf 10134659219)) (node (lf 1098979476296319140) (lf 14161576004) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1990885) (lf 140750240546878) (lf 1990885) (lf 1990885)) (lf 3506485)) (node (node (lf 10671579287) (lf 954873077803057176) (lf 10671579287) (lf 10671579287)) (node (lf 17248559281) (lf 8781289767206029213708) (lf 17248559281) (lf 17248559281)) (lf 7449960491) (lf 3482023))) (node (node (node (lf 10134610055) (lf 810737553727979550) (lf 10134610055) (lf 10134610055)) (node (lf 90068884532266470469812234) (lf 7600896314765679738910) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 130305886871693) (lf 1071938082557263892) (lf 130305886871693) (lf 130305886871693)) (lf 8523833403)) (node (node (lf 774698310208405636) (lf 837748699420622864) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3288703017) (lf 7527136375461634375738) (lf 3288703017) (lf 3288703017)) (node (lf 1777753) (lf 11409162282) (lf 1777753) (lf 1777753)) (lf 3457297)) (node (node (lf 83418980840616371454885892) (lf 105557411463192) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 32439015923739) (lf 76974940848136) (lf 32439015923739) (lf 32439015923739)) (node (lf 7047258181) (lf 127556503011396) (lf 7047258181) (lf 7047258181)) (lf 3178821)) (node (node (lf 1368227) (lf 774711497837576220) (lf 1368227) (lf 1368227)) (node (lf 117111478853765) (lf 8781442889593360089100) (lf 117111478853765) (lf 117111478853765)) (lf 15906726061) (lf 3383707)))) (node (node (node (node (lf 1138821) (lf 878304191582781456) (lf 1138821) (lf 1138821)) (node (lf 8412526040113556504708) (lf 864793387331960860) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120453641) (lf 738668409583337486) (lf 44535120453641) (lf 44535120453641)) (lf 7449944145)) (node (node (lf 110512261111943) (lf 878307491996762156) (lf 110512261111943) (lf 110512261111943)) (node (lf 11068532859376786292748) (lf 7822194198753371848744) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 44535523123217) (lf 101166076264484) (lf 44535523123217) (lf 44535523123217)) (lf 69827243663423)) (node (node (lf 13892837519) (lf 6862900443329807499280) (lf 13892837519) (lf 13892837519)) (node (lf 3959857203) (lf 9371900864724097204300) (lf 3959857203) (lf 3959857203)) (node (lf 614427) (lf 134152230699056) (lf 614427) (lf 614427)) (lf 3440927)) (node (node (lf 1261056275853262868) (lf 1144006672784883736) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 4228341791) (lf 7010555456314998652936) (lf 4228341791) (lf 4228341791)) (node (lf 7449927719) (lf 1153049061109858372) (lf 7449927719) (lf 7449927719)) (lf 3457359))) (node (node (node (lf 1409359877) (lf 107215269134360) (lf 1409359877) (lf 1409359877)) (node (lf 10920940892388331913224) (lf 954876376337989660) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 128107668906121) (lf 127552879132686) (lf 128107668906121) (lf 128107668906121)) (lf 16577880243)) (node (node (lf 11476770955) (lf 927848738104918074) (lf 11476770955) (lf 11476770955)) (node (lf 11879669927) (lf 7379562415175108132908) (lf 11879669927) (lf 11879669927)) (node (lf 102762974726248130400632900) (lf 1153051257985663012) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 17249067201)) (node (node (lf 9731956877) (lf 7084360451406527102992) (lf 9731956877) (lf 9731956877)) (node (lf 64324987297813) (lf 14161330214) (lf 64324987297813) (lf 64324987297813)) (node (lf 2105561) (lf 134152364916786) (lf 2105561) (lf 2105561)) (lf 3244331)) (node (node (lf 51129237020685) (lf 900822184887795736) (lf 51129237020685) (lf 51129237020685)) (node (lf 175926223028272) (lf 17180983304) (lf 175926223028272) (lf 175926223028272)) (lf 7047028777) (lf 3514795))) (node (node (node (lf 11074183301) (lf 109964249595932) (lf 11074183301) (lf 11074183301)) (node (lf 101716705222793) (lf 7822194193255813709854) (lf 101716705222793) (lf 101716705222793)) (node (lf 42336231399437) (lf 101165002522644) (lf 42336231399437) (lf 42336231399437)) (lf 17114783987)) (node (node (lf 80999653353768227677749252) (lf 954873085252239432) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819161231) (lf 7379562419573154644020) (lf 12819161231) (lf 12819161231)) (node (lf 12617996333166321254422) (lf 129753513033766) (lf 12617996333166321254422) (lf 12617996333166321254422)) (lf 3293449)) (node (node (lf 12013723795) (lf 9371846788543219826704) (lf 12013723795) (lf 12013723795)) (node (lf 4228276263) (lf 15839420524) (lf 4228276263) (lf 4228276263)) (node (lf 1990887) (lf 17181376592) (lf 1990887) (lf 1990887)) (lf 3506487)) (node (node (lf 12819095703) (lf 1144027563506122776) (lf 12819095703) (lf 12819095703)) (node (lf 1614019) (lf 90169349013516) (lf 1614019) (lf 1614019)) (lf 15906726091) (lf 3252619))) (node (node (node (lf 13356032135) (lf 900827138461597726) (lf 13356032135) (lf 13356032135)) (node (lf 15772000427) (lf 7527136360068471586846) (lf 15772000427) (lf 15772000427)) (node (lf 129756131049612) (lf 6494001601647080685604) (lf 129756131049612) (lf 129756131049612)) (lf 2056379)) (node (node (lf 918828891447050372) (lf 927820693310210064) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 35737416572945) (lf 7822320309438543102010) (lf 35737416572945) (lf 35737416572945)) (node (lf 729161) (lf 134151828045866) (lf 729161) (lf 729161)) (lf 3293461)) (node (node (lf 116558232961156) (lf 116553869918232) (lf 116558232961156) (lf 116558232961156)) (node (lf 105015911211163) (lf 78074452492296) (lf 105015911211163) (lf 105015911211163)) (node (lf 7315693605) (lf 15838576720) (lf 7315693605) (lf 7315693605)) (lf 3293509)) (node (node (lf 29140078370853) (lf 900812289282998300) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412670172896167502018) (lf 1044936278015803404) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 15906480301) (lf 3506559)))) (node (node (node (node (lf 1138823) (lf 900827137522073616) (lf 1138823) (lf 1138823)) (node (lf 1035920284480454790) (lf 954865381221548060) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 57729259970569) (lf 828759097989267470) (lf 57729259970569) (lf 57729259970569)) (lf 7315726385)) (node (node (lf 110512261177481) (lf 1144008871808360492) (lf 110512261177481) (lf 110512261177481)) (node (lf 95119232770189) (lf 9371783751342576058408) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436416017) (lf 107763145932836) (lf 5436416017) (lf 5436416017)) (lf 14093884496544365527102)) (node (node (lf 26939175854093) (lf 6346436645261274316816) (lf 26939175854093) (lf 26939175854093)) (node (lf 102816485367955) (lf 1044951121422778380) (lf 102816485367955) (lf 102816485367955)) (node (lf 2056403) (lf 1044931877553176624) (lf 2056403) (lf 2056403)) (lf 3178789)) (node (node (lf 1269787) (lf 900814488306286616) (lf 1269787) (lf 1269787)) (node (lf 12953575611) (lf 12349145096) (lf 12953575611) (lf 12953575611)) (node (lf 15638257863) (lf 140753058463824) (lf 15638257863) (lf 15638257863)) (lf 3391829))) (node (node (node (lf 2483134469) (lf 139651063988248) (lf 2483134469) (lf 2483134469)) (node (lf 128104447402149) (lf 6862945487022662680606) (lf 128104447402149) (lf 128104447402149)) (node (lf 8560262138234951729288) (lf 1071934784022380558) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 7852679221)) (node (node (lf 13624270987) (lf 900825483422728227) (lf 13624270987) (lf 13624270987)) (node (lf 12819243175) (lf 9371810775139363586092) (lf 12819243175) (lf 12819243175)) (node (lf 134704738771141) (lf 792724799251415078) (lf 134704738771141) (lf 134704738771141)) (lf 3227907)) (node (node (lf 11879456911) (lf 9371756716550672252944) (lf 11879456911) (lf 11879456911)) (node (lf 134702591025331) (lf 950367285326413872) (lf 134702591025331) (lf 134702591025331)) (node (lf 942181) (lf 13154844740) (lf 942181) (lf 942181)) (lf 3178801)) (node (node (lf 1279072873654468620) (lf 1144016568389681176) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 12953575609) (lf 1153025967338799112) (lf 12953575609) (lf 12953575609)) (lf 128108541542600) (lf 3342691))) (node (node (node (lf 1006706695) (lf 113262784528412) (lf 1006706695) (lf 1006706695)) (node (lf 6789194545579406164104) (lf 7379508364282998194206) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 100344827939109294114947140) (lf 127553281785876) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 25233883240)) (node (node (lf 81000834017453136398098436) (lf 954876383787122766) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1071961176731369638) (lf 9371810779537410097204) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1777815) (lf 96768432144426) (lf 1777815) (lf 1777815)) (lf 3244301)) (node (node (lf 15944596496403) (lf 7822347307946563190800) (lf 15944596496403) (lf 15944596496403)) (node (lf 106115288703145) (lf 140751649882174) (lf 106115288703145) (lf 106115288703145)) (node (lf 1925315) (lf 1071986466035187820) (lf 1925315) (lf 1925315)) (lf 3350935)) (node (node (lf 1581215) (lf 810734797835190300) (lf 1581215) (lf 1581215)) (node (lf 46734412161093) (lf 91268860657676) (lf 46734412161093) (lf 46734412161093)) (lf 16040943787) (lf 3449251))) (node (node (node (lf 40134925950983) (lf 1144003926154002462) (lf 40134925950983) (lf 40134925950983)) (node (lf 8633913990596238000266) (lf 7527172388865490616350) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 61028331806735) (lf 747687703466000420) (lf 61028331806735) (lf 61028331806735)) (lf 16846315707)) (node (node (lf 9961376916589078724614) (lf 756683904920027152) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 11215908654132547092496) (lf 9371900854828492554298) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 14564368585) (lf 855785096081817648) (lf 14564368585) (lf 14564368585)) (lf 3424537)) (node (node (lf 116560313360516) (lf 810734797835190296) (lf 116560313360516) (lf 116560313360516)) (node (lf 1126004372998078634) (lf 6125057697579801018376) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15906709733) (lf 129757942218856) (lf 15906709733) (lf 15906709733)) (lf 3408201)) (node (node (lf 88255274378863047984037892) (lf 810742494416699420) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412670172895966150788) (lf 107761535320076) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 8523735119) (lf 79169333690384)))) (node (node (node (node (lf 1204363) (lf 13086457880) (lf 1204363) (lf 1204363)) (node (lf 57727112241189) (lf 927847081589604380) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135754527523827993837576) (lf 792711605111881742) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 1657385143260479536)) (node (node (lf 900812293645844612) (lf 864790095440904244) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 130304007577765) (lf 7822284270745919422504) (lf 130304007577765) (lf 130304007577765)) (node (lf 680003) (lf 130852890460196) (lf 680003) (lf 680003)) (lf 141304358887615)) (node (node (lf 44533509398543) (lf 7822176171160722800656) (lf 44533509398543) (lf 44533509398543)) (node (lf 1089973376486105250) (lf 950349691261059092) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 2056347) (lf 8781695110963702595632) (lf 2056347) (lf 2056347)) (lf 3326245)) (node (node (lf 3959660571) (lf 837768490630152216) (lf 3959660571) (lf 3959660571)) (node (lf 12819325087) (lf 140749837500424) (lf 12819325087) (lf 12819325087)) (lf 16577781927) (lf 3408215))) (node (node (node (lf 4630814725) (lf 107213658325020) (lf 4630814725) (lf 4630814725)) (node (lf 128105521160359) (lf 7822176178857304195102) (lf 128105521160359) (lf 128105521160359)) (node (lf 5302231115) (lf 7231862348601457147924) (lf 5302231115) (lf 5302231115)) (lf 13724904574675183108148)) (node (node (lf 1155085) (lf 918839888039215168) (lf 1155085) (lf 1155085)) (node (lf 16040583345) (lf 9371873825534146887724) (lf 16040583345) (lf 16040583345)) (node (lf 972894631594852500) (lf 12349390886) (lf 972894631594852500) (lf 972894631594852500)) (lf 3318163)) (node (node (lf 11879456905) (lf 7822257235954015617040) (lf 11879456905) (lf 11879456905)) (node (lf 134702591025317) (lf 14161428530) (lf 134702591025317) (lf 134702591025317)) (node (lf 876611) (lf 15973417070) (lf 876611) (lf 876611)) (lf 3195187)) (node (node (lf 10551960965571011592206) (lf 954868679756480536) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 17248559295) (lf 828740406157099020) (lf 17248559295) (lf 17248559295)) (lf 128108407095464) (lf 3375473))) (node (node (node (lf 9597689991) (lf 139651063988252) (lf 9597689991) (lf 9597689991)) (node (lf 8560118009301034107016) (lf 9371756724247253647390) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 100344827939107644646129676) (lf 17181081620) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 206715971502168)) (node (node (lf 95117487743109) (lf 711647907975200784) (lf 95117487743109) (lf 95117487743109)) (node (lf 1071961176328683662) (lf 9371864822732938641460) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 2023623) (lf 101166478917674) (lf 2023623) (lf 2023623)) (lf 3244303)) (node (node (lf 46732801155093) (lf 92361661317144) (lf 46732801155093) (lf 46732801155093)) (node (lf 12886417576) (lf 1099005866588143720) (lf 12886417576) (lf 12886417576)) (node (lf 1597603) (lf 130854635290686) (lf 1597603) (lf 1597603)) (lf 3473729)) (node (node (lf 319523) (lf 918821190502694940) (lf 319523) (lf 319523)) (node (lf 117111747322053) (lf 96766418878476) (lf 117111747322053) (lf 117111747322053)) (lf 1941613) (lf 3187075))) (node (node (node (lf 40134926016521) (lf 864783491727163427) (lf 40134926016521) (lf 40134926016521)) (node (lf 59926672416811) (lf 7822338308443889827870) (lf 59926672416811) (lf 59926672416811)) (node (lf 131405532717199) (lf 828759099465662500) (lf 131405532717199) (lf 131405532717199)) (lf 16846332141)) (node (node (lf 9731956871) (lf 864770297587531792) (lf 9731956871) (lf 9731956871)) (node (lf 12953460905) (lf 9371846814931498893376) (lf 12953460905) (lf 12953460905)) (node (lf 761931) (lf 1071957878195994672) (lf 761931) (lf 761931)) (lf 3375389)) (node (node (lf 1677910023) (lf 918821190502694936) (lf 1677910023) (lf 1677910023)) (node (lf 9224227823600260169882) (lf 7231862342004387381256) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16443613413) (lf 134156257230956) (lf 16443613413) (lf 16443613413)) (lf 3375437)) (node (node (lf 125905692598437) (lf 954857684640038940) (lf 125905692598437) (lf 125905692598437)) (node (lf 13893181639) (lf 130851279847436) (lf 13893181639) (lf 13893181639)) (lf 140203773452495) (lf 107212047613968))))) (node (node (node (node (node (lf 90119) (lf 810727102260609040) (lf 90119) (lf 90119)) (node (lf 8412526040113757855906) (lf 918833285130780700) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1646665) (lf 8781713105571002810380) (lf 1646665) (lf 1646665)) (lf 7449976937)) (node (node (lf 79791760605869320014209028) (lf 864785690750451747) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 59926672416805) (lf 6641602578033813061672) (lf 59926672416805) (lf 59926672416805)) (node (lf 5436465229) (lf 8781442902787499622436) (lf 5436465229) (lf 5436465229)) (lf 16779215084)) (node (node (lf 13892706443) (lf 6198817656675055681552) (lf 13892706443) (lf 13892706443)) (node (lf 106114751766673) (lf 9371873836529263165504) (lf 106114751766673) (lf 106114751766673)) (node (lf 1007699) (lf 127555160834096) (lf 1007699) (lf 1007699)) (lf 3522845)) (node (node (lf 86871553228934) (lf 837761893560287256) (lf 86871553228934) (lf 86871553228934)) (node (lf 4362592287) (lf 93467615510536) (lf 4362592287) (lf 4362592287)) (node (lf 15369543845) (lf 8560172060188781084734) (lf 15369543845) (lf 15369543845)) (lf 3539277))) (node (node (node (lf 7158066364012550996100) (lf 102265520603160) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727649128485) (lf 927853678659469340) (lf 57727649128485) (lf 57727649128485)) (node (lf 128106595147913) (lf 140749837549582) (lf 128106595147913) (lf 128106595147913)) (lf 16577896691)) (node (node (lf 2885804043) (lf 864793393975787578) (lf 2885804043) (lf 2885804043)) (node (lf 1062946280693907596) (lf 7084360466799689891884) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1728659) (lf 1153029267752779812) (lf 1728659) (lf 1728659)) (lf 1148555360443678910)) (node (node (lf 10035389090457605750796) (lf 7822194185559232315408) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 29140480991253) (lf 1044951123033391140) (lf 29140480991253) (lf 29140480991253)) (node (lf 778319) (lf 104465550524466) (lf 778319) (lf 778319)) (lf 3522857)) (node (node (lf 12550627475) (lf 954862082686615576) (lf 12550627475) (lf 12550627475)) (node (lf 1581121) (lf 129751499767816) (lf 1581121) (lf 1581121)) (lf 860261) (lf 3391835))) (node (node (node (lf 10000375941) (lf 105564055535644) (lf 10000375941) (lf 10000375941)) (node (lf 101716168319113) (lf 7379472335485979164702) (lf 101716168319113) (lf 101716168319113)) (node (lf 13893197963) (lf 1153018271562596372) (lf 13893197963) (lf 13893197963)) (lf 16443416757)) (node (node (lf 42334217707533) (lf 954870336271843392) (lf 42334217707533) (lf 42334217707533)) (node (lf 12819193999) (lf 7600896326860307644468) (lf 12819193999) (lf 12819193999)) (node (lf 729111) (lf 107763280150566) (lf 729111) (lf 729111)) (lf 3547567)) (node (node (lf 10403094675) (lf 7822284257551779889168) (lf 10403094675) (lf 10403094675)) (node (lf 1098979476296319124) (lf 1728592) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1876163) (lf 127555697705040) (lf 1876163) (lf 1876163)) (lf 3359031)) (node (node (lf 10671579279) (lf 1144024264971190296) (lf 10671579279) (lf 10671579279)) (node (lf 1153027620231119024) (lf 6051198665889813790732) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 7181262891) (lf 3506545))) (node (node (node (lf 11208351879) (lf 878304192522305566) (lf 11208351879) (lf 11208351879)) (node (lf 10994736881380117200906) (lf 7822257243650597011486) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 130305886822541) (lf 140747421122580) (lf 130305886822541) (lf 130305886822541)) (lf 2089211)) (node (node (lf 918813498284261508) (lf 864770297587499024) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 35737416605713) (lf 7600923351756606799930) (lf 35737416605713) (lf 35737416605713)) (node (lf 5973385289) (lf 127554758180906) (lf 5973385289) (lf 5973385289)) (lf 3391763)) (node (node (lf 117110136283283) (lf 109955994845208) (lf 117110136283283) (lf 117110136283283)) (node (lf 67623924949035) (lf 7010393326728413020168) (lf 67623924949035) (lf 67623924949035)) (node (lf 7047258149) (lf 129755526299716) (lf 7047258149) (lf 7047258149)) (lf 3195205)) (node (node (lf 1400995) (lf 810740295393411100) (lf 1400995) (lf 1400995)) (node (lf 125907571875973) (lf 97865930522636) (lf 125907571875973) (lf 125907571875973)) (lf 15906676941) (lf 3408255)))) (node (node (node (node (lf 1204357) (lf 864780748316999696) (lf 1204357) (lf 1204357)) (node (lf 10847144904496058220550) (lf 900822184887795740) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 57729259986953) (lf 1153011674090078222) (lf 57729259986953) (lf 57729259986953)) (lf 7449944113)) (node (node (lf 92918464454789) (lf 900814494413422636) (lf 92918464454789) (lf 92918464454789)) (node (lf 97318390292645) (lf 9371720700947792756776) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465169) (lf 1044936279626416164) (lf 5436465169) (lf 5436465169)) (lf 1720444884832075870)) (node (node (lf 7600770206283894702214) (lf 7084261372214724771856) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3959840787) (lf 116009617580070) (lf 3959840787) (lf 3959840787)) (node (lf 1007643) (lf 17181311024) (lf 1007643) (lf 1007643)) (lf 3473695)) (node (node (lf 10330573011789929414664) (lf 810742494416699416) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 8523341883) (lf 8560081958509419560968) (lf 8523341883) (lf 8523341883)) (node (lf 6912794663) (lf 1062977062656868432) (lf 6912794663) (lf 6912794663)) (lf 3490127))) (node (node (node (lf 2483101701) (lf 109964249595928) (lf 2483101701) (lf 2483101701)) (node (lf 97318121824421) (lf 1144027563506122780) (lf 97318121824421) (lf 97318121824421)) (node (lf 1044953874296258756) (lf 129751902421006) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 16846315699)) (node (node (lf 13624254603) (lf 954870335869190202) (lf 13624254603) (lf 13624254603)) (node (lf 12819243179) (lf 7527136367765052981292) (lf 12819243179) (lf 12819243179)) (node (lf 102762089264516544363790356) (lf 93469628776486) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 2105537)) (node (node (lf 97316511015053) (lf 7379508356586416799760) (lf 97316511015053) (lf 97316511015053)) (node (lf 1387172460461703188) (lf 14161362986) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 2097368) (lf 17181327410) (lf 2097368) (lf 2097368)) (lf 3260715)) (node (node (lf 1279038238836817932) (lf 918836583665713176) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 175926223028272) (lf 7231979435594699227144) (lf 175926223028272) (lf 175926223028272)) (lf 7047028777) (lf 3228003))) (node (node (node (lf 13221666949) (lf 112161125400604) (lf 13221666949) (lf 13221666949)) (node (lf 128105521225897) (lf 9371720695450234617886) (lf 128105521225897) (lf 128105521225897)) (node (lf 59928820162629) (lf 140749837598740) (lf 59928820162629) (lf 59928820162629)) (lf 17114783975)) (node (node (lf 81000833945388945089052676) (lf 1144024269602144328) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040583335) (lf 7527136372163099492404) (lf 16040583335) (lf 16040583335)) (node (lf 1777875) (lf 130853024677926) (lf 1777875) (lf 1777875)) (lf 3326217)) (node (node (lf 12013756563) (lf 7600977371862391160848) (lf 12013756563) (lf 12013756563)) (node (lf 170428463464470) (lf 15973638254) (lf 170428463464470) (lf 170428463464470)) (node (lf 1892547) (lf 1062977067757174888) (lf 1892547) (lf 1892547)) (lf 3522871)) (node (node (lf 855771350710796430) (lf 1144030862041055256) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1630403) (lf 7231862344203410636812) (lf 1630403) (lf 1630403)) (lf 15906726059) (lf 3375481))) (node (node (node (lf 7305658333200028598407) (lf 927848736225869854) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 102815948431499) (lf 7600923336363444011038) (lf 102815948431499) (lf 102815948431499)) (node (lf 1062962225558880396) (lf 6567788577942053109796) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 17114816755)) (node (node (lf 918828891648401540) (lf 954842291477086224) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 4362477609) (lf 9371846811632964010042) (lf 4362477609) (lf 4362477609)) (node (lf 5973286937) (lf 17181261866) (lf 5973286937) (lf 5973286937)) (lf 3326229)) (node (node (lf 116560313360530) (lf 139646432673816) (lf 116560313360530) (lf 116560313360530)) (node (lf 138001528610987) (lf 7010402333927667777544) (lf 138001528610987) (lf 138001528610987)) (node (lf 7852564549) (lf 15972810832) (lf 7852564549) (lf 7852564549)) (lf 3342661)) (node (node (lf 55528357437477) (lf 927833887449874460) (lf 55528357437477) (lf 55528357437477)) (node (lf 7822338331541218279556) (lf 1071957875780075532) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1067481769849749676) (lf 3539327)))) (node (node (node (node (lf 1204359) (lf 1143993478645571600) (lf 1204359) (lf 1204359)) (node (lf 1384489) (lf 1144016568389681180) (lf 1384489) (lf 1384489)) (node (lf 57729796874249) (lf 96766553096206) (lf 57729796874249) (lf 57729796874249)) (lf 7315529777)) (node (node (lf 756683911430455428) (lf 837768497676632116) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 130303739125925) (lf 7379562412976084877352) (lf 130303739125925) (lf 130303739125925)) (node (lf 12396576851988690042896) (lf 11006509092) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 141304358985919)) (node (node (lf 44531361898509) (lf 7084306408210998558736) (lf 44531361898509) (lf 44531361898509)) (node (lf 133603213615283) (lf 1071933684510777356) (lf 133603213615283) (lf 133603213615283)) (node (lf 1728667) (lf 1062946276331094064) (lf 1728667) (lf 1728667)) (lf 3195173)) (node (node (lf 2080612379) (lf 927836086473162776) (lf 2080612379) (lf 2080612379)) (node (lf 140200686117051) (lf 1044936277747367944) (lf 140200686117051) (lf 140200686117051)) (node (lf 15638257831) (lf 1071986461069115472) (lf 15638257831) (lf 15638257831)) (lf 3424597))) (node (node (node (lf 4630618117) (lf 89620801110044) (lf 4630618117) (lf 4630618117)) (node (lf 101716705222823) (lf 7084306415907579953182) (lf 101716705222823) (lf 101716705222823)) (node (lf 1044953874296258696) (lf 1153049057485979662) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 7852564565)) (node (node (lf 11476885643) (lf 900825489529700416) (lf 11476885643) (lf 11476885643)) (node (lf 11879637135) (lf 7822320301741961707564) (lf 11879637135) (lf 11879637135)) (node (lf 119311307415701) (lf 8560081975002093977638) (lf 119311307415701) (lf 119311307415701)) (lf 3252619)) (node (node (lf 9731940489) (lf 7084387473004291375120) (lf 9731940489) (lf 9731940489)) (node (lf 99517816152213) (lf 116010288545840) (lf 99517816152213) (lf 99517816152213)) (node (lf 827459) (lf 1507408) (lf 827459) (lf 827459)) (lf 3211569)) (node (node (lf 10478164980977407000588) (lf 900825483422728216) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 141300197744825) (lf 1044909887320621064) (lf 141300197744825) (lf 141300197744825)) (lf 128108541542568) (lf 3178861))) (node (node (node (lf 2617319431) (lf 116559171977244) (lf 2617319431) (lf 2617319431)) (node (lf 8560118009301034123428) (lf 7527082316872943042590) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 100344237589254090412032012) (lf 129752305074196) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 25233883224)) (node (node (lf 95117487743115) (lf 1144027568137027662) (lf 95117487743115) (lf 95117487743115)) (node (lf 1071953479747289230) (lf 7527172400960118521908) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1728711) (lf 792726998274670634) (lf 1728711) (lf 1728711)) (lf 3293453)) (node (node (lf 46731190509587) (lf 9371873810140984098832) (lf 46731190509587) (lf 46731190509587)) (node (lf 105565532881064) (lf 127557509644368) (lf 105565532881064) (lf 105565532881064)) (node (lf 1925283) (lf 12751339582) (lf 1925283) (lf 1925283)) (lf 3375425)) (node (node (lf 1581201) (lf 837756396002066460) (lf 1581201) (lf 1581201)) (node (lf 97926681079912863791333380) (lf 8707610877302113878028) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16846250155) (lf 3473785))) (node (node (node (lf 40133852209157) (lf 1144021518340046878) (lf 40133852209157) (lf 40133852209157)) (node (lf 1417261) (lf 7600959365160463040542) (lf 1417261) (lf 1417261)) (node (lf 100949364644900102929465414) (lf 8560036937906308562980) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16846250171)) (node (node (lf 9961593089371192508422) (lf 774698303697944592) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 11879686313) (lf 7527172407557188288576) (lf 11879686313) (lf 11879686313)) (node (lf 1777865) (lf 101166881570864) (lf 1777865) (lf 1777865)) (lf 3473689)) (node (node (lf 1237015) (lf 837756396002066456) (lf 1237015) (lf 1237015)) (node (lf 1126004372998078618) (lf 6493992579054663139336) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16443580645) (lf 130857453863016) (lf 16443580645) (lf 16443580645)) (lf 3424585)) (node (node (lf 88255274414891845003001860) (lf 837764092583575580) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630279) (lf 9395896332) (lf 1630279) (lf 1630279)) (lf 140203773485263) (lf 107212047581200)))) (node (node (node (node (lf 1335435) (lf 89620801110040) (lf 1335435) (lf 1335435)) (node (lf 26940786663433) (lf 954868679756480540) (lf 26940786663433) (lf 26940786663433)) (node (lf 99135754527527676485877768) (lf 8707655914397899292686) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1657385143260282928)) (node (node (lf 900812294115631238) (lf 878307492533633076) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 130304007577741) (lf 9371810772940340330536) (lf 130304007577741) (lf 130304007577741)) (node (lf 679955) (lf 134151425392676) (lf 679955) (lf 679955)) (lf 1153061709118619886)) (node (node (lf 26939175837705) (lf 9371702673355143708688) (lf 26939175837705) (lf 26939175837705)) (node (lf 1089970077883973778) (lf 14161182740) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 137453047988378) (lf 8781713125362212110384) (lf 137453047988378) (lf 137453047988378)) (lf 3162407)) (node (node (lf 3959676955) (lf 864790088797028376) (lf 3959676955) (lf 3959676955)) (node (lf 17114325179) (lf 104462731952136) (lf 17114325179) (lf 17114325179)) (lf 15503777959) (lf 3424599))) (node (node (node (lf 9463472261) (lf 98966985670684) (lf 9463472261) (lf 9463472261)) (node (lf 128104447402121) (lf 9371702681051725103134) (lf 128104447402121) (lf 128104447402121)) (node (lf 13893214411) (lf 91269397528596) (lf 13893214411) (lf 13893214411)) (lf 16443662549)) (node (node (lf 15944059559947) (lf 918841539252813888) (lf 15944059559947) (lf 15944059559947)) (node (lf 16040468623) (lf 9371900847131911159852) (lf 16040468623) (lf 16040468623)) (node (lf 1098997070630109332) (lf 101166210482214) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3326211)) (node (node (lf 792713258540826760) (lf 9371783738148436525072) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 134702591025301) (lf 1728696) (lf 134702591025301) (lf 134702591025301)) (node (lf 106994141370981130044981282) (lf 16376070260) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3227955)) (node (node (lf 10551960982613777399830) (lf 1144019866924613656) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953526449) (lf 78074720927756) (lf 12953526449) (lf 12953526449)) (lf 1925227) (lf 3408241))) (node (node (node (lf 10134560903) (lf 878294296917508126) (lf 10134560903) (lf 10134560903)) (node (lf 1400875) (lf 7084387480700872769566) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114897932) (lf 9002866873271107174420) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 2056315)) (node (node (lf 112709673787525) (lf 756683904919994384) (lf 112709673787525) (lf 112709673787525)) (node (lf 1450033) (lf 7822347327737772490804) (lf 1450033) (lf 1450033)) (node (lf 1630359) (lf 1044936280029069354) (lf 1630359) (lf 1630359)) (lf 3293455)) (node (node (lf 46732801187861) (lf 94560953008152) (lf 46732801187861) (lf 46732801187861)) (node (lf 105565532881064) (lf 140753058463827) (lf 105565532881064) (lf 105565532881064)) (node (lf 8929278100447367282850) (lf 134153170223166) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3506497)) (node (node (lf 352291) (lf 927828389891653660) (lf 352291) (lf 352291)) (node (lf 125907840344261) (lf 7010555458514021908492) (lf 125907840344261) (lf 125907840344261)) (lf 7315497005) (lf 3219847))) (node (node (node (lf 40134926082057) (lf 864783498371137576) (lf 40134926082057) (lf 40134926082057)) (node (lf 24741897609229) (lf 9371864810638310735902) (lf 24741897609229) (lf 24741897609229)) (node (lf 130855776895174) (lf 96768029491236) (lf 130855776895174) (lf 130855776895174)) (lf 17248985325)) (node (node (lf 113809185431687) (lf 900799095143366672) (lf 113809185431687) (lf 113809185431687)) (node (lf 11879653521) (lf 7600977398250670227520) (lf 11879653521) (lf 11879653521)) (node (lf 1007709) (lf 140749837828144) (lf 1007709) (lf 1007709)) (lf 3391773)) (node (node (lf 204823) (lf 927828389891653656) (lf 204823) (lf 204823)) (node (lf 1564735) (lf 8560027915313891016712) (lf 1564735) (lf 1564735)) (node (lf 15906676933) (lf 17181802604) (lf 15906676933) (lf 15906676933)) (lf 3391821)) (node (node (lf 99517145063557) (lf 1144008871808172060) (lf 99517145063557) (lf 99517145063557)) (node (lf 15503794375) (lf 134149814779916) (lf 15503794375) (lf 15503794375)) (lf 17114718439) (lf 711647910458277904))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 837759150552727568) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412490009117514285188) (lf 927840484519739420) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729259987013) (lf 6493920524759159963662) (lf 57729259987013) (lf 57729259987013)) (lf 7449976913)) (node (node (lf 92918464454791) (lf 864785697394393132) (lf 92918464454791) (lf 92918464454791)) (node (lf 59926672416781) (lf 6862963506918730334248) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535523155985) (lf 97867541135396) (lf 44535523155985) (lf 44535523155985)) (lf 17181868268)) (node (node (lf 10671480967) (lf 6346391609265000529936) (lf 10671480967) (lf 10671480967)) (node (lf 864788446778294416) (lf 9371900858127027437632) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 679963) (lf 129754184122416) (lf 679963) (lf 679963)) (lf 3359007)) (node (node (lf 1261021641035644936) (lf 864783491727163416) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 8523358271) (lf 828759097586614280) (lf 8523358271) (lf 8523358271)) (node (lf 1892455) (lf 1044939574134571070) (lf 1892455) (lf 1892455)) (lf 3359055))) (node (node (node (lf 1089541) (lf 107214866432024) (lf 1089541) (lf 1089541)) (node (lf 57727112224777) (lf 954875276826345500) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107668906181) (lf 107761669537806) (lf 128107668906181) (lf 128107668906181)) (lf 16846332147)) (node (node (lf 9597722763) (lf 878307492936286266) (lf 9597722763) (lf 9597722763)) (node (lf 1062944631225090188) (lf 7084387488397454164012) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1744981) (lf 1044925280483409956) (lf 1744981) (lf 1744981)) (lf 2105599)) (node (node (lf 10035389090457605734408) (lf 9371720687753653223440) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 64324987412517) (lf 1062965521542905892) (lf 64324987412517) (lf 64324987412517)) (node (lf 1040479) (lf 127555295051826) (lf 1040479) (lf 1040479)) (lf 3162411)) (node (node (lf 12550627467) (lf 1144013269854748696) (lf 12550627467) (lf 12550627467)) (node (lf 175926223028272) (lf 130851011411976) (lf 175926223028272) (lf 175926223028272)) (lf 860233) (lf 3539291))) (node (node (node (lf 11074117765) (lf 107215269134364) (lf 11074117765) (lf 11074117765)) (node (lf 128105521160357) (lf 7527046288075924013086) (lf 128105521160357) (lf 128105521160357)) (node (lf 8634004080183119200394) (lf 97866467393556) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 134705544077493)) (node (node (lf 24740957888517) (lf 1144019869408149568) (lf 24740957888517) (lf 24740957888517)) (node (lf 16040583339) (lf 7822257255745224917044) (lf 16040583339) (lf 16040583339)) (node (lf 680007) (lf 11140726822) (lf 680007) (lf 680007)) (lf 3178761)) (node (node (lf 12013707411) (lf 9371810759746200797200) (lf 12013707411) (lf 12013707411)) (node (lf 1098977826827436180) (lf 15570108499) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1876131) (lf 129754720993360) (lf 1876131) (lf 1876131)) (lf 3408183)) (node (node (lf 12819095707) (lf 954875276826345496) (lf 12819095707) (lf 12819095707)) (node (lf 565315) (lf 81373255860236) (lf 565315) (lf 565315)) (lf 16040960235) (lf 3178869))) (node (node (node (lf 13355835527) (lf 864780749256523806) (lf 13355835527) (lf 13355835527)) (node (lf 12550774955) (lf 9371783745845017919518) (lf 12550774955) (lf 12550774955)) (node (lf 129756131049668) (lf 1153049057888632852) (lf 129756131049668) (lf 129756131049668)) (lf 2056435)) (node (node (lf 7527046280383705464964) (lf 900799095143333904) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4362477613) (lf 7822284280641524072506) (lf 4362477613) (lf 4362477613)) (node (lf 729173) (lf 129753781469226) (lf 729173) (lf 729173)) (lf 3178773)) (node (node (lf 117110136283269) (lf 112155286536216) (lf 117110136283269) (lf 117110136283269)) (node (lf 11585104751532957909018) (lf 7231754255613330292744) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7852630117) (lf 17181474884) (lf 7852630117) (lf 7852630117)) (lf 3227973)) (node (node (lf 1466531) (lf 837761893560287260) (lf 1466531) (lf 1466531)) (node (lf 125908377247941) (lf 12349177868) (lf 125908377247941) (lf 125908377247941)) (lf 15906676909) (lf 3441023)))) (node (node (node (node (lf 1335429) (lf 864770297789153296) (lf 1335429) (lf 1335429)) (node (lf 11342766215) (lf 918836583665713180) (lf 11342766215) (lf 11342766215)) (node (lf 57729796874309) (lf 91268994875406) (lf 57729796874309) (lf 57729796874309)) (lf 7449747505)) (node (node (lf 110510650499205) (lf 954857689941966892) (lf 110510650499205) (lf 110510650499205)) (node (lf 97318390292621) (lf 7084360464600666636328) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436448841) (lf 140749837729828) (lf 5436448841) (lf 5436448841)) (lf 1720444884831944766)) (node (node (lf 1187857) (lf 7822131135164449013776) (lf 1187857) (lf 1187857)) (node (lf 7718002739) (lf 14161084424) (lf 7718002739) (lf 7718002739)) (node (lf 104576584825608356753915930) (lf 855780691592855600) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3490079)) (node (node (lf 1261056275853262856) (lf 837764092583575576) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 69823216705567) (lf 8781442887394336833544) (lf 69823216705567) (lf 69823216705567)) (node (lf 16040927463) (lf 1071984262045827152) (lf 16040927463) (lf 16040927463)) (lf 3342673))) (node (node (node (lf 4630585349) (lf 113262784528408) (lf 4630585349) (lf 4630585349)) (node (lf 101716168335525) (lf 1144030862041055260) (lf 101716168335525) (lf 101716168335525)) (node (lf 972888033719779464) (lf 17181032462) (lf 972888033719779464) (lf 972888033719779464)) (lf 9224480056519836713138)) (node (node (lf 10403045515) (lf 1144016568389681187) (lf 10403045515) (lf 10403045515)) (node (lf 11879669903) (lf 7600923344060025405484) (lf 11879669903) (lf 11879669903)) (node (lf 102762974726248130400632852) (lf 828759099599880230) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3162371)) (node (node (lf 9731956873) (lf 7600869285471334072336) (lf 9731956873) (lf 9731956873)) (node (lf 101716973740197) (lf 116010826203184) (lf 101716973740197) (lf 101716973740197)) (node (lf 843877) (lf 9002866889763781591090) (lf 843877) (lf 843877)) (lf 3309867)) (node (node (lf 10478164980977407000588) (lf 927843783054671896) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 21475369008) (lf 855758701360300040) (lf 21475369008) (lf 21475369008)) (lf 128108608430249) (lf 3260771))) (node (node (node (lf 13221798021) (lf 112163272884252) (lf 13221798021) (lf 13221798021)) (node (lf 128104984289417) (lf 6862999530218191224862) (lf 128104984289417) (lf 128104984289417)) (node (lf 44535388872717) (lf 107762072190996) (lf 44535388872717) (lf 44535388872717)) (lf 139654554599654)) (node (node (lf 81000834017446539126980612) (lf 954875282128011340) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040583311) (lf 7600923348458071916596) (lf 16040583311) (lf 16040583311)) (node (lf 1777863) (lf 17181229094) (lf 1777863) (lf 1777863)) (lf 3178765)) (node (node (lf 7748434236364146507923) (lf 7822338300747308433424) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 170427658059798) (lf 16376291444) (lf 170427658059798) (lf 170427658059798)) (node (lf 1892515) (lf 1071984267011932264) (lf 1892515) (lf 1892515)) (lf 3359035)) (node (node (lf 12953313425) (lf 756691601501437980) (lf 12953313425) (lf 12953313425)) (node (lf 1663171) (lf 738667310071709708) (lf 1663171) (lf 1663171)) (lf 16846282987) (lf 3408249))) (node (node (node (lf 1122313) (lf 954870333990141982) (lf 1122313) (lf 1122313)) (node (lf 12550758539) (lf 7822284265248361283614) (lf 12550758539) (lf 12550758539)) (node (lf 129756131000460) (lf 828753601907441700) (lf 129756131000460) (lf 129756131000460)) (lf 17114816747)) (node (node (lf 1171471) (lf 1143993478645219344) (lf 1171471) (lf 1171471)) (node (lf 3288670225) (lf 7822338323837052616762) (lf 3288670225) (lf 3288670225)) (node (lf 729113) (lf 97868346441776) (lf 729113) (lf 729113)) (lf 3375385)) (node (node (lf 954862087049461892) (lf 756691601501437976) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 102816351084699) (lf 81372987424776) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852564517) (lf 16375513168) (lf 7852564517) (lf 7852564517)) (lf 3293511)) (node (node (lf 88253503491431971867082756) (lf 954855485616750620) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8412634141899923931268) (lf 140749837533196) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1957999) (lf 89619861889040)))) (node (node (node (node (lf 1335431) (lf 1144021517400522768) (lf 1335431) (lf 1335431)) (node (lf 26940786663461) (lf 900825483422728220) (lf 26940786663461) (lf 26940786663461)) (node (lf 99135754527527676485877828) (lf 7010555459613533536270) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 7047094321)) (node (node (lf 900799099506311300) (lf 878304193998700596) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 130303739125901) (lf 7527136365566029725736) (lf 130303739125901) (lf 130303739125901)) (node (lf 1728595) (lf 127554355527716) (lf 1728595) (lf 1728595)) (lf 141304358953199)) (node (node (lf 26939175854089) (lf 7379454313390888255504) (lf 26939175854089) (lf 26939175854089)) (node (lf 133603213598867) (lf 116010825924622) (lf 133603213598867) (lf 133603213598867)) (node (lf 2056395) (lf 1071953475720052784) (lf 2056395) (lf 2056395)) (lf 3227941)) (node (node (lf 1946378259) (lf 954857684640038936) (lf 1946378259) (lf 1946378259)) (node (lf 12953575583) (lf 1062950676256882696) (lf 12953575583) (lf 12953575583)) (node (lf 16577847527) (lf 8781713156148537688168) (lf 16577847527) (lf 16577847527)) (lf 3539285))) (node (node (node (lf 2483200005) (lf 107212987154460) (lf 2483200005) (lf 2483200005)) (node (lf 128104984289447) (lf 7379454321087469649950) (lf 128104984289447) (lf 128104984289447)) (node (lf 1044953874296242312) (lf 8781713106670514438158) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 7852564533)) (node (node (lf 13624500363) (lf 900825483422752832) (lf 13624500363) (lf 13624500363)) (node (lf 16040468647) (lf 9371864818334892130348) (lf 16040468647) (lf 16040468647)) (node (lf 134704470204565) (lf 8707655927592038826022) (lf 134704470204565) (lf 134704470204565)) (lf 3285391)) (node (node (lf 97316510998665) (lf 7379535378184181071888) (lf 97316510998665) (lf 97316510998665)) (node (lf 134702322573477) (lf 1044951123838697520) (lf 134702322573477) (lf 134702322573477)) (node (lf 876647) (lf 15570763880) (lf 876647) (lf 876647)) (lf 3244337)) (node (node (lf 1279072873654419468) (lf 918839882200645656) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 12953575601) (lf 1153049057083326472) (lf 12953575601) (lf 12953575601)) (lf 1049465172316979368) (lf 3244397))) (node (node (node (lf 2617368583) (lf 116561319460892) (lf 2617368583) (lf 2617368583)) (node (lf 8560081976655523119240) (lf 7600869293167915466782) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 100344827885064449117683724) (lf 130851816718356) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 206715971502168)) (node (node (lf 112709673787531) (lf 1144030866671910996) (lf 112709673787531) (lf 112709673787531)) (node (lf 1071961176731369614) (lf 7822320306140008218676) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 2023635) (lf 97867943788586) (lf 2023635) (lf 2023635)) (lf 3162383)) (node (node (lf 29139004497941) (lf 9371900831738748370960) (lf 29139004497941) (lf 29139004497941)) (node (lf 12886417588) (lf 129756532932688) (lf 12886417588) (lf 12886417588)) (node (lf 1990851) (lf 127556100358206) (lf 1990851) (lf 1990851)) (lf 3408193)) (node (node (lf 12886196368) (lf 864777994168942620) (lf 12886196368) (lf 12886196368)) (node (lf 97926681115941660810297348) (lf 93467883945996) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15772246187) (lf 3506553))) (node (node (node (lf 22541666230281) (lf 837761900606865448) (lf 22541666230281) (lf 22541666230281)) (node (lf 26941055131685) (lf 7822320294045380313118) (lf 26941055131685) (lf 26941055131685)) (node (lf 100948774286038799349235726) (lf 93469494558756) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 17249034485)) (node (node (lf 9731956875) (lf 810727101253779472) (lf 9731956875) (lf 9731956875)) (node (lf 12953460909) (lf 7600959383852160712768) (lf 12953460909) (lf 12953460909)) (node (lf 778333) (lf 1044936280431722544) (lf 778333) (lf 778333)) (lf 3490073)) (node (node (lf 1677910035) (lf 864777994168942616) (lf 1677910035) (lf 1677910035)) (node (lf 1126004372998013082) (lf 828752500516749320) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15638241477) (lf 17181769832) (lf 15638241477) (lf 15638241477)) (lf 3457353)) (node (node (lf 88255274414894044026257412) (lf 864785690750451740) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5302198343) (lf 127552744914956) (lf 5302198343) (lf 5302198343)) (lf 17114718443) (lf 89619861569552)))) (node (node (node (node (lf 1597579) (lf 107212987154456) (lf 1597579) (lf 1597579)) (node (lf 57727649128487) (lf 1144019866924613660) (lf 57727649128487) (lf 57727649128487)) (node (lf 99135754527527676485861384) (lf 9002803819577788989454) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1657385142991847472)) (node (node (lf 900812294115631236) (lf 1144013269854748707) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 130303739076749) (lf 7822320299542938452008) (lf 130303739076749) (lf 130303739076749)) (node (lf 1745107) (lf 17181212708) (lf 1745107) (lf 1745107)) (lf 1153061709118619838)) (node (node (lf 44531361882121) (lf 6641602564839673528336) (lf 44531361882121) (lf 44531361882121)) (node (lf 8929061900174174208146) (lf 116010826104868) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 6241820749) (lf 12349489202) (lf 6241820749) (lf 6241820749)) (lf 3211559)) (node (node (lf 10671579283) (lf 900818886352863256) (lf 10671579283) (lf 10671579283)) (node (lf 140200551866527) (lf 107761266884616) (lf 140200551866527) (lf 140200551866527)) (lf 9076870068535266164902) (lf 3473751))) (node (node (node (lf 10000343173) (lf 102258473984028) (lf 10000343173) (lf 10000343173)) (node (lf 101716705222821) (lf 6641602572536254922782) (lf 101716705222821) (lf 101716705222821)) (node (lf 15772262603) (lf 747678907372978196) (lf 15772262603) (lf 15772262603)) (lf 16443662517)) (node (node (lf 15944059559941) (lf 927847081589604387) (lf 15944059559941) (lf 15944059559941)) (node (lf 12819194023) (lf 7084387492795500675124) (lf 12819194023) (lf 12819194023)) (node (lf 1098995421161226388) (lf 1044936279760633894) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3350935)) (node (node (lf 3422724115) (lf 7379562399781945344016) (lf 3422724115) (lf 3422724115)) (node (lf 134702322458773) (lf 116011228921918) (lf 134702322458773) (lf 134702322458773)) (node (lf 1892581) (lf 2097336) (lf 1892581) (lf 1892581)) (lf 3277107)) (node (node (lf 10551960982613777399822) (lf 918844280247222296) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 141300197695665) (lf 7010402336126691033100) (lf 141300197695665) (lf 141300197695665)) (lf 7449976939) (lf 3441009))) (node (node (node (lf 11208302727) (lf 774708756708950046) (lf 11208302727) (lf 11208302727)) (node (lf 10994520700901422022666) (lf 7379535385880762466334) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 130305886871749) (lf 882786896194338836) (lf 130305886871749) (lf 130305886871749)) (lf 8523833459)) (node (node (lf 112711552868493) (lf 774698303697911824) (lf 112711552868493) (lf 112711552868493)) (node (lf 35737416605737) (lf 9371900851529957670964) (lf 35737416605737) (lf 35737416605737)) (node (lf 2023575) (lf 104465013653546) (lf 2023575) (lf 2023575)) (lf 3326223)) (node (node (lf 83418980732527781374738436) (lf 98959536390168) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1531963) (lf 5239505895649074839560) (lf 1531963) (lf 1531963)) (node (lf 1876069) (lf 17181425726) (lf 1876069) (lf 1876069)) (lf 3522881)) (node (node (lf 417827) (lf 954849988058529820) (lf 417827) (lf 417827)) (node (lf 112713432342661) (lf 792710505600253964) (lf 112713432342661) (lf 112713432342661)) (lf 13429720636300764741676) (lf 3416479))) (node (node (node (lf 79791760605864921497911300) (lf 954870334661230632) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 59926403964965) (lf 7822347315643144585246) (lf 59926403964965) (lf 59926403964965)) (node (lf 113813011087502) (lf 792723699739787300) (lf 113813011087502) (lf 113813011087502)) (lf 140754267570412)) (node (node (lf 10671497359) (lf 927820693310242832) (lf 10671497359) (lf 10671497359)) (node (lf 12953460881) (lf 7822338327135587500096) (lf 12953460881) (lf 12953460881)) (node (lf 761883) (lf 104465416306736) (lf 761883) (lf 761883)) (lf 3440925)) (node (node (lf 253975) (lf 954849988058529816) (lf 253975) (lf 253975)) (node (lf 4362592315) (lf 6494001586253917896712) (lf 4362592315) (lf 4362592315)) (node (lf 15906676901) (lf 17181818990) (lf 15906676901) (lf 15906676901)) (lf 3440973)) (node (node (lf 99517413499013) (lf 837768490630152220) (lf 99517413499013) (lf 99517413499013)) (node (lf 13490512007) (lf 17181016076) (lf 13490512007) (lf 13490512007)) (lf 16040911055) (lf 878288798419763216))))))
set_option maxRecDepth 524288 in
private def p26921 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6ba774c7470ca93b9e0b3816500493b360cd8ecc9dcb030c0d74ee3887a1472770c18b1c9e1952734c15d0a4218e47344edf8a4205640bc8e709b6736cc0de4ec38d523b0a748ce910379397672e83aa8e8f37443e74367869a0d9c3a387518fbe1d423a2c7e30e893b762fb8a8c9db73a0c3e647998fc61e642654a8d8c9619342ae4a878d021a0c2e3857b0bd92a16184834c9463143473e49e38c6219524c1c4f50a591d7e3b0875e92271fa43c5c7c30f151c3e4f1891303a628c44c186ad09de05fc0ca85290e1e2a343328a8503161bbc37b87e30f561c1c3eb8d9f1b460e2c3188ebb150d1c3e277817f032a14a41c88d9f0e0e1c3c3f187ab0dde1fac0c58e7d0cba2a12761c6650d3d2a2e03c818e950b055c0ac8a8515162a26322868092272a244f18ec306b6244a75ac7591db1244e4c184ef03a2244c5448edb0d4e2a341838527070e0bc41d68de719ea1d5430587e31d693b6e544891305e20c1c67e4ed985e20eba76bc15903153b2e2938eca9dab0dfc1d44ed389d6169c32c4ed189461472767c6670d013b360ab81b09d970e343474ec98af20812763c1011b893b163f187e11cfd3b0e7318a308e231d843884ec18a361a023a4c7d30e913afe3e986f29d0f1f8c7434ebd8cc63ada75dc66b0d013ae626586ef0fc61e62730ce6103793ade1c38e7b9cf639fa72ece5d0fc13ad63f086909d6719bc336855c9d6301140b4801b01d53abe251866d0c5d3ab63f187071b5112f624f84bc9d570f6c25c4ea9887a11a2753c49f09713a962e38e489d4705f40c54ea1833606c274fc17d0336062c74ec1b11d371bf43784e5b832a05e472d81bc9d3336d40c54e9782f239d274ac183013f0ffc270409d813a002404f4e9387421a7a748c7070fc63a3e3aa83aa9d1b15cc2db4e8b8bee17f42ae4e8982b239a624c8e689d0f149c3f0868e9d0b1eac38181b086e70c2c1b94e7189d21264738474d8ec21d323c9c49909d205e40ad818b0dde1bc43f187df0e0e1e4c0de84ff095d3a0e3f187e09d0304440d74e7f8a4e0e1c3474e7d8a4e0e443474e7b8fc21f8c73cc755075139de1fd84349ceb14a41c0819d037939ce20f87930ee71f7c3b947958fa61e52738c4af031639be3c987df0de139b61ce869e9cd71e4c3ef87089cd312bc3ca87d30dfe06c2733c58f0d3939963d5870e8dfb1f7c37e4e63870a36a4730c3a91cbf1c1c72ec7e30ea9396e0d887070fc61bea0f9c03b03e539661ed84ba9caf13bc0c74e55888a36ea38ec07f0e3a1f6c3634e538b3a166c2704e519c6e18a4011855c80d7078c2ce806a9c9f1f5c726c7ab0ded1be637c87129c97165470d4e498ae617b2723c12d01c539162e680ab052e09ca076c0b50a3903a6074800b01d938860f3862b1c42084a721c5730b2a08dc2da46998d32193a394c5c31c7d07c602b81d90e520834297853703e238e471f472983b21c7438f87db0fba1c4c39481f10a6238fa720c06309c128de26784d1146d38fe05282609c7b164c2174e3b878e11441ec4e398e4e1c4a71bc1e7066618a418e476b8f521daa71ace070e2538ce2a185510bd938c60758e2f88c61472716c3fd086938ae11a82129c53051c713c04502d1177e2e085de9c4b0ffc0124e23878e12a41eb4e21802a0c8270fc0a10226032a70ec4f309c1386e2b985b49c3315d42da406b80d6084a70bc1a7034a009270ac39306e11b463ee86d08d5f1abc0034e1382260bca708c1a506e91ac6358800687e70f2c23283f29c1f0f1c2b684a907b1383627984bc8e73117c28e46f98fb61ce2362c6c50df11f2628b846a8d7718ec0b186bb0f91382e03384e09c130f2c1f94e078fb61c723d9c1e1009e161410447218b1e16d235ac6b50e411afe29e86bf0f6538162e485cb0a391cfe38f87dd0e511ade35b873e9c070f2c027858507dd1bae1e5804f0b0a0fc235dc6bb0dd51c9e3ed87268e771c7c3ee873a9c03014410946d58f521b526ffc6d30ecf1f2c3b34dfd8c520c7a6fdc1e1009e161410347178f961c5a6fcc5d7016e09ca3d6c6b50f5a14f26fbc1dd00ae08326fac7e30e0d37ce2c785b29be315dc2d94def8afa19fa6f6c4cb0e161f4c3ce4deb80aa16241064de9816e14726f3c6591bcb0eb46f1c7d10fa61d6251bc52b0d3a145c23e46c38b4e16a451b46c18faa1f5c36086c30eee1bdc20e84c9031937863e187769bbf169c4bc45bb8b4e294a2dcc5bb0a7e16e26eec49f09e213825bec21f042e2df26edc0ab051e038a6ecc427084213826a6cdd90c2e18546a64dd999ee184467c4dd79ba6180a6eac3790ceb19d4339855c886f36bc0e681a1004910c621b84cf0861374e2e885cf0a3937463ef87929b9f068405c4dcd8a4212b40d78dcb8f2a37263e986fe9b8f10ec22a478d8d861e326e2c3fb1b8710f423f4dc18cd636fe13383769b7b0fec2414dbb87f611fa6dcc6710d4136de33586849b6b1c1c3f186ee9b671a3c6d8c70f0f561faa1b9c19b06cd0dc61b9851b06e136be0c0819f039936b62ba85b29b5717842f2855c824b0bc424880c3024936a629481951b41369e2f185e70ab93696185834c9b4713bc32a4da1870a367a27bc60b0c0e35ca260c499098213dc2574d9f82fe06f26cec0a9015a14725bdc1d903e52d9e5bd8033005a2d9a5bdcbcd00522dea6cdc04501c9) (q (ReplayFast.packedGroup 6 0x38841ed8f509eaf138c04984f503a2290c4fb899102f238ec5588e210c6e3a263188ee09c77264427781d1148605e44fb84e30a4238ec0ac87d10311396e0bc819503753946741868c9c7f040409e478d88ea18643c687c4830306040124aa58b020fba444c43d08f9221677484ae829f06040a7463782a2055c25e8645154918ce35c879e87f326440e88a4302f20fe427784e3031e39343eb86590b4e2e840498aaa87f327dc0e883f9148513e6080848287f338ec55884f10a5a1a9c559899102f20654294806f09de138c44488851c7e2a940ab818b1dc21bbc72687d10c6e18cc6fa8e830fae13f427c81bb0cb21a343cc80530b46169c2f985f107f21e7a71fc4f1132205e432284bd02a2062c38386ee9c7726440bc806f09c614840ac8ed70fa306543e84e2b8f3a3d1a700ce6f03111f4637786f11bea1bf43e84deb8c62368a6e6c6af0dcd2df602785850415196e2d3865a8fc7199434e47df887611d23eec78708e91f6e75384bd02ce0fba3e9c04d07dd1f460dd81af01de02ec17e813c89c7138c4fb406180c213823e5c45308ea1e1c3bd47c38a4a3d5a25cc49f09711ee62948e5a8f63148474446c189da1b023d7c1e31c011eae24c8dcc8f2714a43c947a983ce39420f9c57103e51e9e0ed8e3e8f4b15a471d47a383c638aa3d0c21d16f91d861108dea837f14a40df431183be0c42106c1db041909860ee826084bf077412f426383ba098a132c1dd04c90f561e383d487af0f1c1eb43d9878e0f62258c499096107de0ec81f688ef149423b44af893212ba255c49909551a3e293868e837714a40dd41c18a520702346c5270d191a4e293869288eb149423a44798a4a11e20fac1d903e907be0ec81ee8e4b1d8439246e58f561b92381c7ab0e051ace3e586b28d631f7435847658fba1d9238ac7dd0e291e063e187808dc71f0c371476f8fa61dba3cec7d30fa11e6e3ef879a82831f7c0a0477d8fbe1df2398c7df0e611e3e3f1879c8e9f1f8c3a747538ea61e3a3b6c7530ed90fe63d483f88dbb1ea436e46cb8f521b2a374c7b90dd11abe3ed86ae8daf1f6c36b453d8f5e14f23cfc7b10a79143e3d3850e8f3b1e8c287479b8f4a143a265c79f09951dbe3ce84ca8dcb1e8426546bd8f36132a1fcc76f07f105063728140800f1af400346b38d66001a775c663033a3baa7aec17f037b14a40de4eab82960c72710c4f31d551a4629386909b4314a46d0459b8b363882707c0391c1d1ca60ee87289bfb079c6fe420b83c2082a104c1e104110fae1e583ea87e30f2c1f8462f894618ba0a7c4a5029d08160f08204840f0784103420383c2080a109c1e3042512fe24f84be8977127c25d4447879e111a1f6c3cb07d90fbe1e583ee84e70794139431f83ce0c7a190c1e706410c760f3831c8633079c18c431b83ce0c6a757c64b1d5d39160f28e449bf307946fc4f5b808611a27acc04301293d5e0dd850b08ed3d5621e846a9ea700f404a4f518cfa11ba7a7c54b0b693be624f86411df1399e3268e669e9b0cac6444f4b884a1382736c5a108591e0e3d587828ee71dcc3be47778ce239b22d6c07d0b591d1e3a386568def3a740c345ad893e13bc2d68f4b0cb213243ea87d70f861eac3bb86f70836061c1e8815109753d2e277807d0b5a3c1e778818e957710f423344e39e0e1c3c55d84e31e752aee7a28aba9e9316a47a3c4ef0cb13d16353852c9e8714a40bc81bc9e8314840ac8ea09e7716a41768f0e9d9307847644abb9e0e2aec79d870e9e7f05440c34f3b9e763af478689989e7b054425e4f3b931e3c3617684ef1e1a39d279cc3811cc23cde2628de69e6b19a4333855c9e67146c34247758fa61dd2382c7610e093cc62908159030e3a6c7504f2f832a367a796c6591d0e1f3239ec7cb0e791f8637787e30fc23b2e3318eca9e57198c1c683729e5302ec22c4f2788063c9606e80249e07042c6de44ad893212b225cc4b91d560f842f64ef782ae3bce78183ae8de73bdc3794abb9576398c7794f238a423c860ac8e709d5b0e147568e8e9d2314a47484f1f8dfa1d5a679c2ed19e53c762e38a8c8dc31dd43e986e09b170f4c6c54ef395761c3c4c885a909de3bcc778cef10ded1c1e3f187071b3d3b962918ee49e371f443e987be9e3307841a14f1787a6105a35cc0070f521ae278ac5730ab93c4e0bc818a9e2301dc0c74d9f8a520e446cf4ef382f23bca55dcabb14861c3c17685a912e213bc787c6591e1b1f4477bc7d31ded3c2e32c85f31df73bec3ea47878fc61e1a55dcf07034619ac1cd81d115753c262c7860299e716a46f34abb8e1e0d6c78482eb1e161a9c1838b2f19e633d428e8387091a124455d843d156d3c2e784835b060e1c3c1758cfc9e130d6c387830705da33f467986a7070e249a0c8c03d01c5061e0c884c5030d3c1e387899109de39d43eb87ab0dee05f47794f058a1a13f40d84f0383163c0675f87589dff1264273815d0c7214842574eab893e3aaa72cc49f1cb13bf61c383a89df7187c3e0c7c30f813be61f084b89def1d641d74ef58c861a12779c18b031e05440ab815900fa2a945588aab1c1b127c3228e0c9de31eac3eb86589daf13a476b4e758b521962730c5291cc1397e1c081790752397c73a4eef9d36062a776c6631dd70e3c6d9c5271b653b862778ee09b93148c06186f31b92) (ReplayFast.packedGroup 6 0x270a372c6e50cb124de1858936a02f024c27a8434a02b169c56c4f218a4205f47905013832a3d0a808c0c30a4606ca7c5c4ef1f153ba677484aaa01705fc805500f888e14723a5ce650e9540361a9816ca0170e2c6d247c387ee1f0a804c7170da5400e801900b2012334a805c27705062f5a804c27d17b5400e63e900318ed401e13b828519cd401613f8d06a00709e45e54797828606123c8c04b081b160c1054407812610c20c6c499080e1e443cb8dd10f321b143e7818d081a195a74cc1791d323d0a260c04d1c11101e24c84c10962400c0c686ef0d8a1e643ec8406a007102420987990f9a195a3e1c0790f8540062c9859109c13ffe2c186489fd715d47f54d819b0234b41938c9e9ffb15fc14f820a9ff705f46d24ff58a3e3fd27fcc3d309593fde1c98dbe9fe7099c150474d8e9a1fb27f3c17d1dc13f2e1c68da49ebb368c740cedb1d951f863f08f869bd73f9c216417382ae062a0b6c173001a05b24fac10b1b89223e4fa83f91d02223c4cb4ab993062ad2543cdb51f21224633283951f963aea447c6ad03a6292c0bc81d5124a223c55e8f2f1dd61c2c554879d1bd63aea447c88f112219945438ab915523e44385879d1bd61a02776c1571dc12a1e33283b3150e3b0c34086830bc215ec5464c258016025a55cc671072a1a841e28601057a2ae40788c249d030fe477689f49c0305e40ca84e902b2148470084af0f221e5c6fa87051d0206ea776c1d31fe625c47ae89991e5e1c2c3ce819502fe1ab4776898f1d7618c427386549ebb074c7f9897103aa139c7ae4ff58c7222127aec665032a237c35686810d0618c42ed89831326124c2d386510f9a1f546fa87c11eba18641be85ef0d413fce27481590d5a14840e98ff51fe622140cd86311d7629027fac1951fe705642908ff19d3a3e1a05ecf871b6a3cba003c0c3017a0f543b680069fdf011c0714fed816200922f8c08b00490c361c686630336149c0be81590a4212640c586ef0de21d1474187990dfa37441a683510d2606bc256830d061e01642c685f1017e02f42b686329fd715cc3434fe98e8a1bba7f3c0431c113f961e7851c880f101c32b49f587f207540e988f513a225744fd84e90d5a3f844fc80790b4e138c3778e4d1bea1f5c7c8865713ea3f8e3188eba9fc31ab44c14fdf9b621a42543c66507662a1c3504fdd856e0f127edc4df03993f660ce838b1e853f5e2be84328e0f05e40ad818b1ce21bbc27f87069fab1d2c3a48e6514631f9c5184fd3808e082a7e8c08b012200927e7c5af0b6215727e6c20f04a53f2e341857b1d863c743504fc98af619227e3c5c70ab90f762d883dd08593f1607881ba9f870bec1e24fc18ece0f527c0c19d1f013efe2ca800904253d960be8f648e3707dc2fdc76d0e3517d62fd85f50ab93ef62be83ee9f7706540de4fb982ba316a7dbc17f1dd51d1e3a384aa9f6b1d1c25746e58dca1f5a7d9c4eb0cb53e4e37d8df50f0e3e4c0dd4fb189222fd27d7c4030212370a7d6c7110fb13eae05380e29f531e7432a4fa78ce21a927d2c4db08693e8e1fd847c8f1f10ec3c74fa18a3211aa7cfc0490b020fc27cec3f10afa11aa7cdc1cd1f33040c08380249f2f083c0364f958b0a38227c9c4c908ed3e461c5819d1eb93e3e2e385ec9f1b1bf40d74f8b80f2138a7c4c0c31ee93e1e0be8ed69f0b145c3424f838f161fa43484e7387a6147c73984ac9f030e3c7a14f7f80920fba489c47512261a323e1c17901e2062475f87c281cf029c0734e019c0212ba20cc3d102a212ea0c7c4ed0c6212fc1e8818f08313df628b846c9ef7278c25e4f798f021c027bbc50d035d3a4e3328e929eaf016c04b4e6d802a05a2558c3a1155b19c434f4aab8f161c3204fc063013d27de0ad8e7093233cd428e49238be61a3231bc5a108650fe61fc899109de248c31b8aab00f23d5a31bc3f903ae3db44fb8923132213d47368aad0186124455886371eed3dd629186fd0efa3dd27bbc52309de05f4770818b0c621bc475386fd0efa0f447bac1af0a17142c22a4e6d89ea14b41fc81d71eda2ac472c8e2107b619f4233846f08822ace02280e2956327dc5588ab31322149c7364f73887e119a7b8c4751edf14243464e6d82b2148424c84ef02fa3b5c37786f11c9a1e646e887d707ea12b432c83d11cd93db635386650a5a13447494f6b8a1a1a3a7b4c26f06ed3d9e6fa8e83146328c46cf4f658c72056c7704f6389e214b27b0c0791ebf13b47abc5a71e7b3bc42714f278346073273ec03f012d393e00d81689c77180424047c38e161e243e14aaf89c6393c6d141c18722070473e418f8992063a553c013012d290e331868e91170f4423748878c623cf223dcdd308f6111a3e8c44108d1138e0be818e8837010c1f643f988362ab44fb852313220744521817907f2138c2478aab09ea024c2778e3b156218dc3e8818a83831fac73281c0883726440e88a4302f227dc2718f5f155e10f47ab8aab09da169c443806f025e04d40468dc308d611a426783f50afa0f4420d83f10ef218dc3628188910f0fe47ab8aab1ebe2abc21e81d1148627dc0ca84e31322221c4458e3b1562127c27886370a5a1a9c5598f61071e2a9c33582fd020214746e1813d015206947934f6189da05e429481bd1b661c2c2828ebf0ede102c0c44f5f87f212247ab8aaa9ea3))) (q (q (ReplayFast.packedGroup 6 0x199435090790b8e3a143868a890c960c24761864d0c8615fc1a38343208241fc1098cc304e6002c00d816aa0ff002400a816aa0fb1994354864b0e1a2a2483a507b8c861a0283cc6a920ef19943414fdd86a63f72661ccc3195917de32682130bee41a27e1c3531f853a161a58e84a0a707942e9905304e541d61d2888ea0d3005c00c8a8ca09f15fc8278206a0c30104667c57f040d2f2601b803b00662f22325cec30c96193435486650d061c3482e9061199e0d2c6af4cc386c2330a830c1e3042600646d3505d86a60c041e2505585360cec1e25053803e2a3278ec18d1f853a163548d5e91030d8467647a38186049a386c6a90cca1a847e486830b8e1c340f28ec30d523a12386cec30d52199435086830b8e3f2474281d51d861aa433286a10d06171c2688fc91bde413c386801d03c21e8c44085eb1e391e8e18483710d521994341870d0f4617ac3548fc91d86134433286a10d06171c6f7904f0e1a0c241b887a303c200740ea8f1d81ca0bdc15047a38616220a386c3091d86135c26886a90cca1a8413a90611f921a0c6f785c720aa413c82987a30e1a0bfc13a9003039e36740d48e308e1b3b0c35486650d421c3413a830920c241748348ced0f471aa433286a10d06171c0f28273003e3c72386c2750e1a3c7433286a90d423b0c341905520ba079480180170c9a1e8c839cbff04fa33b2386c30904ea418438686650d521a84761868320aa171c82e864d0032007c13990030f4607ac17d8878a0e3169c6bb47a3991232443d18897869631c2386c70d112e3c72836c583040924e683680c9018224e2837cfeb0b6941b647c80c5141d41ae64a8bf50506340a834c27506c22fc4140827d1ab241546485067851231da832c0470405418e0c683589e3b3b0c26886a90cca1a847e486831bde3c72830cec30d521994350837103ca174c7428fc8a0bf0d845f8505d9d86135c26886650d52415c7e4505ba0820d6282cc1d511c141562e3857f209e082a742c4d10cca37bc7424ab39b3a2aca6f7c6411bde3a9a742ce85003e4162742c665151a190482a867e98d7088463547438482080a196c631065a3a143a1505989a2413c8298a8d0032412a82bcd9d2052038a82ac4d1206a3a9c2be90538042008c54650518afe0812827c00f00222a320dbc523019206d20d6c1ad09fe06da826c5910c9d412e0b48025079612ea824c0a701c9411e05580e4a08b012c02784ba910f1e7475f88869cb313cc7108e59208718c40a88fe68a07140c23a5041831a40fe1e08f628e1b079c0f28371112911de386878b0e1614a407883f70ede140c23b4f8d8e12030c2918f8ca07b13bc0c5488789de221c6d1503b8f3a3b4a443c887031540e627890359d4e40d425e5037897a3a9c0a39035809a05a27bdc4ef1f2206743858e990f3a05447bd4fdf87223f7c79741839b5e060c0e684370a32100c23f418389ba060c23f9033888a0092818c4830902137428c81cca05f13cc72c502d89e610d2815c5490b6540a602280490975409e10782d0a04b2a34351502381ee03ec012500d811a021c0124ffd808e3ff2805c69f1dbb3b743504fcb8a860c6a777c51708cd3a261ea87650db103f620180fd08fd39a6006831c9b3f1d2c4d94d2f8592073262ececb150517ee2fd83d4829f067c0a74add84ee33ba05fc5eb0d05001e05f800692633bbc7664707807a0392186c1a31b8106361a983bd07660f040e9830d031a1c1c7e48931203a25fa498c4ef02ae05f40b986ef0de21d146e88eff15063f2c4988a6495af18e462c47079f921c1a498ce891d751c1e383874b032a2b5c1c88f2f0e121c2c3888dd10f3a1fb477f89b11fc61a44498865295af27344f9c4e71cd11c1e3a5817f032a07541d284ef02e6055c74c86f107221bf46e88eff15e6255c75d866b0d0615ec324862906e2099c44780c1035906361868353201a0ecc1e081d313e61c1c4ac89df13c213bc0be863902b6149c0c6898313b11c1e3a58ad70e0e25ac4b6896109ce2b7475d4ad78c6218e475d8a128e0f13bc0bf852915ae31740ad8707031a260c5114c5d89de1d2c5178a1315bb19ac341857b0c9218a41ba81931b3e3ea4385474ba0161d2c7c84ad79d761a04333831b15ae28bc5098391061634ba56bc15b0e0e31741c58a1493e70d4c1d983c11f910c361a983bd07660f040ea81d3061a257c4e9817d11ee27cc7e48a0893e70e447db8fd51a2227fc1a682e9061227cc563c26706e1268e3358374861b0d4c1de83b3078207540e9830d134a25cc470849909ce14a40ca817f158e2b5c385876f1346199435049a393460fdc4c1899e95af05fc7c881bb133603c46dc89a38c02268a563c4e7134e0e44797870b0e221e743f689a70cb21a44498c60d1a2121862f98690861b0d4c1d983c103a605f41868a5903aa24c4430870b1d7e3e2c4c18ad690c306547978f9103762b7c56380f11b72180456e430d82b214841a983b3078213bc0ea81d3031639c437786f10c6237d437e8dd1095a0f1c811886112123aec7e48a4f061a296a811c353201a0ef41d983c103aa06540dd81af20463cbc7e48932a047044c6224fc99d86199432586811f921a0a0c0c183030140860ac84e9203f065474c501d82ba406e2908f2b8c7222123a8cf2b0ea21f94765488589ce221280cc4e709d6) (ReplayFast.packedGroup 6 0x43d61c48e610a1a39ea748c19d07023a42743c389075a3a443aa850d1d0d43ce7e785f189ea0fec2168435008617c2878c38921df1a3c2868f42a1db0e0c72ece5d21893dae6fa8e831ed606fa783c4ef1e0d43ae3c187c4a1d3356467383611a51439e1398541041543962ee861ca1c7127c3328d9ca1c3035406d8024a1bf139c3a350dd9c3615cc84b50db87fe3e5a86ccd011a1612a46214857886a10bc42ac5771c111f7602d803d013114f624c851f0f35130e42a8857004902162f98f0b0c3e130c3ee87ba81071adc29e4001810600040424e73891e169c73950d786920d0431483209dd313ac28f83d30c723ba286ac6630be6244a869c6650d3e402c2688dee9feb13bc0ad8ff4a1a3149c74187990a0a1a3a867c51f1ff135362a781e303ca155430182d290433534410417382fa05ca866c4ef1e212abe2778aae9e7b13bc79e41c182fe0702739c4e51ce5432e2778656a16317348585005807e0252271c2772009127627784e2828312740a050af8b0242ba864c58f1c3517de05585f68e8701043a1501989de40620f9c1d903e51e9601a87a4a18f13c425d4791867e1e4277cc4f31df1431633183830d1d430e3358a88a1830c5475750338906120420190329c3b127c70e50bf8a3a11ee059847a8f9710ec3e550bd8346320285dc399039d42e62a685450b6942de2788ea69b1b0f3c1e6810108fd31d61e583cf08cd2e361e583cd0a9a151427a842d085e024c2da4b839b1a344c3048d8e96e70904103482d8b4e20b23d0cb73171a1e8463a822317053b7676e8ce286d70dac28e4cb58cd61a0a56ecadd190d3206335851c971b2dcc5c68c81043232d285ac243214942ce0cd87b0a1630a442f640f981f2111423f50af896e0fc2856c26704020a823d8c4e90f61173e2c785cf0ab93dee1c58f7a9d0313bc740865887e701242be83f2a1570e2c49e476183b61d8237cc6f90621426e84d8374a153017c04a50a7801e03aa667c047199d42962bc90a3808e081a850c6230621427e0ce8f42a13b15e4124908b8082081a11ec23d2115426e1568378a13301fc3658718a12f15242f6509584d20092849c5950425424602f805b05a9423e2ca85b4a11b09ac151508592220e0449e5081a10a42045384e399c7207da845c5952113017c10950878b820982783c1791e0d402639b8717209138d671a906e9123079c10788910aae0092065d009019542161c8838d14b9420e02a9054a1030e2c574507d814a098283dc5c304c141e608780e4a0df015c82a505d80ae083282ac58b0419414e02b904b8b120832824c03303dd2e1e1128227170d3f261a184b706813b0e01a83d51bfe0332693c02d16f532e603f8c6d8eda1b325bac629063921fe01e8129209121e6214857700860fc242fc145015e009242ecbdb18fa0a24683483b808615dc21483ee9043351c67a86131a891ea62e6857f052a17b22fbc293008e03aa182c5a71095073e35481cf20ed0c061908346839f19941808879079e3b0c26b851d0046007c42f830110f20044011801f00323b0c26886650d52073c544904a839f1aa47e4830110f20f3c76184d70cca14740d181cf0d0218c400885530a8a006432685ed20aa4174109906f0f520f1418280950bee20062d48c8d172a086465f47a98aa615143d48ac68bef200443f885d1076380441041cf8cca1aa41808879079e3b0c26b851d0a8a17dc35085eb039e414c1b78d2c839f17ac33286a9060221e41e78ec309ae147434080110aa6008c00f85450c9a2dd407181cf027206a41e287a906e12dd61808879111b0f3c1e5846890bf074c0d4430183aa3b0c32686a9111a41bc0f281e703c217dc1808b7f17ca217c6924883880a16ca42fc1e503ce0dc4441838b03a6217a446c1e70bee2dd4180888d1a4d0c060f281e1001e00741808cb8911b07940f081e70bee1aa45bf8be50b4e260c4464b7f801e00740714b7583ca0784007801d03ce17dc5ba827501c62f925bac5f716ea07940f0800f003a2dfc16e8c6d0e1e32e615182a10bd60392636c1e103c6079c112821f18d92dfe2fb81e703c232e45bf8c869973079c2fb870f05ee33ba5bfcb7503c6079c10d8cb896eb079c6934b7396ea089410f822916e52dd65ba822704362dfa635d0791a192dd66358b74a0f3327c1418bfea0e70034072506999ca325c13b8d04a0cf325c5fb82831a09413e2f2868290f321e4354866520f61aa43328ec309a237bc7e44be5990e335c13e8be49fbb41cc64f4edd992a09f45fa4e85869222460a3832090f33b0c35486651db91c36386887917ae09fc5e548798502419a386cbf9193209f4673464b850235aa2fbcec30c9a1aa433286a10c9641e42e3907d1fba413c38682c3042617dc00480130bca0adc07590028e1b3b0c32586a90cca1a8483c85c71fba413c3868a89061221e483488790e1a1aa433286a120f20ac40f28ec30c9a3f7470d907d1d0a2a2444886810c62420c8428f21210221fa842d0811075420e410908185c616a465a506984e6414c005801b0c86330e0b5834690f33b0c32690791fba386c742830906e233242d48ec30d52199435090790b8e3f74661870d10f221dc83d8a8c9fbb1aa47e1870c99871aa433286a120f2171c742864b0e1a3b0c326835f210241a48298cc31fba084a840c35f0d52)) (q (ReplayFast.packedGroup 6 0x13b4545521d84fe177a374c1610dd20f6290dcc9f18b60c94696521987fa10ca7c1c4851f053ed60a281a89a5f139c7da44798be611e2556c39f03462ab46dc84df1a5d31b663683d4a23f447c1528202a42f010490ac579041105c6252849f02e1484e25e92118c520c6a897c33f225d483e0298029022201fa906c5630ec2482e1ea87650e3d47fe773916690bb21748ff4fdba17e3f6a8d9c4c5099210722eac5d504e511e63c38e8308f1443e0a891b2987717342e48376979b0cec8874bc980be08c404d4bc5979230ec5e28039179930ee01880351875482663d8c8d043e31ba42ed20910ba0a0c5fc520985120a145ed51ff993247fc42e4dcd8cca1a9c34047b982ae1ee20afcdcd02bd416e0a281689edf416c1ab44799ede11e2903c41307a948160ae8bc6a4071d7c76a50f98be62ba2831d06306ad436e04590daa19f0e1487c447b8a3211ea82bc4e5219d1f7609487dc9123127c82b448b828e224223bc48b08ed480621f85d8a20f3a0c8834db382fe36ca7d3c39d1f4d47fe1438bcaa3fb246c03c8a9ea3f7084412c51f98f22449434251f784ce0be41524bc19782047460d51f58c0247928f9c26f017147c66e282bd23ad47be3ac918ca2fb45f487f8452a3db165c3274ef580923bd27f2c4a11fc947ae2d38618a3d335ec675827b1a15479e2518648a207079c88151e58202478e21e8480a3c317ac34251df88de11ac25b8f848ed305e481e46e98dd21da28eec4a509460c82884c65d0d0904160829108a3b7136c03651d98bb61862310c2e90c41439617490e4a3af10f47d151d5873a402a768c55d0cea3b425dacbb5194e08646684f838be63e0c3ef51d3a00216d28e8c3f50865473e2d086189ed3385c7b48024a39b17cc50d44af82b212ba8e5c0bb03594726007802102d13bc627785a91de23b5a8e3c887146147166ce80ea8a7b13bc0ca838b1d31112e225853ca38712f425f84f31c053bd67048ef5238315f47044e7b9cf646de8db83a8a37f012c0b84dad9c0e083233fce67229236b433f50af809a42ba3c9c6390f2546f60a88ea0a37736ac3424ff385f23fca8dcc4fd1cf546de3ab86fd1e093cde17685a91e6d39860ca8e60a36b19148b351b38c62459a8d8c21d210546be0f381e506e146b63228684a35703f470b51a98aee16d28d3c065042546962be857b1d4d468e022816aa3433a6c789519f89de1b928cec1f904ce0a8a720c3e908d1019e0338e40a337016c012519987563c7c0d95197832a1eaa7cecf9d08d1465678f91938a4603240d943e78c8e0f9c25f51918aca07da299c75f1df90c46188853303ed463e06081b2888f3674223518d85ce0eba8c5d02901c93de67bc8454a31309342dc5187a30e123424989c0a30f239c24488eaa30b40ec75a4f9381e210ec7c981b2a30736a481d870aa1fb3c7c1d7461ba1fa186a8c0c381075145fe2d485a71529021617685a901091d1e28f83d30b4e1d1a8bec4e70a3e12aa8bdd17b098a3a428bdc3811bc93a1e0bf8e869e730bb42d48f388e8f13ac3a351798bb611628bbc6430c7e15728bac19d070245d42628e60a2eb0e041d48fa99f521d628b9c3fb09ea37ac216858122b21a128b8c6b50da53c5e2478f16a2df0a8c15085db1e51457e701915f07dd37966f28654a2db0ddc8b5c5d7088d371e2438dc6a2d3169c7a3516789e212f28b2c3ad1e0240f28b1c4f507f610ba8b0c1f906b538961e68e24a2bf15f41514ff98a3e3fe46e887cf1da545760a890c6a2b713c48148aa4a27f3cd489f50fda1fa0eba7d6c6311f5937ae1fd84f51bd643da8acc57d0ae610b28abc5a100de43da8aac24d06b9454e36886c8a2a31d641d6512989de0e24894514f892203142ee8458898f131c3cd514d84ee327a8a5cabf1dd62b4a8a4c5730b65395e3ac873b8f3a3afc3a48f471b4640f472b834d06a2188c09f873a8e3b1d8402a871c8e770c4439d8760a28f190c31f8e8aa28b1ae439151438c82179c342514189de1d543ac87450f3a3afc1a68da30652062a89fc6830d0218f46d34f1b8ca63c6c30c513d9912347c1928c48a277394c10951398a8a15342d95137a00216ca4c4c98900f623b289ace830d213e560278f949b17169c6c551338a8215242da5131867244be0258208a25b15ec85846218bba1882895cfd507220d32894c6550f9a43be6fa8e8321dd449e2d480771e0d449602591109d0b3a141a145478a8e15542f651238c56193a552c4f1097a2a9486344fb8b9a09ca22ec1e103ca0a8222bc45709f611727d6cda31f5a3e42890c1f905413b6e03b85a91e79354e76d8ed299f333e46a9860f1a8d447e2bf820888131024229511d87fe022c219511b841e095a855c3912155446602d8094a147160c14c90a2a22f012470451158af615f425f511387fe10d2888c57f04153b860bf8ee084db09b41bb510f8b060822041c34d06a20c442c6808294631c2c518510d8f3a1d246d1834d0c620c241a250cd8732357a543ca872199442e13382d2a21304240125107871e290a260c57d098103e61fd80f8a20b0bdc1e2510383c20d02880c685097313cc25c50ff8bb618c434250fd8f821d6a87dc1791dd5245e2d385a9122d43e61c3837f14cd43de27a8e769e6f0e2479b8e869e73067479c50f185da0b9c3874e79871239e46fa8e8321e1) (ReplayFast.packedGroup 6 0x24960be8ed50eae1d6437e8f411f5a249248fc3871d7a3fec490891f21863aec92583a692bb074c1fc86a70a56257446f892702fa3af41c38ab71df925764ae89991d6a05f475f88871dae2af24aecebd070e0bc44b884f9075a26544c7875502160e6c7419221206123d64fc86ad0d4e0fe447a895d13fa27ee17884f893f323d44ae8f61130627e2205c15d1899049609281d520e90496092840b24c62572205c12507f2291452489fb08161a9c51f440b8932260c4fc81790a5239e42d389fd1e7a467c33f840b1b25292652283f9240e29244c19183156929261fc86a71cf22af2522c3f913a2398c51fc17921ea27f24e8c6a71ec525c6178838724ba3a3a092c125147e075a27cc17d070e43b492c412583aa27444b883f902fa292452289830d4e293475e8527070e04947fd873b0fce39fc34885050bde17cc30684f9233d29264b881d507f227449328a49149a199420289711da6169c33f87d71aa239341ab8f871512292a524c97114920fe2932c6a7149a29260be8ed30f9a3a0c3c384eb070e354c7b890d10bde13e652483f509f119fe332867e9c4b10d421883df1c493dc61fb84890be63dc283aca4120e9406e0ab901a9ff7055c73d4d539aa61a42780cf011a691d363a68ffaa4c7398c1fc52618f9a196292fc4f1238f05e48e3525d9d06218292dc3a503ad131e2f9868d21aa131c3f25259956e0eb283ad07503ad4116822840c954b003c8e48aa4a4a73cbc92987089b37029c6cd525782fa3d0492ace9b1dad401e0179006995f32fc1128caea4a71bf48084f1182fa3c42928c01f004606a47f2524f8766073a51fc1d3147d121e2918486a49b1bf47a0524b8c623c8223bc4eb08ed37de02b8df701e61b7439152238a3a19946eb4f7f8aee3dfa132c0a508e6488c132524983ba029402986aea48f0d7c1904e238072388a922c05d0129428609f90a09c8f029c723524385761f8a5b9c04116e549060218fbca4730cec11f90508ec3381c3b05237a46e031406488d8a46f23a40608966a46b09d40744e57880a025a35dc4a9007204fc31183290d752ade8a08e5692a328a491b895124722adc4e48a29246a0b9406090fd035948e691c924092a307444a85241939228a42779235247f0ea491ec7591d7e3a8a91ac159246946ce03c84930b4e0eb43ac87751d7e46cc545514182fa450291dcf99086d48e6480837f15e148de7318a7ca46b2c2c0a88157236a2b6a919c17d110d48c617a82a0a26b0e2489a52218bde1a428e5c1512395481e1c29020a3fb06042704cb58bd632d2256c159095912be29084ae9e03055c78081ad0dfe1bf475f8757030e048c1d74f018242047c1d78f01030d474e3e787d70fb21bf4726875f02ae06b48e981869f27042c2f790309e7f14840ac81ae9b8f148c0618dc6831f3cfc0c74b7586e20ddc0d28b74890f065406184871f25474e08e83aea2a33afc8a8512f8a320f7c06e8468a1e315e48e950cd8b0644ba803c563240d3ab60d18671073e0dda3d3c58b0b86488229bce070e4e37dc29b87a6976b3ab4639822117693ab60f4822717692d9e0178b6681db37e42e680ed04e529063568f62947f25c41d2888f1d5a29343568a3f0cd62904785c17d1d963eb43f34a3f93a225c40be83a5111e2a243408a3f1ddb18c47764ead874a223c0e786a90cca246c1d98a890d02290451f863d06160c6c68f4a4784b609640fe820f1ed11d6e2468f0a824b0e1c1d687551d063ab4348875b0dc61d643ce8124920f05448b341258bde3b4c2f98a45149236f48eb80ef0202291c092890686f7079c0f2837a9f8743c41fc82e305d22452223c4470a393eb627888869e9b16446ec85b898ef31dc27bc4f71ad218146b54c779ada35d43088d7889c731dc80384e319a531de63e8c9904f631da4a2c9451891255e64483271a3d25167a68d3c9277090c764491b872a073a136c0251c2e09b2487c23b212523b601f824b026244621d3c3a720c6255c69f43a791da0e9c4a2895703a6243c49d891b0b523c1c4c1894892770e9c4a2893b12ae0e4c7e14957874e1ab44a2493b9f5a255c49d83a7128a074c48790fb11d93eb61d389450d5624ec0e9890f07160e9c8668944929f3eb46e649018346253a1d3c3a7121e398c48043a7a3fa0e9c4768da312a718c46e643a792ae0e9c0d18952874f0e9c492894f12a73af449d494f873637021d3c38712020b9c1d387550eae3a0c37e868f12a614348c9894ea3fb1f343ec8e830ebe47f44ab90c51276068c1cd8dc1231a24928fed18d1daa249449d830d87420c324a9c3870d2217bc2f98953222b042c8f1507d82ae270e1c38e7a931335f464f827f19d924c654687e28df3055c4984539857a0732298c5310a721be40fb44bfa22a12fc25e846509e63dfa4a4c98923fa01f403b8948931326244e145c18b8241f288bc44d08220f5239ec2750bd90c4639587170e7a0c4271ac577222d34ae2bc908e80d301ac109806909c1316671a81f4988f0a5484e4325864a30e464e8329190d0c961928c47064e3162192c32b064a34aa917c01300160252916c25106b609442c88399209a150c2da46e980721ba2915c6250c560d1a914c137007a376a913c42b0139058609f8160a44b0294394922381ea1b743975221841a0014130521f8742180408590309517)))) (q (q (q (ReplayFast.packedGroup 6 0x13bc75146bb8ada1aea256c4e909592aa62b49116949715ac90e43d98ae20f622e0c27b0b81266619490a0932701bc5b344af89d212ba490c251244d235e2b68e22919301045e448b19b1a03c223dc51108f522b6020892091530a6485a48a7853e333a43ac0b722d5020e264808290df147c8be486d82fa4432003c3c7000d21ae2738ff890cb124487246218922188241bc17f22550f6601d83d88bf7091c5e641f38ae217ec0f9483380960ce4101482f80920fcc232902d1f79209e413882f18fe087c653482f8436085c689482799a232cc1128c72902f209c40b9208904f32bc6374817842e086c67b480b92ce26b43a889c88fff15ac69347c396f614bc82e47b98a863d3a372c2f52339154e185838b033a05fc3dc84fd06cd11de2d38d90831717cc7ef40f181e21ffc0c5899303260e146d0870b1bea1e743aa84770c6e3b4c3fd8b8d109511de3ff8e630317062c07887ff037220bc2a9854d08ee232430185f30dca22e45c681d68dcb101424485a72272363a23bc8471326064c29286a702fe11dc4088b8d11aa20ac45c88c520320fdc24c8eb91f0d11de7e2898308ee22e20c5c6ad0aa61534078891b0c0619ac3ff818b03aa216c34088d51066205c3188e0111ad062e41785f31afd03c60c586ad01e1062e0c587ff114e398c42140f18316210c0c586e50ffe1f0c3ff818b037220bc00f8019021a202c0788983115244e42d38c348f87229c5c6918311511b963ff818b105e1b940a88983115213ac24481d510161f0c41346e58316210c00f80230ffe06e40d4818b0796431c456882f079e12842a686e52446209c43688b08fff062c41b88271086235445681590022008c0b5882f0ffe219445885530a9a180c2f981d118c6123440548659086209c1e784a111aa1994456851d0a4205640c98ff0867b431c19e90b6906f28fc3ff47898f121f9c7b8479982fa1e6219fcea7067e12ea3ffc83710ea20bc2a9854d0c0617cc6b6848d09121ffc5c6886a906f062c432881f0d4e20dc46a886f1fc63c824c9c3cf09423202379c6f31d4523362848e7e90db05642f98c689063037c2f591f6905b02ec8fb41bf871e06fa182c6631245062e0c58305105a20c446a88d721f6074c437483183160d7c372482d91aa20c2182c18b105e0c1400884a7004605ac0c5835f105e154c2a686ad0dca180c4c19139119a0564419882d10d923366338c690b4e17cc46646e583a61b92182c6ad130644e442583050912364a409c0bb1e7d131e2928663098d1fd612391308c6f0bc41d6418b90262e34409818b105e0f2c1e689931496266427a87f51e823cc437f8e2b00de18da526cf411e3e3b62525c7fb14960bc48768dcd10b5292e17884e70c6229267d483ae9327204c0c5882f13260e9c4ccc2f1091a26624fec37f2331266627a83cb079a10b421790b9049e340a4c9c813002213cc1e584bb0046232c753498d8eae3b52436c5f31b31204e41788132272149435388d510da212c182881b07ee2d744abc17d233d21b6353886d105a35da436d07110d923561e580110046431c85b88cb8c8a05a2409c18b10263af443a8e5f1065204e0c585530a9a180c89c882f102623342d3882f091244e46b4481383a217cc40984890b4e363a409c38310260bc472e46e58cca49420c5c82b02fa232c277818b102220bc2928b8d227222e41fb8b470dc9234e8638791216d232e0c588110b4e2e3445c418b91961a9c41588d309de0f2c423817d1e8e1f5c7268f870316457446248d38b4e260c45c48cb905e23242f986630d1a1f942a9854d0c06043c2928011003e211c0cd88cb117a039421d80c30a462c543cd48cb879600441e7801f08d2119c2f580e291830e6488248ab92ae34f2436d2571195214e33185f30d2520be429886d115620bc4c988c1131a13bc91e8ed490db27f443688d311aa19c44cc4a45832a3a7478949fd905e13bc4c988c110a60e144c6901e91a720bc4fe86ef11a621b43b4898d10a5234e4178a3f115627f437d87cd0796368c31890b711a527f674189fd10da28fc76588aa947f19ac4cc49fd9bea20bc4c988c102f20e247dd885293f3056475148d391a63d04429499983463f924c9c993133219ac1e580110aae008c2a286ad0d0205a486386489333264c335882f1332234c4fc86311fca214c0d18edf10d927e64c986ad1d7526661e589958c8a42da4c9c993217623524c9c82f09de22ac1c68853131a407c0e9886c931f092490b498d879605440ac90c711a525760ca8f8d1f75249e8d081ac924b0a345b94921848a2f3235fc1db0b161afa48fcfcb041123d65bc821d18e1237e2f98e508e9b0e343a68eca824b04940e8840b824a102c47a48878b4e3cb2205c1d307f2257446f840b110e3b543ac879d123e260c7698992923f3b543ac8ebf0f3a1d5c37e817d1e82368c7c5903d0c6205448b38ab8910f263c48f8aa909e205f4443491f9f0e3afc75a440b92ba3d8c490895d03a60fe44cb8925123e0d5c4c6816d0815247e4cb84e70cd63aec31886430caa247c3ec8533133124961fc84d7156226641c3839b16a5248646f895d02fa248475d86311e462abc03c8ab8924305f446f81d307f213c4443c8871d69247e0d18fe5073e2ac4350837b1ba62a3246fc95d03a60fe446f891f124e24944908aad1d59) (ReplayFast.packedGroup 6 0x340a68e3098e3006c00680e2988f160c7e94b5b8082080a493c15709de249a5a0c2dd0246045c5e04b3f8daa416c8074b29867641b2326c5790b6917f62fe864d1f4d19b633686250d492c9e0d18376964b21b43f34b23803641ca58fc66b23c12c6e820809c962f19ac7b44b0d862a18ba2b3ccf7044632321b9c37f06e6159c1d4470382b2372476b450b81861c0c3c1850b202121b675f886d02a22ab2555c4d71fb51f4e85b87d322cd2a7e6e59056933315a401a83d4912715fc14d8b7305361bac6fd8243086922062b2822716f51ebe13e8b208a7f14fc84b471d84421c723d6c0a3043209f41b6471d80521c723d2c579048616d23cfc3a71ec229da3b5c647097919be336866f1d1640923a7c09d12922eaa39acd5f110234b2396c1e303ca0b4a38cc0091cd914d629a8b808e1f05740ab89ba8dab002c72746b78de22ab235ac1d312e91a4e17a8d028b8b056c50e45bf8aee15d4753458d801a026229ac5351991161e1ab8c488a630d5c29845678e9e1d5229ac22718e114c61858d1e88eb05b47dc4311a1660e9a130c67d0691084e2f38124835709840d58b2d024a099c109853516a219f48ee834684c711445a142618426098a12fc0572289084e23a8213062206ac59685150a26127c26a84d7099a159c12f82750b0e37ec58e8b490afe14c45a182070b3e002c02084fb161e486415f841306ea2a7c254826084bf159c10981ab165a1c3c14a825e8acf159c12fc47504bd161e1438b4a8acf11d418881ab165a135426b85310b3e08bc59e447588ea14d6188850f969618245a6447596a206ac59687a9089214c42ca8c4704260c4424f867d16562c3c58e8b4d169e047401491b100aa1c7c39187650d96383c287421383562cb410a8213043a11d429a8295094114d629a821288eb084c10b831108ea084c0ed831101762c7459e8b4b169a0cbc19d85bf0b16161c59d8b4f1686188c2b384a9078e1e7c3b587a489434184587421384262caa23acb290c122c9a1b2c1e5094612841b2421388ea084c2ca8b21044a2d22109c475042a084c02f8b2104462c3a23ac21508ea4224587858d03562cb423a8531163a00c405d8b4b169e2cf419782c10b0e2cec58c8b4303be04fc0508053078e12a435787630f49163619d8b3c8b0f144424f846b1f2914c60f284a3094217342bf855c88eb165423a8229169111d6587853f042a06ac59681e509421294020805f212a081a1b2c5cd1e290c460d58b2d05920c421b1c21f20a50c461b283110a620d8c59082750bde0c8c10b81ef0e261c6438a8e070dae1b5439a8b190142044c02b905d1c3e033c70980f301ea16346d4843b090a2aac23a436383560d8c596453183562cb41b1836506222cf42988535842e2c82298c323093e2c8458c80570226028414181ef0e1e1c4c38c818d0dae1b541fc80f31cc6387a1b2c1ab165a0b1c1b2450f80fe34f45a14365967a0cbc0d58b2d05860d9224bc21f22e2414a1b2cb3b16820d2c595436385862caa131c2831641097e5a58613169106ae0d5825f167a0cbc590425f8356098c0f38513167a0ccc12f8c810d09097e19982790066028c19184a3094a097c8c881f70ade2d6a188c03300622c6a0d5c1ab1675097e3898727248e097a131cb1d035609e4051832300622cec59e832f06662d345908b4f20f615bc71c4261866e2d3a0d5cb1d0a6200cc13c80a303ba0c8c09f81ab20f61cac397871703de07dc10a8225042e14d435c80511656424c5a441ab8a62098c35a8b4d06c20d941af81ab04c22cfc1678b1684c300cc09f81e904ba0b7405d8b2b05422d041d98310835706ac10b8b2a835700cc1b1836504f2028c1918497209207c438987190e2a2c3439386d50e6a098470f8e130b8a06ac901850e8a6309e405185310d261ad42e1907b0e561cbc59e86d504f2028c0ee849f067608bc58e8b4f006204fc2c38b431f2a112406781211689161e31183c70ada1ae43d685870f5d1ad6131836116820b345a6453b8a760982349c53104c60d8459182cd16522c7c3068609164a32cc59345319642098c1b0836506be2cf458e8b41027e0ecc595803104f2028c12e82dd0a6217bc83d872b0d6a46c45878041048a363c16a45319682078412e82dd0176128c2508b4d0622080415285c7190215745a48587043e14c434d8b508a63028c1d182cf03722c640898df686232d345a08279014607741fc8b510d360e8c16781b91632044c02b83a901e61d5436d8e830d661a4c449426384f2028c1318b21167a0cec58e86b7169d098e13c80a3064600cc131813f1639098e298831104c51ade4cc86b70e5a097a2dbc4050b6d36663b18727210d364602082450129363e09791189b1b091c90a4d3d880a1baa0b7c041093e129419c816e9a4f010c8e04cd1880a027262cc32b18b1333e15d81cc996708ec7254c818b1e3202657c35f13312ad62098ab49903128c25085731f8d31be029811700fd319e288849f1f3a0fb2631c03d09421294053919a986b127c252816a979b127c25291a29793133428e4b8d81422d9e02b847316bb41bc39186dd01e92d4e6838bdb0502334a5a3c95116012c562ba864886db170c1b6473f8b86028c1b6d0830e7e09821b5c36d06d52af60a3816a87af104c1eb4ab98ce2475255ac02f241907ce01d81f2955b)) (q (ReplayFast.packedGroup 6 0xdfc8db8372962f3abc3474b0b86f63e6a579c04f08612bbe23f80f08817043c09282e5081528ee8c685f314752b9e07890228f1f14943c74ab781f6408c87081ff1fe52a7e0618a9e93fb0e1c8cc89fd07552a7e54f81ac8f4712443d14aab8b32375a541c19b1e8240444e44a7f821e05647c38e9b138d29de1bf8ac88dc3056437942eb85d6397220fc49109ca01ec2d583d30f461b8420f4a6585ea448252cc1f904ce48c251dc7550eae3a0c37e8f050d19102e1c3840b07562c2c4fec7550a1a3b124e6c387139745447c348d1870e23424e3c9c7081526c6249848d138a27d44e5499783460e6c6df498d83c60784129497f8a4e3cbc0bf8dec92633194634860f188923460ac84e9247d230e254845a911f199482786830d0217848a3893090cb10e423447e38afa10c23e3c5211dae39bc25647618fc6178c54646a185463e74152468f8c0203c4745463b8dfa2632310cab7075117d61ce86a71b72451c75d45a3833627f2281cf1f03590c3e18785031cc625fc7b689cd070e3af44d881d112020e9c4cb86370eae3adc37e850d09fa463a281c30f0b46140c0d1866b03a224041cd83a708160bc48c680c10eae1d64398879d1b4618c42fa450386be05f4731850315060e1c27c8ffb0e760bc417382ed14b21f9c3bf83a7024a28ec348868f03f220c47f9860f0c1213f42848f29119d140e353839d1b7217bc300898314fe140c53b45a3861e168c7b68b2515e613e417888d08b4705f473185a314c917d66db85db06ee097414543e5a32a4632187c18d13760c3c573866b0bea0e9c7b08edb15f22a6c31d88cf07ca2c1c3508a6f0ec22c0c8b985a11e8e1f543e08621176d1d86291843b0be62edc3a4c86521d6453a31dc18d13760c3c57385f5074e3d8457c81d7176606344dd830f15ce17d41d38f6115f2260c3538b0703ae13d476d8a9b118a230c24685f30e92068c480839b07f218ec17485a1111d1d260c6816d06ae2b442e28c4a8c7719ac1ba8377062609bc712809101162c5a2fac5f50c762c1c58d86a194623f7c3ce8ebf0be645a47a3849d1606455c57c463b8d4e260c57c867f0b4e123c6c945f5919e169458d8b071fbe17bc2f991e51605169635385f4861f063418789ba87cb13d40c68449118a230c35381d70cca3a4c1d0900b09be136c35085b11556071486d843701220f94219430f82fa31741d38f6115f2260c3538b0715de1d347658f5d1d021f9c2d28ebf0e9212741a68351061e18ec3b087c698bb2c6c87d8f91160e1c2c353879d130645a457c4bb7920204925d9c9f516052c960be85a389de0dfc76a91410eaa1d643a2879d1d7e0d441a68e750caa3d1c24e8055061e168c2d2863b1b5a1f1a58dc1d114dd223e77d8f468beb223c3bb45038a4a169c2448ed307ee1f344ab87870a050f768eb83fb07ba17d2575c1b903ad2b7e8978e169547110c2ec474fa08e0a8a0c6c1d5031a1ab44c186ad07263c743a744c78876131a545cebf1e21269628b851906e9252628b86809183066c8c9488f89a214b20c6c18d136207541d386ad13063d84575486d8c1634123cfc2e91a1a0ef469f46c38766357a0c6c18d074a223c0ea81d3074e0ba436186ad13060e2c3cf8d428d871b0c68683b71abd1b0e1dd8a8a831b21b40e986ab130623040c685b903aa0ecc58d894917662edc1c586c2918321b43558275118121b64d28adf139a13bc436818d154639d43eb8e4d03aa3c441d3486d83a62a0c1c58f9110da1c2a56fc9a503aa074c5928adf031a0f041d98983163625242dc8bb717660e3c3614b259f6e25fa56fcfb718ba0e3459249a582da26948318adf145e34b46244adf8ea21d344b549a595be2694765838d0fd6399484f8d8e9a87074c4bf48c1874a23044474b0b81820b948cc4b098a2e11a257fc2c902792bbe1c6837f160d2ac60cd918e95170f0c67f41a781ae11040d380f723e529ee06b8f24944f137479349c7818206b24a7c6711561233e4678a7b144e2bfc4a781d5074d253e4e3894f1ec22c224a7c8cf14f6289c7f08afe919f233c468c1d1074d233e4678b0b138e074c4fd8afe919f271c46781d3123629ec4a78aee919f199435388d1119e2bfc5138a7b15622bbc0be8ed506fe3ee43ac83a71d7e0bc45458b0909ea0e84749900b1a86344426d835b0d0609341258fd69563068c1cf8ab1155636e26d2c15702fa0dfc6d28fe920793ee651381d114f5289e7318a269f5b35cc64b828917ed3ea643a836a90a70e3c4294e1583ca079c70a4f9d808e4852387c1e703c20c922e2c70f0b8a258a7c6cbc718aa0a046204f8b893e40a48e24ead9d5a3252312c6250c9d3d3e26784d10b3d3cc633583789e2b052c0c24eff8cce0c82709cd0d1c2633b275cc595234d3ab667182771a053a76676914d1a1911f61e683cf08fa03c2747c247214939b66788be7050e34e2728c31520c538461898e109c9f0f4c6c14e39815609ca718cc8919b209dc67842658b860992711c19502f2495479f4d0b803a429a675cd0b17fa09e46754e1384f22ffa5a9cb531c26388c13c8bf89c47339c709c28704f62f5a700c01b001a03aa0dbc49f0a3905760ae8eff1b9606da6e4c48f07a6115a6d0ce072105363e0e98a589a7b2df44694d1f96fa347a696c15d02ae273268fd0451d4d32ce0a681a89903) (ReplayFast.packedGroup 6 0x185c30687df12a916b61858157082e23541d289510d4e0d5c62645338616055c27786f306e70b9c5db430b83a2105c278853306163b1420c8e9a861714cc0e8841709e20e94353835706e6106418588e286e70e941ab89ad06170dcc18581512426348a299c1d1082e13c428183510a66148c4808125246e0b9c4fe45338b7623a21a8c951083223ba0d8c53303621b041a8892d1d7a241c52743518d8206c4299841709e224b4344890714a63d847698a550b5a24243ec879d091e1d7c3c4918d14ae049408082671da61f343a283a506ae05f466d8c23070e0d446a9858b1bed24b636081b10a6613c47a288eb9b52296a360c1b10a661b0447586891d7a2b047b081d1125123ae0e88417036213c41d28b0d0e321a9c33f835717de35442d38ad5018624b238ccadb083224ca360c1d10d8224b41788901138d1b062d38e2b0eb246345db45038d4e253a0d8c533082e13c40ab8719036239e475e850314be39ec53085a7230a3b4c2478e2b12161b0437f878905fa01bc0d68a63017638fa281c53303623fec1be8e790e32055c20b84f111d629cc291850291d706c42998157074a169c71587590dfe1f9c1d78f050d1a183c1ab8d34836313c47a287190a66055c20b89510a460ea437f832d1d9a06c40ca8a66875313bc75f8e2b1e26169c53c432d882e2544291815709e21d648c683a9065a049238cc1d10a66105c475907d0e3123ae299841709e20e9435386650cfe253c6f789c106ae1f4c318921113c624dc691471989e2254429184191296169c71587590dfe46347668125120224f2299c71911d613144bc8ed30a661f62475c719082e2a9446a84f111d61a9c332867f1bde1f4c31889bf138225e48ba89aa93831a9c1d285a715b126fe3538ab891d7201c38cc1d10e31222e3c587de8e3313c47a284170e32239c762890110d340ec3ead1ef02491c662789185083226fa2ddc9010815105e46a84f1093e105c4c18ef9205e38841ed8f510daa1c648e4863d0cfa119c8148025087e050c562441789e223ac7a289c111aa3b5420b8a530faa21a475e8907149e16ec431866b1c5603f43c48a5690d3296c80a8e5f1c562b243ac918d1b491f5648489071265105e76a88eb11aa055c7808ef71cf23af420b886914be19ac41880fd024a28ec53a441782ae13bc2d38ed31c561f543eb87590dfe1f9c6f08e4d231a0ebc0d68f05207a049405d868d099217ac307888b082d3bde2788f011daa13bc4758f451e2229e40bc8e5f1dee2bb41738da49e2313c47a285a71c561d648c683a9024a20c48674f01874a23ac0eb4ed591d6270476a4ed9898a269a76ac4f11e8a24bc76a89c5098a25e276aced5098a3af476989750fb220c43af8d429dab13c47a2898120761d648c0918d136636964188124925f236c26288ee91d707444e083a5125e1a9c33f835711d624b42d38d5091d70e9449783570d4e27040e888eb11aa055c626cc4d2392312a497c9c103a223ac24f8da5125a24cc2d38ebd1c5624a43c481a30cd63b8c4974da5938207444758da520fa252a6d2c9c103a223ac2d38e2b0eb2463409289011b4923ae1d288e70b4e23ac47786a70cfe2b661ab8d5091d73b4c3e6879d1d061e2486288eb144e238a4e0c8d509e2127c1d2810f1382260c77c902f1c420f6c0eb8f510daa472431e867d08ce40a421f8181158b15741fe90010859294e529890715b12b065608ebd15b129de4d58ebd1389270608783a503ae3d8c35389c11db23b542f58ac51eaa02ec53b8ebd20fa3d845604a779df61d6437f83a9035a055c53b4efb89e248ca562c9c10d4e3b6477d8ebd20fa25c45624efb8d4e270476c8efb1b5a2b2277dc9c10d4e3b641d283571e013b6676c87550eb23a0c3ce8ed313563b2c4e249c1893e068c3358ee31382240476ac10f024a0b944e349c18d4e2702762c8ef1d7a238a74dc9511d7a26b26f1c3a91bc6368a6d2ce9b1d7a23bc6d289329d3724f4471907d12512c36278902901ca1b548ad499988fa40ca1ebc56307ad2206016888088a311444cc46738ce62c3274cc29b247112b629084ac955300bc5544a1d831a2872523c98d148d1cee0be873a9d2746bc7b4479989de1e626fbc0a51bed3a2e17891b282b7056c7954e7b94be16b45194e6f9b3a462a4e3c3af0eae1d6437e879d138e443c6d14da989e248cc3858da888170e1c8dc840a9cc32b1c1338313156e0b5a483c4ef032a44a41c48631120e3a624f1d1d31b45201e73189808fe3201c6d687f0898b0e2473d83a91cc205443ac84c522ce1e744f14e5d86660dc26d6c4f11b5939068c091750eae18c437e91bd22cd36b66d68ed49b7f13c420c49c185e20ebc3ac903b138225c44e24dada4661d626c7c4891ad1350e8c681249a5b19146e64d0d874219ba634c66b093e19148d68739216d2c2e0c08b0a98cb0be422e826722be3fcc19a8f31027a022470b432d86fa0cb23aec75d13052ed65da8ba08ebb40bc8e58f508a1736c44294419818612442918ed90eae1d7437e850b083206b2281c32d024a0324281918c865b2b1c6e08309206e064c1964c5d82a246d207ec49f087a3b8c07e81a514f6390470b4c4b8742434a337c66f201531166d391ac976743043478fa6964b12447c44a27887a0e6c0858a2708fd2c6e3a888e29617068c1cd8b0a86e7))) (q (q (ReplayFast.packedGroup 6 0xc3c12e8ebd0b7625d212ec25d024a0dcc14581b1061e139c003817b0a0646343aa87591d061e7432c85a10b5216ec4bc896f09ea024c73b897d070e218212ec00702f606c4187828b062620c41b988b109ce140c12e84f5130616ec335881d070e33cc4b7809314b21b9406d8ef50cfa215c1bd84db0ce50dee2f18da71f9e48621b9c86906e606c418784e7000e05ec76987cd0f9e1f5c741877d1ba239344fc866b12f6123c1e988cd10dd0dce418828a8627001c0d8830f02f6140c2dd89728517001c0bd925a84bb16ec4bc417b875e07440bd837303620c3c3448ebd14ee3b141788971135e14344fa89ac82f70dcc51f81a312020e6c335812508160ddc137866b06ea0c4c18a837704ba0b9c1bd81b1061e139c524918d0c621d5c3ac87310f3a19642d48db70bb630ec14592370182239c0bd88dc8817140c20588e0865b122419644198f3a1e221b9c1d106e60ebe0d888d1061d0dce34483731d8a0ebc205432d8b4e0cb21d7c37303620c3c27382f10b4e124c87683af135a107c3498984875f17ac63a882505e2379c3ad837d135e042c7aa80e103050dce0d8830f09ce169c1c383731bcd001e1d7819b000e06c4187841912a61ec220cc0070d4e260c33f84191bbe35da1d7c419000e06c41878503024e207c4ba8973103a17d2003c41903620c3c4c0800724ae299a003c1b1061e001c2808a791f0e05f436287c71de21f641e88a3d075e3d1a280cf210c6205642d3886b1c5625443ac8b1f1a8510660e88007800e3db492d412792a63c82003c53303620c3c003893d24ae23ba003c1b1061e14cc093812505ca001c0d8830f0a42030417285a2800f22bc00389b2824f06c41878533024e0bc420c8a4d130110660d8830f083243f4541441983620c3c52681b1061e139c4d88d0305ea3cec4c5412783620c3c273849913660bc47908631083213d42d28951018612447c3817d0dde1bd436287c70e061b8c3ec83d10a02049c32c879900de16848e845a58bd6478428b846707a205f43e34419883226ca299c5a50c760494173863b0a6618d428181250c3e19ac51f81a307360dec1ba8377062a0c4c138826f0d6e139c37088ee8d6f049427380c114fe1adc0748fb112a11ade7878f3b0b4e262c0bd89c48c3f24cc172861e8c7714cc290866b12022604488815905e2221431889cb02fa47841be89511b82064c38146359302244443880068c3f269c44f80071265115e25484568a1b030c1c3852109ce37946f383ad0eaa1d5c74186fd0efa39fc348850d0a1218144618ee48b773af42738387139a3e1c39d86c50fce1f64348860d0cb116b617c8e60880f13d421643af8b42101a0bdc4f502ef3f3c7e88e24800f056429084e71de60ebc0bb817b0eae1d6444286fd1ba23afc7158635035a12b40c38413000d14ce0d8830e8a0706c4264d01d061d13161ab913c882f0e244308f830fd6132473281bc875313c41e58c751d4e0d4633e852c865b17cc30f87bb0f0e3a0c7b841b189e206c48da815106a20cb427784f9070e48cc75187e70d8a1a443ec860d1e8d0cb61a884ef036246d40a889d1075225442918e9f06a20cb426281b113a213bc8da815114ce0e1480f43a9836213144e8832d06a246d40a886451c420ea43ac918d024a17ac20b8eb51222397c49e44c583a206c469684c512a2148c196835109de13c43228ea707a246d40a885031d3e24f2281c0c309223dd435b44c5836234b43228e2103a20cb41a88dad127a10667b08aec865b06c48da81670c8a36dc2788ea70832131419690c30d4e0d44277816502a223546d492331d4621cc3ac86c5231a408c3ec812518ca39d47a382f9053e438409a8a3d0b42446a262c3a5065a075a20cc32d0362430c3538351236a05443228e21163e0ea43ea441781be477a1a8c1b1236a0d440a889c286a30d444e8880686a306c469691b502a20cb44d9835112a2148c31d8ea086a306c469686451c4207444e2918511dd0cb60d8830b89e2191475391b502ce127c0d1866b1b6e0c2c7028fbd132e12e2185c1a318d106c60d8830b065a0d4420b8419120e13c41c392330fce21843488a570bde04046de441986a206c419689830d4e0c2c4754417874a0cb40eb435183620c2c196897313061a9c76c432d8616105c27881d1065a0d4420c87191d7a27ec4944419882e0c2c196835103a213c41d286a706ae106426280c317de438c8c544c59b5a24a220ccdad15850d461a883e59202049417384f886a3140c0e884f10e310cb6185841703a223846df89a0861706c420b830b13061a9c1a883e5065a10648678ffa8833055c27789510a4629142918f0d02ae13bc2788a67147a3a8437c80930df61bfc37e84c90f0e38ac3ab85a1075e39dc30b860d0fbe2a02196c35120fa06c41a889830d4e13c4919832c87cb0e9418581d686a306c418589830d4e105c1a88e9b0a460f942628ebd12e90f964c08e4113650d460d884170616260c3538351083213144bd852309e23adc77e89c30a1a1d5c0a883e50dfa12f409281b30cfa20b220cc1b10616260c353880686a313c44978351083213144bd430b8616055c4e18533061606c40e888d509e216b420c85bb0d4e1fc462545bb89e21064291815709de24f40cd8ea10df21bdc37d86ff0dfa132403787871c561d5c2d083af21ee) (ReplayFast.packedGroup 6 0x1e5608687951c151ec60d58b108f573d8c7ca47a796c604845d0479580c604323c3cb4f168612a458e475d8e4e1e9a3adc75b16f208a464b475b844a088c5d1421791ea088c10b8b808ea310141f74743880a10447bf8d648e77048c08b8c288e33079433a85d48dff00f409b9244807715c401d821900aa104490590548df3014c08c80f48dc300a4050920f22a6033236ac02d0196220233fc57f05362dca310c0a1022a103c22785631d85187e479895b00f227aa2f6c03d2231168e8e68a1e8a07140c1bf838714290c1e13a83068a07282c1c68a1e883323944da807b130d0c4e1c283128817240c0628a28875f0e0c48543a987522c041c08af087530e241c78ae2836b10ec2f985270f3605763f2868c81fb0bfc74e40c781fa031c0ae85a318b6056430f80070e7506b609c8e9c81fb031c2f6815c818f05741d780c7035a001c3568ad301fa05440e886e114a103f600386ad04ea03f433c867d22ce2b442908159163a0ea41f98c4f036a2b348e286f9007a458c6288485159d06d605d8b1d1c5e31440c981b50dfe1e7409c8c430c2e3d1a1d4c159178e31441d48c430c2e0a0c13c860f18a630e46208c57131e2bfa1d4c00703a20bf45288a8f02f23bc207ec0070d5a226c44e80fd15a214840ac8b1d18aa17745668c510c22181c6978c5318ae18c42c78f330d0a3cd46eb8577157503f600386ad15a613bc44d889d04ea13c48b386310cee0ea47c581d1205e294456581792296169c07e865108322b3a1d4c2751a7a1ab4003885d05ba0ea456680c90bba2fe21d4c6ad1eaa3d44567832d159506b6063815d075e09d400386ad15a606b40b68621075106b600386ad1256030413a81ad0cf219f48b38ad102b22c745e383f31b3a31440718493091a00f45659163159d06b600386ad125603041d48ad102b206b462a86fb0dfe3a0c3ca8c51095e181c31891090d190ea600386ad1256030413a867f17f21c642ee8acc818f0ebc0ae83a904ea1ab4063816d0daa1884281875d01763ac40e88157035a1bfc3ce8007124e38ac6d185a70c62102a281c1390e86140c5f3474382da09d469e87430512140c64447438a0634e2063c157018e310c3a1830f0eb609d462a8285050e09ec61c92051882011c62380ab1b6e439a3a1c2751a7a459c61c867d050a3152063c10f02ae1d4418781390eb6031a281c2fd06b9031e13a92050a063e3406380c916fa24ec3a182ab189e314c5b78c3d0826401c02a822119711d4613a8d3d02721d421d4c15d07520eba3aec27516a621748fc866b0ba91d5e5f38c8904fa33621d4c75707511d6e33e8ad68eaf055c13a8d3d0cfe1d443ab862189e2127c33c867d234a42dc81c81450e7218823abc6ad04ea34f433f835717ce32241448d388ea3459c33e85028c3f3d8c30f474d807a2a9c071473b9ec62b422f6c15718b6168e7b1816c8a0730e462a8289178d102e7108a688753406c18741b3887a46ac771415d82ba102c35681d5130623844cf84931ae105762d183af0a0606541d481b3061e001c4ce815d136d06ce13a84f1093e065400389b70bba148c06481b30df6441c4d4866b1f162ffc5fc867d234a17b470281a520711cc62e58fa287530ea41878195000e27cc4ce43a9800e2bac39889a90cd60ea2398c007220e1f3437d8ed30eba26d21d4c00710520ea407e818b13711c665ff8f5117ea124c56545038a060eba37ccacd07a62b2a37bc007018203244a046b799362fec13e8ce88a07001c4bb899d0a0640744dd45038a063d8a310ce050bd9140e00381d111ca030413a867f17ea1884281467f89e231c44488677207118865fa8f51092626d22d1c9a70816168a1fcc1d313010ebe092858707f21adc1d783571ece3f7c3e6867f1a690ebe35b83f9000e2b4c2a98ae902ae13bc1d78ee1203e13c4318837d206e2b1a1ddc3bb076618821ddcd3f077634c2370c1950de63d9c37d8f048d6f0fe409286b70dc21bdc4d38fb713351bde35681d51b3e2c6c6cf81950dee494c40546f7832a02fc32e86f3872236ca370c6ad032a32d420589a71342494c82c440b8d5a3d8c20546b78d6e0492360c49f1cdd1ade2d183570372075c7ef8d3505f2183c678463b81760f443d545a3800e26f21fcc3f90b0f1ab423acf6f1a7d0fe623a800707f218ec528800715a6168c568816d02b2161a2d1c4f1000e24042d1463b88ea001c31d83f88d271a4c48a807d127d1a4e03c80771529131e24284c68c77055c003863b14e20d5c624816d09e234d455692330d8a1bfc3f387d91e0a1a3433fc60b1e8d18ee1ab81d10cfe240431d467f82ae001c624816d0cfe07444a3467f800e3d8469a8afb09223964580463b8e9a055c0038935155a001c37786f11d061bf478281ad0d1a02ec0618ae30bd63d5431ad0f915c918861e08d5e8c3f06340b6815918b516ee0ac8a9e8b4b050c81a45a3957e14ce7658501a4661f9a23ac12508ea074c28086ad05ee099c33583931d760dc47fb83c50a1b069471b4475800e25dc48084748a0712444db4501930225cc3a8897488eb001c4d4899d0ea226f220fc3b5077233c2205c47503190ebe0038ad3203a2c1a1bdc0c3152d0dce5f38cf105063222189c17d0c410a2e33e908d22ed09767de82a8836316fc2da417b8a42148c46740079cc6140c003817b0362)) (q (ReplayFast.packedGroup 6 0x20f243ec9eb13da0cb44f8483990fa001c41c49099e72278a47cc8f11a2634643038d1a91e323c4308860b1a3923c64fe8d1491bb2e0c30786151b2d1e8e30686171b291c2e385811302362fa2385cc2302422eea381c12f1252403237ac33714911b8e2bc8df28897374437e8f3f089612b2361c48511be17cc3dd86188d6b0404573438b8716404a32bc51320023cd21ddc01d001e039422e431d9d9e3a1217bc2f7063a1ab41e2837d0775055e0ab84ef11b914f60be8e7088af184468243f98116444a1c9c349028e0d0a1c5c1790e163afc0c4431d83aa0c721acc909123d0c7682083f907160e4c1ac924f063a13c48da81d302a2115c299853d1479115e4c58fb712dd0c7692783f90726066c356838b031a115c0be8657071a074c810817d063a3c843818631138628e232bc91d1e461c0c31889c31541115e0e9898b0cc61bcc4b7439387f20e2c1c9898521762a4c1ac84ef08ae06348da81d302a2195a22bc39321762a4c4c2817d1dae1bbc6fa8f2f08ad195e5198391203d115e0e98a3287f341041c5839313ce1ab485d89f1071a1b0a1c5c38b07f23b6c22b838d0d5a0bbc1de8a5688af1ab41c982ef0d6a0e4417b8a5687f30e4c478838b07f2115c87d81d314c5115e1c98a5311e20e2c1fc84ef217623e40e9890a87f3238c76587eb1cca074c7978a6287170e4c52986ad11e242ec488838b07f2074c03b849d0dde37d436287d90dea1b8c17785a9219618c434385eb0f4627621fcc07705de16a424e86f50d8a1b8c3ec90cb0c621a1c2f587a315e10e2e1c98a5311e2244485d83f9072626cc2d486ad02fe0e2c52f8fbb0e161e74384877d09ce195c31886870bb617ac4e484910186115c4ae4911a17623bc27788f903a6244247cd0ab203e40840a891b5031923c61c990bb13c223e44788a4f03a62952478c96103a623c247cc8f9130223624f0d0bb0726285452d81d313c1298e4c088da94c3260c2dc4a5fa07e0632478ca5f13c223c4527895894bf3edc52dc90312da05fc5434a578766344252ac96111f2449c4ea4a53842a0d62527cecb09de2a2c3f34a4d8f722c52482c10101e22ada286c33923850e4e33583931b8214341e08ec091bb3c4c6da8e5a863b2374810890484db150c18e401b803e004c005801b04d914361338ff70a1a0dc2136d1af04d9292619a84bc948b0a1c681458d802a16320a0c155028128ee020803f0691107e20f8d3e9453079c78c474f8e9e0aa24fec6051a2d270e2f586868a730d1c8b0834484bb380c12e43af8a3614e21c7c3af071d1b8608886e089cb139478b41839252060a132c11904c9018610c80608bdb06344e140d184620342094c1290bd91bfe12586fe81070f24041417182e22cfa4fcc01b190127de08580f11f3127ce17e902693c727840038a7093bf001c50a49d99f2229f23bac1e51fda10da392c7250fb1063e24980790f3a1dd475f818f1f6518e631c89f693a31d2c4eb49cd939a187c03d8964939b01dc30f489d894e001c0ac889c939714a40bf8ded1f21271e73c8a2e938b433c84048bb89fa1bca274c8bb12c5062627481590311186e2d4861a91773d8450b484d9176001c42649c394de001c4ef49c1800e27524dfc935000e23e24d8c90d000e23c24d7ca69000e27624d6c93f000e23f24d5c37d1f25269e76589a88f5b2e546a78beb19ba32343d68cbe93431504815499f871a26a24cdc947071f0e3c486488789d6221a4c0c5a91d0125f662e830e8a17142c7c0497b8be625a21d7c389075d11e62468478874b0e9427c8b468627397c189438f871e24d24bcc11b02422d7a4bac11f177125ce1878a1c84cb014c132494f929e2f0c08f8c32910300b41138415213222024a7c1190222300a437c86f129d03a66d380e892e3059470648c9919204f249ecc1104fa30221ebc93d16c500be01783d692ab001c48a49518b3210d24a7cd691742104c6b0494b9e6a18bc6d3493d970a09f45bc493797a62fdc5b18ab517e524ce672827d192d24be0208208925b09e45fa4929879a0f3c577492780263092484c00d0631241e1b582d892032c845988283162123d63d88b3090172f1c5f984a917f91cee39d8b8917b6047c68147af965a1ebc58840e996fe36ac07447f1992e2fdc13e8ce48ec3324466f827d17e1085e40582171961179e2f387608eb71d6c63e8b89044e3412069c0d30fe22e22475c0090026038a030c27f00c123a626f91da91c302ac383c1350e0d23461ed8df08fe31fc4681464b99c6192c5fa47ff8cca02fa030c5370e261ffa02ec05d00c1233649092452001230e13a80e29017085c4058c7c915f0ae4617489f8f6619147ca489d8b8a2672140cb85174a0a045b1488599b234e413f8c8890e73a1418d487199762e4c10c8c88904b209469b486f90de358c20a8b9e90df103c2088ba2906320c46b9486b826e0272434cb79174a09fc5c24825904a32ea40ec81d1ad5215e66f8c9104fe3562412c21b191114d641285349063325c13f8ce4904b209410d822116f120b6604827f1821209664b8ba30432332240fcd6b192a0a245fa481d99c609fc64a480b84322e22403c13f0d651fc608c8c148f4f004c005809a8e771cec3d347d58af21c820e6c18103991cee091811d17e9034e39d8ba102362daa068c0412151000e068800301a5) (ReplayFast.packedGroup 6 0x38a447c275111d0cfe13a833e94cb09d45944a6384ea38e252fc27520c904968a18124911b223409243bb877604923a7c74f0249006e00d812485ef0bdc09245398a72049212ec25d0249039e13a80e68e9b09d43a6419184ea064243bc8770249296e13a8b7e91d709d44754a5984ea422a3ffc7ff0249295e13a8ea48e3309d438c4a5584ea3e2a448c27511210a2e145812494a72964092485b90b604922d6c5ad0249293e5328124932f265c0924905920a04922f3c5e702491a863508124861b0c3409240bf817e0492524c2752389291e13a8b5a947f09d47004a3d84ea342a51cc2751d1d14fe13a853e946709d455948d384ea234a4fec2751fdd27e613a8c7093db09d44fc40ed84ea03b2250c275094127ae13a8fc289f709d427d483384ea20ca4f0c2751d91276e13a8e4893b309d472349c984ea3e3a4e1c27516e526ce13a8b7c932345bc092493b84ea24ea2eac2750ba9262e8858124881b09d42064985a3ee04924c0c275220125be7f9812492972b1c09246e58dca0492494c2752221247613a9124922309d4719454784ea151a39ac7350249235613a90dc918b42b409248bd84ea427245cc275214922c613a8faa914309d4828479184ea1e4225cc2750971226e13a8dfa912f09d46fc43cf879e04922f1c5e302490a7e14f812485370a6c09241ff83fe0492105c27504150a4e149812485330a64092429d853a049214bc297024903860708124852b0a54092428d851a0492148c29102490a3e147812484d709ac092426984d2049206cc0d9024907e60fc8124840b09d4102420784ea081a101c275040503ae13a80ea84e709d413942a9855204922f4c5e9024907ee0fd81248403080409242a185420492181c3030249035606a812481b7036c09245eba3c204921e2c5eb0249037e06f812486673aec19983c481c723ac071855701560dda44acb2d166209dc590488f826e064219fc33f1a3d202e67889111a711d7667590d9101609e462084a919c11986703875c8cbf4364405828718aa35942548d7a8cab35ac64a82851a05158684c81f482a7174c1e64083a1f606540bc84ef0a4e0e443798f6714623f5480f85050cc2197c3e681530ede195432c856101050046008891c8caf004432b488d802244fa082c0110209222600891ba8eeb00443ba48778022252a074c01101d11c660088718836700440d94863802247f20e6c01103990a2e008828a90bf0044686485b802231122d6c0110b5905de008817690b3004491d484f8022223a2f3c0110bcd212e0088ade87bb00441ee45f5802217d2423c01114f5210e0088f9a8cdf0044337483d8022291a41ac01122ed060600881809057004455c482380223a4a40dc01123fd200e00891468ff7004476845f1802217c239ac01121c11c3e00890f28ceb004486945cf8022173a2aec0111321156e008885e8aaf004470b454d80223f3a2a2c0111e69138e0088ee6898b004454644c380223aca23ec0110ce910de008843688bb00446ea441f802236aa1e7c0111b4d0f36008855c804b004401243cb9aa2323c1138b9a877f15dc777426784ce04921dcc323018d05a619189451156051c0b443b5854e0ac442e43b194d6001c4ed4399802213848fe81c91b9d0e5e2688fa486c3001c42042f583ca079c17a42ff800e20d217ac1a31e610a8e17a8124803b007444d801d03c2008400781e702d213120f5c00710b103f60f281e108ba400c09240f18546138c092401d803a03c40f583b901f907ae17b812503ca07842718e9d03c2079c1da839881fb0bdc09281e503c2327c6768e9d04ee0ec420f401d81e203f40f282f7024a07840f5801d200507ae17f81e503ce0dc417b812503c2078c17d887703d6225c64842ff83ca079c1b882f7024a078466b8c8705fe07ac17d887681fb03c417b812503ca07840f380fd072e0d84643827f21d21cd41df83998cfa22aa00ec2f7001e00740ea80e286c30e5c1b08d31077e357a1cbc1e503ce33641df873485ff07840f38adc81fb079417b812503c2138c07881e70e6a19f48e4870e81e307940f180f101fa073c17f8d4d02020b4207ec2f7024a07940f080fd07720ed471840fd81e20bdc09281e503c203f2078ce15112a0e5c43180f10732228487d882281e3385444a880305ee04940f281e103ce03c21cbce15112a200c17b812503ca07840f3839701e320f45bf80f10182417c5f240f190060bdc09281e5107a2dfc0608bd6803f2c7c0924019802207947f6401191aa22c423e801912520b2415e81d70022007c17b81250d5a038c709402393120f0c271401983a60f2c0e88a3f0ff603c400c885b108e210c42583831d16206a00cc0f103a21fec0088023000e23140b58019105503c60788011079e008c2ad809793ee36ea00cc159000e004400c88b9012e01e45b743cb8a8a03c435389831b9a18c41e580110aae008c2ad83cd003e0064261884b0e8e213c3478888879742ec00380f100220f341e588bd18ea22346e185eb12de3eaa1e5c6a7000e23144c183cb0a9a15142d98d8b11710be617c812492df04ac494482b9056001c40d4811881e2ec23fdc7fb000e2042152cb53054a0492153c2a70e1a04924aec5ff1111247e87786ef0ed124761378b0a8f470b743d188dc922309ec66c490ba1da216244dc89b000e))))) (q (q (q (ReplayFast.packedGroup 6 0x42f449a853302e5187e13982f88bef19f415445d584d60a922e0c6a720ed15a684880948a1f010457944518dee114220cc9cd083205cc4d6800700fa187a082c10513310e3e1c790851335128633585d489370d6c3ab445191f6031450c444d92aa23ca1e4c10b09050ebe1ad8d3e872b07941388a8286c7131434e426398a2331c6148d6f192a31646b641d387421a8c1d7869e8357174c2e380f082e705cc0d590bb11dd06ae0d588db03a63edc47141d391b2001c47281ab14820e9c27386ad11b63aec31889831ece239c3e6865a8357236400381d311c905ce54088e482df016c012415f82be203c00387f882bf1fe40af88150a4e1fcc277817d078e126c1e486bd1ba212b452083a682bf1fcc3fc84ef03a61ff40bf85290d561fbc1e3849b07921e644e587c70dde20241d381731e260e54278880502a21dac3374073967a01cc14c804713b201cc14c823f008e081c2a08a5f065e057c5318b2d1066428c454849f01ce1bac3c38b3b163a2d2458c813f168600e44358b0e80730f1c01c802f24921d8a0afc5150a26426a039c073093e12940b791bf02bd05be251849f1ffd057e11f807302de228414d4073847e127c07386eb06460ce4197833b02de0a6c0af8b2d00e6001c5a78b430f0e2c4459d8b1d094215b40c68a9b019204fc57c807d0dd1057e2bf829b040e002c28a851309f60ab41ba40738afe081c013849f01ce1bac0ee8b430f0e2c4459d8b1d09420f1c51089ef014604fc039807d02bd05be24f80e70dd61444236826281cf039c59e816f048e226c2288b31093e039c59e816f048e013c6c6833903560fcc287858f01ce091c2c285b48357039c44d845111e905be0738b3d09aa13340b7889b048a10d20b7c0e7167a127c2268451048a1ecc0b78363166e2d540d5861516260fcc5ac4363893e039c12284510f6605bc1b185690c26185c5ab4569966a184459c4451893e3e5428884d5099a224c14c846a889b1354266843486c70fcc47a42e1a02e075a073c0e7009630d212fc2331171039e57f825f01ce19fc59840e784be039c2c182e113862cc2170c25f01ce160c2028b4316622d2c14c892516222cb422880a31b31097e57880e7066e10140f08aff05c22cb42fb8c6304be2c745a18b1916962d1401c85690b8211347e0872a84bf078463181dd053e229c45e8231163a2d0c5a48b3b16322cac01c83c7027e029412f83628bef1ec457842e195e20b742fb88f481cf0b840738b4e85c32c2c57684d5099a22a414c8433026e48d2073cb3116862c2c2028b1d0f0e235c01c876d0d9a039c0f084a509aa1334217842d117a2c52073c49f074e17dc0238aed080a2c3455b80e705c215fc4e48b1918de0b540688b0e961b2bc424f82f703f22c322fbcaed0bed2c560448734961b0bbc1788a9a9617133426a842f15e22c2c33f88f496172bb4131c49f0f0e233c5a5826316212bc626a84cd15e22bfe26684d5085d2bc64c7842c95df2cb4588827916612bb628884d5099a119c234842f085a22f414f496b831a26ec003896a95cf127c8f34adf8626267256ecce504f23412552caa50c2e2b6e3068d6c954b2b6c681492d99c624b4681414d829a05141a2497b8aae02bc2ad8aa5035125b64bd896c95b7182c6844ad99c0a1cf433c8e2e95af0da47174ad58c16185c6844ad1885e093c2164ac98c22182c6bc4ac5894a051439c41098806042423f4aad80ba0252504c5d50a39281e26c84d5094a2ab2036c4cf09a601b2416c82d185924f649e8bbc9403230c33c8d9c84db0c4c5004205831a2b42101c203040a00341364a0581560642501c313018e28024e9c2c301e1257e2e6873c8627001c1ee89d30626257a4f2c3f5090523de276850687bb001c4af801d158a074447b82f10922124c2468edb09f228145018a0713ca282427a83fb1b8a475c1ee81c909461384563c6970a592b167b78d34958715ec42f450782fe141a537c54114dd00460f2801093e7447c150419781f627ca0a0c197028128c600e8544945304ac6cd415383ca054a150d003054127b6514801c919b440c00e487783ce18a41e6483d9c2220f20bbc4f502ed217610988768edf094446646f3894a27b2283c76f0a0e1414379476f8a4e1dbc51842a990ba0aa2560d0011c592afe74189a69573119c02488c2956f2cb4598827b1695284e1878a12939b043c20c800713992ace15289fd01e12ab60368024950f0cd448e4a7b9b3a27f2386c945115605b40a390388d2711ac44b870c88331a4c20c427f965a2d2c13f8b208e171c2c5ec8c13022a33d22c6cdbd0b1a26624bcc97517422a1c4bc8b6892eb29ec4ba4aa7974a2e241428b78954b05341a24aa1878a11ba54fc55706f12a4e59b851c92f32d044bc41538b1e054a547c245148d2a3602b8b5c8137101404d4a8b89861a92543c11b022a2d8253dc11914f525d65e0812312e9032e0658b7a8acf159c543822718f52a1e1148566950713147d34a81800e236253fc00712d929f601681ee93ff27fc0038abe94f72d045e0811117bd29e62e9827294ef09cc0d181cc8bbf15a42ef4a7585fa081a539cea9114e2aea47cc1a30736268a46ec8f90f46184c46e4a6f8a9210fc2ae4a67858e07322cfc59f0799211e0f08025108e013c23440b984d202e213ac2d905b603b414840e384ea) (q (ReplayFast.packedGroup 6 0x1fd462a8161094e080c6bd84a91aca1ecc7ca832f089234a409f889b03ba033a101c33b149905860b082f90a5d058601c8d730af2085469c87f518aa07743648bf900521dcc6168053014214bc44d893b14ca3594191832f1af60f1c694813f0d5e1b9c3b1816100fa235a01cc2150ee630b429782211a72332c1558ce700720be2067c0cf0da61b3c35987270a7500e644d8a65106635946bd8c55095200e409f8d29065e080a364c1390a5f341c2978d790adf183c6b5456191720a4a297c52f199615843bb882a8ac314bc4e98cca8a5f20ac3b9852f027a0aa412487d48a5f35ac4158773185a341c0878135174a087429780df0e86158464c82930af2339c29b86c718de00ac62a87f51a71158610e8057005a01fc36386c91c0e1c543e1452f9ad6224407882c71ab204d45d28c99005a06ac683821d1056163c3b98c2d00ae043c47a807f0d8e381c82e852f0696158469488fb064615bc6bd48fb8aea21da2b7cc99005a15bc2b0832b064e31547148d2891eb10142088df11ac922464158a391a7121b62a28684905735cc68386171ad5203e6b587ad8c1e341a3b9c13302560a946b58d0705921dca111c229044635cc45c8c988f3f380c7ca83971c391e4610e8790878335f41e08d388f230b046654775873a46bc41540458f22011433e8c6a808b1e442bd80450cf61dd429f871914911dd633d867d0eea12940a28e2e8eeb389c54491a28e33128c44a81e50b9a0f32387c98305ee16e46bb879f122d1a762ba871910ee0dd231cc1790c7116665b88c5f18c22ad461f45678ace203a2acc597224505be01e80a702dd0f7609b830683e3091449740cb8066032a0b8c54b0a8615142f540b79a0621b46844097a17a075a034c1d7093e459c85b8685009a15f404b81b71c0a1ce439e83ef176e01a405b89ed079a3a140b8810b0bfe36f205bd0b722ce0134342857d07de1cf427886c106ae459c0b2835b0546293c1dd82690e1e21d2034d0b722ce0134342857d093e025c39c83ef1c0a1cf427886c103ae1564034835702ca0cc44fb835b0c5e293c26f826921b6138a034c55903ae1a1485b857d093e025c70287390e7a2edc8b3804d07de13c436081b700d21c340b889ff15be0f7408581831b7a1a7415d870a80d315642a58405009a13c424f832302ca3f244fb862b1d2a009472a80b70c06293c3dc8069155a10d43d681f10c162e646608bed129e1c7204bd0b722ce013434281d709e2127c82d81a3038a071c0d080970a9615642a8818309c6180c13a820f06b601a43158fc8812f075c0e181a1038e07140d190b722ce013482d81450d021a142be84f111ea025c2f5918b07de0d6c52790db0ee9025e278889109f63b7447d87611392171c7a8850323da001c6ee80970b32124c45a83cc91f70a9c7b1867d216e19e476e84f1234a0a8424f86b70c161fc43f988fb0fa616cc39c854b11e923ee7b1867d216e19e424f83db1302244470288f5a2ce42dc02681d720b6004474248ef943e0e444eb481194c60ac41544415882a2ebc6c184131b0d10564088bad082a3612408c4111021239e1228a5891cb0dac50448e3843632da46dc6051a11236631e8641079922ee4d2889688af22ec30a8456917735a43098d028f471e8c683480d8cf219f41a2897b101a138a450cadd17ed224e1a3801c90d7011c5004843983e30642548c068a37184430b8d0686df146c28a836f01d91f4605587d086570cac64c4815808224a22cfc4d50946167a407cb95170e2dda406c441036d20260398a7a900b092c18347fd89fe22ea3fcc2c914cd1fce12683068fdf011c2bc820a8f6327445054787962e0e52352c4c50d491dde1198d2a86f70dec48a401183460e6c708801106ed1dce3078d788edb06044214203845e080a3b5c2fd11860a8a37bc0b51bd11ba62bd867d0cde131492146cd802a12940a1913a817f02fc1e28f7c8043079c0078021198513966e4877309c91af62578dcb1e7d1aae2b785711b1119d617482e70621196e0f081e501e117f68b6851c8beb28642428a1a8b5b26e424289b68a630e748d785f4884b0e748d786711c22099c4a58377062a1454298868f0402109417c890512de0b4439a820f04ce0e7416885ad09a22b1a2d6c5fd0eee14ac03444258ce2265c17b81d680c332f46458c2319b601846a341f1997a322c6118cdb03e2086c10c8d45174210942dc4531873a19c44cb82f7235e16b40eb439f891a124c57b431b9b721a7c2e384c48623075c093c31b126a049c188431b824e251c2938097074e126447d831b0a5605cc0be8f870f8e1bbc36283d10f321f641fa8f4722d2168421689ac863719ac340924b02e5049e04b812711f5025e04b894706360e7c40686a70ce90c6e49a8dcd0c7a191418d85311255025e0b9817d11f6196c04b8eed12551a764a388fb0d3a198c32d83a7249a1f9452189ab0d190c464a388fb06221a72351c77d22f1049e1d3812702e50c460b98311128e43ec486865b0fc20e9a32dc645012d0c460b986a70cca373454486310621025e47d865b012e127c35189bf034619ac7028981176d1a8e7858172812f38844a08523101a459c85b804d1b6e1a1449a851703361a742638165012e250a32dc93f0b4e196c6db89351d0205ca34ec689018d196e8b390b7009a13c424f8fbd08be) (ReplayFast.packedGroup 6 0x34635383c501e20a9c1be80f30056037c05d82f70242034408d412184da0c4c49589ff15be066c5698a430fca1f9c37e8f3f061e40bc0c78aca82371c34908913c822b21f40038a9d152a0cb454c40f3878a0a9c06f82f7176e075a068c2a306b9020662980398c220002015c02b078a0a9c01c8e26805700e41e282a701e20bdc040802b007f0a8c1ad402b81c200ac00f803e81030f140298039054e03c417a82f7078a17040708081118e0bd4452816b1e1620a2040c3c50b820b74003890b108101861e282a301e100fe01f834280a70f1415382f701be075a01fc17110e500e61e282a701be03c401f803880a313a4188403f8286051417b81d7222a042c6674039878a005415380df01e20bdc151900506b62e4c1e280f105460bdc15380df028a051c2e084a5002a40141ad8143083213d456086cd1bae00fc15c80391a8234841a58cbc807f0d6c0198061007334e43038d3a80672e845cc8607172d00ae465816a8053050c0b54001800200e401583c11ab21704188800700a1000601c83c1005600a41be85c10622001c48186910fda1d7c1d5837d005200e401583c10622001c48186910fce1e7401988f31af20b7433a82cf059a0b1c6168ccb19ce03c429b803f0d8e34e4769824500022e9201fc4ef0d2239e43f38df70f3a162432c403380660bdc0158039007e0c42028c387120500fe17680290c3500ce10a803905c605846834031808e00c2015c02b1a0e35ac0908bf9023630b40918ba50cb605bc01e803913f221fc22482ef0a36124c6b98f57025210a41248d6503e63262018c2c901e100ae0aa802b174a00a46bc82bd185a04646b5402d847e0c1c14c402b80560a8c1ad8d38805700e40ec40299ad61eb41018d6b005a00e40198bf9007e00a408f8ba500b6364469c4029805a00ac5d282f7005200e44078241089900ae6b5803119961eb4016828d0056339a018c03f00620ad46834031807e00cc16e8030807f00cc5fc8d6b005200b42f78039185a02842398115151a332c01f8ba500a64894673828d0f5900fe0f08041046200fa019cd6b005a0a643d6403185820a92015c029005a0a641b680a317f100a60148033185a00b410a802b01022fe401881151ad500c610a8039005205541838033185a00b41468ce7006248942398d6a806300b410a803900560104028402b805200b4018802b051a339a015c02d005208540198c2d005600c417b8ba517f204440298039014a1ca41ec872e8063085401c8160805700e40ed4029806630b410a802d0072341c0148d3900622e9402981170452088c0af8d7305261a842bc87f519ce0cbc62a81dd014a1ca4694802b065500c60168029008e341c10a85ef00720344665821f1ae615842b440299a7200b40148ba5008200cc6168d0717f2044c10a803901e60bdc0ad81f122620cbc62a8d290062001c1884031827e077c018811302be028470f86d30d660146028809482b700b42f785790f4503ce4568bf91a0e085401c8a591066226c16f8a470cbe0e9c1f383c108a100a60198c2d1a0e2fe408982a5042a00b40298229043a00a469c8d73199615e42ca82bf0fea03cc7df820681e7315410a8033185a2fe4050802d03c217bc17b826704d60f34079832f06b103ce6ac803902be34a40ef813f0d621b6407981b9071e19b47574033805a00cc5d2815b0442341c3c882a4844300b410a82211a72193401682b51996152c15c8d59069634a41978e691b1908860198ba51ae6088427b432b900e1caa0adc2150072056c68381db82c20a620adc215045208746b98eb9199502060aa83dd053100ce01682150072010488c402f805e147c0ad8080805b00cc2f7802d174a34e4407824b18ee32644768c55006e00e40aa88051696076c6b28571055e0a9c01e87dd0ede101470c8d7b06561c6c46b44f7856a332a016c4f71a7214ec2b78d070066326415a8ccb005a0abc673402d84320bdc01686610e2607bc19191548a7715bc683820389ee00e469c824d02c100ce4078d6b0a762e940198203051e182c6b9823d0bde00e45a582db1a721bfc4909189245a3d2a101c53b174a00e4101453b806630b401c81550a7648d461685ef007235ac8f1811908e6250c00388fe8a770a3c67380a50e521cbc36e8d6b0a5f11cc37c403399320aa401982a687b31b7457580f2840705540ecc8051a7105861838155878635f2066c405215d00ce2f7803318ed00fe2c68918806705845d28039185a2fe46b5811502be11cc0f28033014207642f7824f0556332c02b80f51a721b6c36c87670d661b440ed8d6508de113c4a683d9019a16340aa803f18a9076e214918882c330b46b58bf9022a02846b581db043205820edcc2d16ce05861558cca819f10442278c6d241d00e629780cf0ee630b43648039054e14bc1558ccb056235e464c8bf90142043c10c8b671ad500e66b58161174a075401c86c917f214bc3b98c2d05f20bf444d8d6508de113c2088a97000e1b820b0c13b0a5d00e62978039019f04ec5d24039842a1dcc61686c917f202842978053005200e46b98579019e339c14682ab0562226c49d8207199635e46b2800b0096076c2c583c718aa34e4532832f1af634a42b6813f0c4618cc35c85bd0e8232bc13940cf807235cc2bc86c917f200a43b98c2d00a60854050810f1a72))) (q (q (ReplayFast.packedGroup 6 0x17cc0b88a35031a2454291843b098e1d245db8a90832f038c0b08007130d063e48a8a95092616e48bf8d68831b038c0b0800702e2074451a417181c605ac0b080070d12261c43d83b9010505ae0718161000e05ac54b8171152a45fc2dc848f1ad105c60718161000e05bc54e416b81c605840038a9d02d605be353898282d7038c0b08007153a2a548bf85b902d624542498d6882d7038c2dc8161000e45fc54a91f51b1e2a620b0c0e302c227c435383ae82c3038c4f4838712b60d6c73c8d31139e0e6c75e80e082bf038c1ad415b9a062e242088d00807b00f402082a882ab068c076414381c6123450d41279ace2eac2088d70823710044ae411587060baa079c5f718d5008607181e103ca0082071c1d50d5a34fc2c383530e1d01a62158aac80c30844168402b805635aa022c671063500fe143800080670004620827b188500ae5228bf480470084015802305420f0c7ee4023804200dc35680331d76008c1d98e5c8047008401b80230d5a00cc75d866b005600fc022889515ae0cca022c0230bca178401080370d5a00cc75d802b007e21dc0f386312186063448d866b01760b741db813906ee038c0c9803d130614b4267895d1ae2461c35e82fb14c20f2c43e403f86820dc41db8044806700ac01b8021004600cc4fc803f077a435c18e867b16a228ca019c1ad0055008e011802180a2045406b80dd0066119403086790cfa179401b802b216e008409c81d1112a2b6403481a9004a468c130834701e60d6a08ac2a100a200ac17e849a81e70da40cb4069828a1bcc1a3406180563a74028802b02723f72028c1d700a2260c019803700563d8c29684cd09a2134c03086751fba3a746b8846314b627e48d18307217a435c12680f30e9a01a2079c6670cf60c02034c52d099a118c85e8465099e260c2f086811c5e20d40e3895d028603ca030c0330cca1a7c0e981c71c5e0a82028c0330cf21a9c33e8037005601441508061022a201451d839300d104560308051006619e40eb86a70cfa045428c819f08d20134034c06902d50456015805105423b7408a82bb0d6e182c3f887f30ead04563538033005601443d786790e723b8c0eb82a1022a3b743b087570fe610c4281800701e504560d1839b06ed0186015805105423b743d786a7006619e40eb867d0bc200dc1a483470fe620143f8860b0d6e0af415d81290ec236bc59383090642140c2a580070c06049c771819302a90146353802b006619e40eb86750cfa17942f085db006e118c23290b702360d241a381151c5e367485e819100a23ab45c481c502b6001c1878061024d056e0e3850319fd01460c9830908920c1c3f9823500a2071c0e282da80a310c433a85ef0576050c093897302aa01442cc861d02b21eec55f89bc82ab124c4da8ae115f6198c1c6817d06cd050e21880070a06105451184f912c9045626c84d70a2a225408a82bd199d046e5e68a32822b0c1c1a480d10fe608d42cf40818c161fc2019c03700560a9c07880810066170455d8faf0092045408d88b123c5046e07882bb10ae27143358e111045045688a810b14b60aec0c14081822a00ac13f80f1054e00dc0a18139060e0c4452d89f9103a0e7c246811b143626e43428e21061e05643348667234615340404033806603c20a1c0f1054e04e40eb85c1000e03c416e82a7006e00ac09c8a5b11d620740a191b50c8a138c7108e7d014e461c434882d023213e4481414380560a9c4fc80f1060e296c08a827f006e468c0a1811b0d0a36dc77f8346823718fc33b8d9d023610fc0bb414380560a9c4fc91a30b8209fc01b81431dde1a14318800701e20b7480c8de5110a0df472e8502828711840248f9f07e242f41a38543064104564c4802a806f045401b802b1ede221433e870c822b045401581ad1fb9045608a8143209e1a0434180370b0e00ac5738fdd08c628cc4fc921b012e37f20a1c02b022a00dc335866713123f7433d8d8113f20c7a08ac58706ae0452094d1f109ea25443014115822a19f401b89451156051c7138757005504861eb81191279045601580f10b0e045441887f31109046e6ce8ab8822b00ac01c881c81e70e7c18840378b0e00dc50140618232210a011c023005500de01b81cf076e00dc354803f9d3a00aa01bc02b006e0d5c7184037803a17046e685e10dd100ce09c82a6805700dc353802b0066018401f40d183ce224a01fc2f706b60d243868a0280670f1407882a300660bdc1ad403381e600ac068834100660bdc31f83c5054e037c07882dd007e075a070ca91000e279a029c0011a6e184469a403f8b360c842ac904d002a44547a98397022900ce01580d10682233417b80370c7e190c1e282a701be03c401f80f301c2036402981810a560c848ee8aad033e36bc53782bd10ee00cc560841881a303cc01582f706aa484489e8a02806f0f14079802b089233b43438c5b0002327c2b58a4b006e1edc38b81f70646484490d403f878a00fc153868713063d8c7cf844901e20aec6768d7f01a2000452587b50e4e1ca445740d1994a32ac2ef87b50e4e1ca415c8c0c807f046c1d083c501e200fc08d83c501e20a9c06f802b01e6034429581cb05ba0bdc4668341069219dc15182bb0566445486b91dd2402005441a8f5320022b0408ac801022900fe17b803e82370bdc07986a70745) (ReplayFast.packedGroup 6 0x186c09e85730c3603bc05882c909f60b14080839501fe049c6818d0919fe122429d85530d160702093c1270c3602c427d857305920e5408080fb09f610142b985cd01fa1cf4250845f0b7207f45a2906b0e72069442341fd85ce183c2448bfb169a0d9c1418739018e326c0fe8556870735c43078d7e824f15cc2e6873d080a186c07f857301f60b142348511117616cc09385910b2614ac78a84e0818305cc1748bdb19fe030422889390706102a30dc73b02e517d64c180268a1b1994342433b867614322efcb8b17ba044460b42d185a2180413f45c58a5610ba034c59100d116f62b9895e8b5b177c30a85bc8b1b04e407081350b5a000422b85c50272038409a85ad0eee1f5400080e10bbe17d45d3858d1a1117d630380008bbf177c68145c58272038409a85ad000203c410b82c30b8a18542efc6091ad9171609c80e1026a16b407882170586000468185bd8c0e34222d6c8a7042e392c3ad45a38822324a2cdcb21161e0864595459996d6303c10c8c088b1b087466645898b120c1c09c8bf68b130a645fb45878cf214721f2c15f03f23dba0c6c65d03190f6687b80268797022c013437f853611ba188c3fb004d05ce18883cb07b2001c0b98ebd120505ce0b983cb07b20dfc6e686311bc50f2e00383e512060f2c0b943e5800e1fdc02243cb9cf20f941e5456fa1fe19422b5c4f5004d15a66e686311bc915864e4873113b5156616482bd0541154e1aa800713b9152e2628bb28a87259c003834a8a7728b400383588a7309440af453781e204dc15343d385f60ccc1db842b02b20f4c8cb451f85f60ccc2dd83b681c7437c69783d306960564182402d81c600b2028c0e300a1146e0718a02812f038c04b450381c61ec227bc0e311dd13a60718674873f038c1cf42e181c60b8226cc0e30be9133e07185ac898f038c56f445181c61142188c0e3062109b6071826c8763038c1d844af81c627fa24dc0e313d5113607189088897038c29c442b81c6278a20cc0e30b451056071889c8803038c4cf43e781c627121eec0e3134d0f6607189be8797038c4d843c381c621321e0c0e30a050ea607183a8877b038c31a43b981c617121dbc0e3168d0ece07188be875f038c44c43ab81c621121d3c0e310cd0c1e071830683af038c0eb43a381c620a21c7c0e316010dee0718afc86ef038c566436d81c629aa1b3c0e314350d760718b0286b7038c567435981c62c121abc0e313710d560718a6c86a7038c583434f81c626ea1a5c0e3136d0cce07189bc865b038c505432b81c6228a18fc0e315c50c6e07189a88617038c452430581c62862180c0e312c50bee0718a1e85ef038c1ae42f581c62672175c0e3118d0b7e07189d685bb038c52e42cf81c629c2159c0e314a10a1e071897684ff038c1d1427781c62b4a130c0e315d1095e5c48b7904ee2e12118c7a104ae0382114c315153d088e0a291a28443196c23280fc843f0c541b842039712183c5d341f783be1ce20f3cf4f1c59077e24f80e70dd5077643781db8862009a0ecc0e31422001c57241bf833a06fa0eac5170d05074e809838b0e1210446e884ac839f37342e086a70af619ba0e5c0e306b634d20d6c3f511ed066640b80e0832f46bc38182fd1079063e2d38d8e831b176c34241418b4e009a05fd071004f038c0138141135a0bc40c680bf004e001c51188491b9a0114318917b1419063607189af017e009c0038a23109205c66e686a7158617020a0c0e3004e07444d780bf000e288c4248dcd008a18c48ba8a0c817f038c0138007017e23f40e889af1cf2259205fc10f01c6009c4d682f1000e259427c802680b31a9c3ff402781c6009c0b889ae804f009c0718059018e285a02cc6a70281009e0718a17136a009c02c8ae106163aec9258af880b3038c013814115f63b2c071802702822bec50b80bf127e26d43f287e700b23bec57c414181c6285c45a80451b9a41dc570857b10be26bc7c8874b0e122b2c37e884f10062bd446085e6817f038c0b881d114d101660718dd10dfa198c293819b0a42112c79f8ab1095a2bd405d83d1017d009e071817114d226d450b81d1127e063457c86a715f6149c01387e115c1009e0718499116e22cc33588f9176e004418480c1004e05f47c38edb0dde1bc436287450f321bf40a087d9069e016479f8f47209606648a2418d81c605c4534852b031a0c2c570418d81c626d4353853315f505c6071817115c226d450b88b3116a011457d818d15f2148431c8082831b038c4da88b5008a497c57d4045873a1a9c2e08dcd0af601120b8c0e3136a285c87d8afb0d4e038c3328dcd0c62154c76f8acb15122be20b5c389123d0586919877e81c3038c0b08007031a063c0718161000e05c451a818d122a065c07081cf13ea124454b40e181c60584003819702d61a240b88a35031a20e407080c70cc6038c00383fb122a3c0c08589f50bde17e42ff847f152e0dec34688350872145c29184910fca1a8c342419781c60584003818d122a2a642468171146a065c0cd81cf1521065e0718161000e063448a8a99091a05ac3448171146a065c0d68a97039e038406383050fca1bf46e881cb03a618c432284af1535074e07183c5000e38842f58a9b10261f220e5c0e30395073e0718007122a2edc0e5c2e9060e0d6c67a41ad81c605ac0b080071532)) (q (ReplayFast.packedGroup 6 0x47c009802d0c95048618382a7048605cc09082bd18ed048e0908607174d048608c811f1779041e5d080d7185100b60168029016201240098ddb02e621a440e8119116220b206ec52b00a738b42a2402d805202c401688a90026014a058c029027202c2040c2b1010102c60148107002600041da80810c0e207a040cbfb0512326a01bc5a70fe1004e01b857d002602c406e81210052272435b853f1dba0bf470d8080824300a401b810785fa226a009c03701ba004c2be802907d229d401140d18b4e30845fb8d69171a332201bc037002634b4090803782e6037400980b1006e034409189b3020d048e2a3857d0c8a075c8da84f1024503461ed80d1004d048e24f853f12221cf43ed864f0b963a546e784e2806f00a406e8013016200dc32291b5009a059409189ed13ee075a091c2b9060e08fc19880510ec20dc41f3854713ed00de24f857d136600dc29f89110e7a3f74702867d136600dc00e849f09e21f4c8b383e30ab6193c033412181ba02c44d986a71fb9037600980b10afa00a415790b107b6009c06e80d102e50376009857d005242c41ed802905560bf444d80dc802702c42be80290026009c37583eb00460abc15580d102e60bf406ec0e10b7214d2068c4931742035c2498c28812f0bf40704031995a09f45e94013816200a401889830cf2004c0fb809701c20344155859b0e71025e03689830cf2117c5e480b100520c1c068873903ca173403240138062117c00980dd130619e404b410782423b7204bc5150046025c07640dd8026145401889830cf200a433e802303ca0dbc076884b05560bf483f80e1068e0bdc43840138afa00c44c1867907be081c009820a81af04640888bf480db0bf401440138052090c1cb823f045a07844c1867d029a035c0f3841f0c5e19cc5438013004a02bc0d0851504ea05bc13f401380260fe40a9810700d9035e2f0802909ea3d1409440d183ee1ebc39c406589aa128c2a68434806302c42be8029139214fc85884c11f2a1adc76e89830cfa182c3f884271e8a386c12689450692146a014c065006200a4058c04908ca15f41f98a3d01d602a4056853f0a8a06da030c433004d00a60ee8029016200c403280610a9e14fc2c7859501ba035c23180231c8a04ac503890680c300c40ee8573005202c40328719229213d48b1898303a210bc33c867d15b204ac1ff8d9d1d4e088c06880610046212c722406180ca088c0188a3f14ae16f40d482571d5a0d7c0308d09182a0994669406185ce183c26c8973099e056462b402980ca00c445388d30afe3ff402381e10162077451c825f024614fc2d7858f01ae009c0ad83830cfa14ac0e8812b140e44dc56c802902920d140d4836f06d20182091c1dd0062048c27a9148824701940ee825f1472234c018857f1ffa011c0f080b10a5a04ac0e8812301ae281c56c822302a719f420f8345062a32ca091c57f008e1cf407586791342039c6ce40b180ca077447580310ae605cc06980a709d2056c59880271306458c56c81c5021900c605881730002019406980a702a627f44588ab3154e012401881231a02342455482c10ec6085c6d08cb082a70194058817301a60004681865504f6338c1648d6d0c0a34d451c8d68816300040a985ad08ae163c6f8800108ae02c40a9c1c103fa388400080650b1a115c2d885ad01ae196c763815314721fbc40585d314f2152c78441538cb603c40d588110586054c78487871ca2094a0fec065000216340e084570b5a163c06b80dd0cb607f42e982c714f23b1c784869d0a62155c3f78f6f1f9907f603280f11472202a0e0c0650b1a000432d84f50bba16b422b85c10b1e16c41db81d10a8a0ec42a1868514aa39e431889731dbe0c12058c0270002056c0588615174102c6000802702b60a1405885a30ca902c600086e30b59019603282a50002186c09e82c90b59027e2d480e080cb02c430d813d00ca027c0e081fd0542226c12380fb03a20a8437589b3009e03f427886f5101a3d8a0fec06501620a840e0889b048e027c22f804f0c3604f42bf8aef01fa16bc4c1855d0cfa071407d81fc8383186c04f80b10382009c5848065054215fc07e85e1130619f47a88203079a074435385c509b618bc543875d0bda25ac4b9830f138d080e2c985c4813f02c4150857f013e172439e41c1925a056c117841116c609e45c2409f80ca295c058892d013e0704013815b04061044117cbf304f233820e0c06511aa070404f806514ae186c058892d027a0a842bf8aef01fa091c39e85cb1f4614744c181c50cfa07f4025875d2386233c1878485145507f64bd820a8383186c07d813c813f02c430d813d054203f402789b31c063e544b886b480cb186c09e80b1054215fc57780fd03ba013c4d980651c063e541cb84f31c5a027c2a28e0d024f156c27180b3036d01960ee80b10542019433c89831ec61baa032c61b027a077405882a103ee07144d9804f113603f40938065045e25ec33e8e12824f186c450892d021e185c2d38bdb17121c7465840b18c36173409381dd027a15f416080b101f61cf427d84a10382077c48041c181fa1ce4118804f0aad049e2b985cd0c3603f40938027027a02c416484fb058a03ec07f83950b7a212c4d189831ea203f40e0854d062a39440638cf11a620b9c27b41c182be03841718cf0824f) (ReplayFast.packedGroup 6 0x3c17e817701d603e429f81c11d1a003c17e80e101d603e40bb81c1004e16ac01b81910fe1070608081c08323010400940eb801e0bf408082b11b7a04fc07080270b5601446b4400f860e00dc006800f001601440758d6902470c1c127801281d716842f88140806f05dc028812301d6064491a864b02ee048c0758191246a009c29f820d229200da106c0eb02ee048c0968191804e014417e80e10b56064429f8e8d1ad1064602880f9017620742dc858881f3014432540eb824605dc0288191020203e40e080eb0c950646091817700a248d476e81770321048e0bb82ad0246144428b88bb041a01445248685103e0cdc206420d855e0ac42418177216215f42af81230b7a44b43d485170a22292415688bb112e0abc15882ab00a2100c1fd8823004e051c5e28d690b56098a101c2030a39082e01085e50a8a1574101c55704e905de21e8123004605dc17e889b14e505de21e8123025a008a028c051004e058c249817282df180451b8f4482470ac4157848081bb1bac32289b280a3058c0b7802100a2004c183824100460ab40e7405182de008418391f109ea260c09182b100a201cc0a682410486161421a80dd02522aac40485c71f41048e0b78021060e048c0b78983060e008c15582ad055e05dc2f0867903da09bc00981fd812229dc0eb41ed8bca178444b84fb01da02d426b81ed0b3d05de0b7802302ee225c34984670092376a0bbc16f00460ab41838db704de09c40bb83df1bb62b247d08fad0b5e1a720bbc46f08ce27e445d862902ed07d626684d515a107b62a685af094615720eec73d13b61f8a0e0c3fb1b7a272452b857d080d066615782b11b7906461fd8307029a0904121879f09a639da0b7c16302e648d40b7849101020f0c0eb810b1e060aec2ff83b503061e94287416f82c60c1c0b984f501020fec8ac89c90ac23c0c1704081891a1244040800706f5058e09d8012807f2fcc01f8d0082b7341401f8bf682a722f4009414d860e09041218430827304d40094133856231da096c3070247090400941218bde279208fc10f03ad0466292888b099503a66dd802681af2a1422540cf9aba32441938d24805f09ac01740c5848a229a058c3cd08fa08a204bc2d505a603fc13f402f81e215542a88549079e0a8404b81ab05aa3ab456a9069047a00ba04bc12b01e20a842a885550a9203a2040c491091a289203fc5930b1e120a036c00712b1015e01682a901be2384078405584aa0662016c2a901e200b4553803b815600c609a8190805b01bc009402985420aa433c80ec802700a40168013006222a40ee4031805200b40588139005200bc158803110d205cc15e882d02322072018c57302a500be009802f03ba00a40188120805f00bc0168013005207740188307049a08dc91a8449007500c60168139005100be0098b79005a00a40ee8c95005e30240968307049a3222017c119027205ca016c013005a048c040802f00aa00c46498c0900ae077476e857302a61adc227841101420444239852f0dbe1d4c24a4057810200bc0168055024600c460480a10026324c4c98029192a104422780270562260c64d867d0a5e327436d856d1f8100c602b803101c100ee69a8d331a7600ec65d403180da00c402a802f005a05cc0888c20806300c402a802f005a004c014807f02e60c1c0998111018a093411a8c0f156a30aa03fc09700af020401885cd00aa00bc01680130246264c014821903da0aac15885350b32331466689db0142112402b8cc6806300bc0408123005a00a403f8227043224cc721803080ff00bc0168055024624f413e801319c215c44c980cf1db90156091808100520abc017802d0026077476e811f02e60bf401188d4805f00a406b8bbd056a00a406b8bbd00262fcc0918bcb0ae200b44c98bd300aa086403f8bf708260af45fd9083126e1c7c39187150eca1b2c01781f480ff00b40918bcb17a6086402a802901ae2ef40098bf3132615645fd858b041a1c8c365807f029a0c1a03fc10f00fe10445fa4153804627220a6c24d17cd035e01680d702e600b40918bcb0026020401481dd05fa038410c8e4317a502060918029103e00041538607010104fe17e85b88247004c09181dc826705cc08882af184d025e04b8028824700a400980c9848616e43d284f51c79028e1d483b080af1044744852e805b004c01683d700ae2e043bb81dc80af048c0168b8505020f5c5b180a3172204cc02b8b6f123a0ce45c940579752188c0098b9f0ada15fc1e38035027e0ca402b84a9089203240b189c90dda2e9c2e186be826700b41eb828100523a645c940a3805a0f5c009802901460cdc49d81dc814700b41eb8281150e2dbc0918b8500262e7c5b18057089e2e8202bc013173e2ea408780a30052383c3b186d7026607745d08b6b0486015c07a84730faa2e9a091c02d07ae00a4183823f172500b601480b1005a0486183824d172500b6014802d055e2dac05885cd161e0ac45d382ad173a276c2b9801323ca2c245d080ed08e60e5429d839103a2154a058c01303b900b6000802905622e9c3038ba0802700a40098001016205cc016812102460a02090c02d005202c4009814d02a604845fa4153805a00a4058817300260004091c2b1055e048c083414d816205cc08f814d005a00a40588173055e041a0a6c0b102e6)))) (q (q (q (ReplayFast.packedGroup 6 0x10c00582131a4e49042798423005238344b880110056005c0af808b049608e427180331c3a1e5c0d0849f0016178c0e48f631caa19e422386f7054100ce0eb800b04d227dc16a8a4f0b2e15143604017802e0eec1258f588057024c0af40119a4e49040148043001e3f24005864513da25c4706849f005619e400880890e6a138c37b813b05410046015867912e200cc0088320806713cc360864513da383424f800b0c56017455684e30dee293a015c64521860c72014d2411a4e003c41d83d1005219f423a40299ede13cc037802902e612f40a89037115609b42638313030e0ddc59286f0805313cc24f8093011200a489d813b00a900a62d284bc801f20ec021800b0b0a077c7ca80290056003c0f88032806f16948e1403382e6002c14d829f0e1600c46a28d4b19ea19e433e860d2386352482d90be806305cc040810b03ad003e0b9829f0536003a015c00b00520a5414f829b1c063e54021883b012627cc19d80e10b5234da014ce031f2a16140f08043001600ac01480310126022410489710e6900c601580291c063e5401880330cee3d8a019c4f30d8100c601580291f2a002c3838b23207207e4917402b9c06108c7ca80430b0a20ec120889f04121a1419d851701c204ec0b9911908fe16a40408d448053380c7ca80430b0a078400582a50052024c044889f0412470c13484e28053010c2c28f951076002c01481f1104100a60b9800f867607e488c870a8017003c009802900620aa4005858511ce39b2005c029001e00c415282a9002600f4005802b1efa11b4342889700221032015c013001e00a401882a9117a002c0b98033006e03246f58081005500de007802900620aa400988bd0282056a019c029001e00c415485830052003c01882a50d0a19946db8013055222f40ad800b0002030430982c711b500c601980ab0062004a019c029001e03c4009800b006e09144568a8f065e226c24d883323d2459c680803309520c3c35d8cee806f00a4007880a8053010401480370026002c00780470cf203b4480857f11ce13a459740478016004c01480410b9a09cc29684f5124d01060078037054215fc00988e7001613a46784029802600a440a8041001619ac008c01103ad00a63358029001e00dc00581730542419c2e6906b00a21cf42be857b008e42dc207802722e60202028c037001e03f402280290cd6002c0b981d720d6419c150890102aa289c39c8493004e101c5558aa4805300dc0078013117a03cc0148037001e004c45e82a10b9a15cc39e906b001605cc249802700a202440af837280a319ac01b800f002622f4150826f120203f400580511112386c04581d7004a0c5c47c40518b5e01a2014c037001e004c45e8901005231aa01bc01300162814009800b02e6003c01b80210046119423180c500a221ac1748cfc80a322f426a80e718c611fc013805105ca0e7c5a240518a2a144c5998b35081e2a4a01fc6790f9100de91a800b827200dc007800b02a60a82005c03f0272003c0058037027a14e41b9403f825e004a005c03f006e15cc2e6873d00a2003c09c88bd040e226c4f08009001600342da8593027a0b1442388bb066e25242e285b880a300dc0a98139001e31ac01f80370ae604e400782a10b9a1cf448080fd0cf219f4076805100e6094c835813d01de0b2407f82c5020203ec1ca852b013e153425c884b1ca20dd204fc5a1004e44dc275848902ea154c29d86590f9a37d47b581bb071206541b340738272003c15082c1027901460d3890101fa024c1288703011a41ac013839303661224386831306b500de09c8036808f2fcc64982831a0100de0288027001e011c01b405180a2003c02382a1027a0b041184051801e011c8338093013d011e01f857f00a2011c009405180a202fa032c1c300c901460a0803f0cfa19e4013800f11421ea403980d108be07dc0278c671366226c37580b501da0dac02891670672065a068c03f001e22843d486790afe03f408784690fa2225c009812f102a29644738703042a384416380d11ae901ce16088c8807f003c09c807302b600fc06e809e80e7003c09c8153055100fe0078139055201cc0138e03007e03ac0a9815a81d7103c01540dd8126004a064c4f3067d01ce09c80730f921a12039c00f054a0aa432d846b0bae075423780dd1366226c31f8835012614ac2a68e2c80a312940d288e51c21011e0498a58806f169c833400f80a2011c6b48141006e003c0b1830700e6090c0119235054d01ce0b18307006e003c028864b103a05342878a5b246a230c0398241045a16142308d9d0152157433486650252079a01bc00f006e03240114037806e032633f801280cb07140e38436806f14fc0078051006e48d476e403785fa038470d85a91ad1003e0238163006e0ac400790b1060e173415782ad055607940288d690b4e009c4c184f507f219e40f6826f03fa10c403281e708be0f7c105400f83ca0ab40238163060e00dc2e682af05560ac400780510bca15f443a8d690b4e009c0ee84f5223a07d4048852d0cf2080a023c163024500de01b812d006e0bf4070889b00a216a46b488bd019100de028881f0156223c009400f81d6003c17e80e1006e014409b804701f20aac0cc813f176903e601b8047001e0bf4070817700a2207429f81c11d1a009c2d58d6881d7) (ReplayFast.packedGroup 6 0x248c5d080ef0cba0f2c048843703421374007815a82270c44085815b004e010c0c140eb9d06045c0be84ef0c6e1a4486885ef077a0fd41e440798066045c24e86ef03ee03b408983e721dd01860198f5f022d00fe00580df036500ce01f806103ee03b40198a13022e01e4196901b01d6020a03cc1f701da00fc08b8e7900c30274089403f8066284c03781f701da149c08b80790ad600fc4fd832c807f126408b817d1f0e1f1c37786c507a21e643ec83f51e8e1684030403380de004c0688117027204740a981c701be3d8c04e8047078a044c01980ef007e46b41968157095d054e278806f00f201dc0a680e11d4e076c09e83c51ee6236209cc139065a054c04e803383ee03b408b81130066443c0b54153865a07dc07689fb022d04e608b84f103fa04e40fb80ed022e13c404e91c7022504e61e8844909e201bc00980d1022e01e403b813902a60384151820902c20762104c4f1093e01bc1888027023e04f4085854512ea367483c41f78d4e3d8c0fb4203805e07e489941f7840607da103c3f502a9080e06880bf8d4e02fc6e641f7822e284c0fb80d1095e073c1be809d0f26044a0b0c1611b8d07f686390431d4d07de08f80d102e1026602f809883eb1a9c30080b483e309fc6aa407b80f6124c5d040f781ee03ec27141ed8016037c0d441eb8b0205da0f3c31102b507761888482824f060401281271f2d075e080804683ab04a40a684ba83a3009c42a8154821f043c72b4099821e026204ac10f01290436087810c82e7043c668408f811e05ca049c09302e50226044817281bf037c0b941c785f205ca095c12b02e504ee09d8172811b02340b94101820205ca07fc0ff02e507161818172810f021c0b941c385fa05ca07dc0fb02e5035606a817281b7036c0b94135826a05ca07bc0f702e504be0978172826304c40b941c183ca1fe20dec19710d906ee00585e6836f159435541b380162a820d4c19708d5069e00583ce803f002c00f41a580162eda0d0c00b0bd5049600581248333002c2f1419780160f120c8c00b042502662028098830f10141f54177880a0fc20bac40507d9058e20285b8804f10d4013415b885a009a0aac42f004d054e1f18026829b0f6c013414987be009a0a0c427004d023e0478026827f108401340938126009a048c091004d04f62d7802682730f8401341378b62009a096c429004d02260448026825313cc013412787fe009a091c3fd004d01b60368286823b0c7c0038a0e822f0c6c00389608227270416e40f986ae001c4b440f394fe0cca076c9df04c103ae1958007107d039e1d9800710a103961d180071031037617f83a681a30d8418540c983d60baa062c44d05f50306005828a817f200c05ac00b0bce41da055c26706f1027e005885a813b07440b940979ba212b41e886fd0a4e148424c819b0cc63cfc3cd80bb10c9022e1fb85a709d61e24489878d0f3a19742b7405980160162039c9530e8d01a60be80071b9a18c4791897280af002c1e2850c80ab26140b940538bbe014c08b811d177d014e5b2811316d901060058545008100c6018800b07c901061e78684806f115c0004033800e285489489d480633e5470184f30b0a077c0f0800b006601042d084210062227c31e86450b5e08cc1e783cd1462223401b829300a6138402a85190bb21a5c826405583c2380c0208031113e08cc2d7800b1f2a18f41e78585079a19144468037052600cc2d0805303be374c1698f951c0613cc21081df0d321382029c1df0b0a28c46ce829303c20f34318804f02ea06040298b7506fa3aac22e81930a32194c2ec87cd0bde1a6c6fa8e83037a1a44215405383be367402781e10302137c7ca8e0309e6014c6e98aa305aa04ac3ca4053809e07840c08149035100de7ca80311c06010444f858503c2002c2d7863d079a0f3c01985d480630104019804f0b0a380c7ca81e1001e002c8e180530f6608542d782330a8a1a142f1829f052a0f3c0288037098a18ac018905b036d00c6005847b00622e8465e8cdb1a921cfc5f440318a323cc423d8097006100de7018f9509e6077c01b8dd880a73e5402791c3008200cc70184f303be003c00580530d0a0a7c028800b03f207848788063024d014e3d5800b03f2038402080330b0a078400786670a8a19e42e7859519f2014c30a860719f5014e5d08cbd043a33d2020c0331f2a16140f0800f00160104446805300aa07e407085a91aa101567ca8e0309e6077c3d98259006e394a029c5851f2a07840058041111a00cc00791fb113d010601980410cfa2082020ce03001e0e5c7ca85852386380c0078041001613cc0f08e2d10ba0cd481b405192f2011e09e81728083078427980530d0900ce005828d05320a6c7ca8e0309e6013c2c281df03c2003c014889f0d0a145c2a283fd1c5a16441cc802b85f2075a014c00b05450046053812b01c9003e0148135001e0044014800b05f20aa2014c02901c2005c007883b1eb2017c17b8824805300440078043001600ac021800b01260c0c09a825c802f004400780430016005c1f7841b024a19ac014802b0606015a015c2a30e9d00a602183ef0a821e9c04e85370c3e015a00bc011001e010c00580291c12005c3218343157a0d22014c011001e46b4322866b0cce3a14008800f0086002c00bc15f0126092c3a74011801e)) (q (ReplayFast.packedGroup 6 0x1a404980e10112023c09a813b025e01bc005856b007a004c238802d1e8a16a404380fd017201f2043c5a908e2001c24284cf1e0e0db203ec19900e63c2472582d905aa3ea403d4069801601a410a81630b56363c009407b82be0f9c13f8d4080e7057c6a2406981c207e40e2803d00d204d4043808d01fa0aa4150826900f6349c0e28a5301fa00cc01e8013005a0c3c05f807280f713c48d284e30ea2431a034c0e103f2071401e807b00fa13c48d2809701aa036c0348751067a263204bc1c503f200f407e82a104d201a40b391b480fb0714009802d00fa03f45298489017e0f9c0f8407d8bb6004c1fb803d005a02ec03e8033084a001c18784eb0b4e13941e9836d017a150a03ec5db000e0c3c27584990b4e13944e5836c80f703840fc81c5007a004c01686e50552196c06a80db00d205d401985c1061e01ce1f3827f0b4e01ec2448e4e80d301a43a890c7067a3f34271406989e2191c2df911b103501861ce8032807b002c0e38013007a122400580df0646001c6818bf5031e058c10a81f905e6402464a403d8016037c009802d00d201c409c8033038e011c077803d01fa01cc03083d1036501ce07b81d4807b001c14380f3007a36c40df4061800e018416785ed0be6025c331815c80c3142c72d8e6b00c101c62b58f4480d3002c06f813b032e11bc096803680c3001c19984ad06a500f6003828710a603ca009c00700260d5c01e834f00c203cc24c8101005a0a1c273897f02423f7a030c007020238ec300843d03ba01cc1a5403d800e004c1ab800b038e040401683a300e1004e016800700d2004c01e800b00c20e9c08081c700e301c403e813501aa007e27890290c8a46d485b881b02ca00c42018109020a00bc28b8f850bfe027c14b882f003e1ee410782d080fb071c08080470c8a003c85b407181be0f147aa406189e219148da90b702ca059c92f80c9020204142fc85ff003e3dec019401f8c8a002c335801f04ce049404f8017016219cc10f82cd11d100f603480e2802701a4016800700260d541ae80bd0a75004e034802d000e0404038803d0026071c02380bb01be036c03a807d1742123c1b68e23119d00f610a8101027604d401e856b011e01840ee83110bfe028c0ad8f9523820aa2051ce1b0c9a0aa201ec13b026a03f40378215020200b42d580a5001600f404d80150212266428b85190ba217bc2ff80f5014603442ed82a9040216dc6b440f581fa23140558315079903460038033014603d430c81790f761f148838e4d02d500f600585ab09da01bc016800703fe00f415082670066028c07a817901a2120c1fa841d0ee21de488386c502d706241a940d1842a17fc16180d1104d02967d7843d1eb6026a038c06901c201c4037808d026a024c052843d1eaa002c23485e902ed0296016800b14a603d41f380a481eb001c2f6836d02b239ca052c38b061d028e003848f06da233c05181d280e303840e1810100d200b400380470026037c06d807500e203d45d040758ad60c440e8407181c2070c08080470026037c034802d000e01c403a80a501eb123c1b688cf071e0e440e940a581c2004c0fc81c3020200b4191800702d60bcc63f8c1b14fa1c4c36b80f5014a335413383e704fe343a0b5c7370e661c5c36b81ef181603d40528c7904ce0f9c13f8ca081cf109401940698d4e1994544806881c7039c016800706aa0c8c041853a818717cc045407b800e150c740838e805b0274005816b005a15ac03d81830186150c46783b7034a14cc01940c380f625f401681830922030c1e8899500f60c3a061c0c31eea1f942918007034a00cc0cd8ee50e021e046e3845501c605ca0c1c07b1a5a0c3a03dc16b094e01ec2a1806902d601ec2a183b7034a1f84019407b80f6030c0c1830d0066066c4a986bc830701ec06184910a421264016856b02d6001c0d2803303363cfc35e86fb0e0218c474187810f82060c0b9810b062201e4241847f0b4217bc8ec8f84830710ec3c7818d08b105ce765835880f700b403d80f3034a149c0038521093200cc1ee819b0cc61f940da879b01f2038e21c810b01d101ee00383a302e100b6016807b02d6001c2d384eb061e069428f80330cc6038c2dd84011e59038e7b0854280f7254c071402d81c618c40b584f1097a42dc0b384f10ea200b4151807a81c705ac0b9816b02f6001c2d380e3061d05ce24984f10c8a46d485b81670ea216fc23b407b81c205cc03d416b834a05ac0ec830f09ce148424c856b00b2065c010800b000e00cc0cd81f701e60f7429386630fca1f9c3cd8dd10f3a10e473a846708d603841e8814901b21dac0fc84ab030203ac017863103063ccc0e088dc83ef066c290819709de05640fb8f850c6214f20fbc4670c7611aa0ecc14d1329060e01081370cae04f441a81a0824f06046d784370796049a0b5c059000e06940b58f61066505ae019838d0066198c443402da34a161401680f105520586134907882af099c01940b9894a144428a80b90049054e0d280328273002c0cb80df00a904760918026822f0124411411380160a52076c1c501c103ae0788465054103462b985b681230c440aa407982b6003c0134061887a03a2019c0610ad607dc01980ed01a2045c79e8aaf093a16842d486310dde3afc03c80e11d061d6404e80eb06fa044c0ec848d08f2) (ReplayFast.packedGroup 6 0xaa402e82a08023014c02780e100ae004407582c500ee0142008c04f00ae004402e800080230a8416a80490021017614b82c500a1015e007804f00ae0a84133826901fa0aa407b802f00aa01747da827f093e199439c405d84a20344021849f097a09fc262805d004a02b41a080f4815b052c800887680af03dc027802f00ae03ac232826711ba094405680d1896612d406c40ad829a0884021849f04fe037c262805d021d015e02180f70ea221fc049816105a9014e02780ef01aa014c02b80e08153165408e40578596013c07782bf005e084410780f7009e03ac3a881dd01c6127c15081e300ae02a40568f63088e1fec068405781ee078c1e680e3054203c40128103020a0c5c02b410584fe130c1b1867d097d040e0a38145096e1174757827e81df012402182a10582014206ac105009e038406a80ef052e237411d8d3081df03ac00882d681ab013c15082c100a208e469840cd8126011a029c10501ee013c01780e100a60afc15080eb019a035408182cb057e0a8402480f701d61d440ee81e304220f3425180ee8207078c1088544819b0124032d0790139014e07b804f005e078c10883cd0206042431480650092010c0294065841e078c027802500ca053c06681208213040c10880f7009e00bc0f183cd0212265c08b811b008608e424580d88237013c07b802f03c608441e68109022e040c107811b02420194024805385420b04029804680cb078c03281228207040c13482d68247078c0e680ff058241e4150412183c6013c075814904d20b04093411b932e03dc027811b04760364026848b0ea209a4075411b932e03dc027802f03c608441e684a311ba046c18c800d033e1ce43a8411b809e096c46e80f706620f148b38186822f083c0f180f7019e18bc05284d109be136c9158343121e013411c88dd10b2009c56287508213013c3168627019e02941a1823b19fe356c3068d56820b078c07b804f005e0df408480e104220414046847d132d0426084821101c104261be81e301ee013c01783cd020a038410783e704ce0dc423e8317022e0a82082c4c5151503de2be857711b903d689e80a481df012483c80a9088d038e07883f3054103664a28349014902de2c081eb0ea2191400e40a3827a047202bc55708b9015602b80b70c2e183c6ba404f809e015203bc0d301bd015600e8030809f00c402781f902bd013e2c2804f007a015401981f900ee027407085a9032e3d140f680a31f0a18c432987cd1d06441c862805880ef03bc2c2804f007a07e40ef81e100ee0a6406c80e1023e0bbc0c085a921e233da03bcf45032e07840f481a91eaa10fc2208f85106a048c070811f10c616a403b85910b2e02c46a7407780ee0bbc2d484ef01c503be0fc816303f203842d58d3681c708ac392865881a31a5413f40cb8b56344a02ac0550cd6265c08f40558196037c0ef866b0e720152065c51903d9004e33286a70025017e02f8094800f001c0a140c7800e032a062c0070a0502f600384f68173001c26c40b1800e25b2052c00704d9028e00380c4813f001c20c4097800e1b52047c0070c41023600383c08113001c70f4087800e0eaa001c0070005020e003836680fb001c517407b800e0c12037c007060101a600382fa80b3001c16f4057816e2b6c6b4403f8592014201ec56b09e205da00ec197001600741518017036606a47c28069032e007400b800b054606cc3d981330045005e0058016803b065c00e803d03423bbc01f811b037a15dc01b403f832e068402b8669006e3c24000403d832e00f401b85750e420bdc037403d832e00f4233843d087e00fc00080591e1100f601e803f832e00da01ec197007a00fc12382510046000416480d2807f001c2d083d10c6200f4136819700de163c46886530f9e374467882f1143a139c1dc84b0807b065c00580df03da00fc7c281c7054a0aa401e804f00a20b2446e85fb00df16b467c4069949a058c0a6403d855222b44c78820805b400444140139cce220a003c013000e01640634007800e004c016863d0c82031c009801d0d4e170434781ba805b004c6e680c6800f1324009801d018e073c0038377005a00f41d0835b090e0aca01ec013003a07d2016c007002608141bb800b038e0ebc0b6841505ea00b43538277013a020c159402d8a5a24c42b585a7091e31847f5858f1105005e14782990045004e009802d023d004e0058007007a004c2a1802d06da01a4037856b002d00062d68000802f471c7bd80e7076d004e291806900de002c2b5803d002601ec03e85f30c8a46d485b815107a2005c0188087017602242ed81c705510226242843b08a61f2c3be83f50f7a473c0134087890a10ec2918f7508aa1f943c289230e0a3dda03ec013090a10ec291806f001600f4016842b0192071c0ca8645236a42dc0a880f707a2005c02380bb1ef206ba037c013005a001c03d806f050e062c079406f80d2004c03e848500f60c3c037802d000e021c16785f30932139c2b5817d0f8e04641e88206810f0c3c0ac801300fa121421d807b0016071c273803d02f600b40ca81791de203840fc808704ce294c4c880bb0f0a1c1479f408787ce407a03ec07b061e00f4016800706da150c05e838e80f701a4038406f827604d403e82a5001601a4049806f04ce038401e8013005a1704043807a80fb))) (q (q (ReplayFast.packedGroup 6 0x7600684ef0046020c21d8689013e0044043852b0116018c019801d03323c246b6401d8cba168434486850c6219443e68e830d22007405e4033801a168427788df0d861f342ed8f490ca20384318813d026e21b2011c0230066047c0858f6103b900ce011809d0202016424181ad03b9008e2f7802300b2007434687e70f3a45a401a8f46804713bc0dc811f0202008c23f83f50a0d008e28c851702f23bac0058033061220da008c00d010e1244247805b013a15ac188805902f2002c0338eeb003200e428c84430202120c03f8011014a00cc7fa88fb206e25ca008c0190016163c41a8023006600440d34039801a123c248810101d100d62d08066801b014400680650139003601f8053001a012473c804c801b3a5c38887ed0702015c3a58a43014a02fc026400580520272001c00b006a15940028225001a00dc14b800317e900de05080c6801b00dc00582910b42003402a4037800604bc6144035806e003c002860d00160a5c089800319522f3c65182c318e600e401a8c0a807304bc01bc0050c1a044c001800d195100d601a84970111001600582911a06000e30b80030072002c1488005001e3402002c03900160a5c08982910c2e182c01b800d17c632145c78097000a2202006c00b05220032001c6170c2216841e8840f03b601cc001807511e20b2460e808f00762f8203ac0370b420f4420781db245201cc305861102620ac461b808f1809000e039840f0ac6182c308800300ea0a3c1468c0517a20adc5ea821b03e612440764075806e01cc30886170ac6103c0018be10526320c47885a107a2076c04980e10586238a039c00b052e185c1488563081e2f6c001c037089e00d41ea8dff0005019e2b5806680530bc401b8d0300e616a401480e0809337342e086a70af60122039c03705e201cc0708d031a6a09346b44073842a072a035c12911b23a9a033c31100c50196178806500ae073c1be805309de15a2032c06505e2013401f90ed02a5019617880651d0e0132032c17f05e2170435381911d220122000c0011c69007e000801e80c7000403c4031800200c2007c001001d017e000807480bb000442a403d800200f202dc0010171015e00083c280a700042a14051800201ea026c001076d00fe00083b0806f0004040811f243e0004248854300f60bc41d24021861200ca00ec66302a5005e2758506801b0a5c01f4001832e000400b81b30016003415382b1000d00060cb80370042007400580010b1e01341018834809b065c0108685077e06f2000c197000100ce0558032808b011401940498eea00ca021c35f018900f62fe803280572dd4019401b803600ca011cdb7006500663358032802b068c0194011862a00ca006c04f06fd00262b58154800f00340048007055e013c011400d8012001c1578011009e00343a881750afa16041538a2922cd00360048007055e003400882a3038e013c00a80e1010200645da805b012900662b5857710aa127c7b185b50b223d3403381c9021a029c05980af0b0e0a9a00ac009000e071c085811e800f002415180e10012001c151804f002a057c6454015800e003400482a3002a058c0968ba10432057c65e40158b52001c00482a300e5001e00680090546071c24981dd002a0b6c08f848d07360e8407080070066045429d40158012071c24981dd002207941348291055a0a3c00a8daf0eda3e84040401580560022006c009038e00542498011054600642ca859d00be003200cc009038e005424982a3211201ac8d4800c802b002400882a3038e005414e8019013204b463b40198012005414e82a318ee15dc2ca85b70012005414e8c7700220a8c2da803d0151005600480110546071c02f82b5020e071a008c0090546071c02780490086004415a82ab054e00645d0801501c10066249814903ba020200ace430b5230c40888c008023002415180e100220024151816302823d140a481c7002a12441db808103ba042c03d8f370761005600880090546058c0a085770b6a071c00a8b452002072408f40158012071c0218049020d004600482a3038e013c0708043176a124c0a483d9010100362b58026801300340048215009e00440af85668023003446e8197001d0036004821501ee058c8478009009e04b410b400981ee013c01780110e5a002433286a4801303dc008872d00a6262c0708055009e00bc16982d9002a00640288009001a012402682a9078a061c0a0813f027a0f341b28057245613840e4818480af029418c832480a338240bb813d0379006602780191c1205dc09e85f50182007200cc04f00920aa40cb818702820d4200ac0e1009e00bc008872d00aa005400c800d005b02dc012c13d11b1006602a8053009e00bc07b801105a61cb416c8015096609a47b1802d004a01242fb401580a60044169872d05b200548b3804d13ee006408f80fa802b013c029801105a61cb44c5826922ce00542718147014a0234067402d893e018c0339001098a1892008c01100a6013c070802d00a2015c07580df058a034a02bc02d00a2012402b82d501fe029c83c405784d20192016c057001e127c02180f7009e03ac110814d04d2060402a825101a200b202bc04301ee21e4704819711b9004602980f70022038402b804302ee047c0494057809e038c162823100a201dc71a4051809e) (ReplayFast.packedGroup 5 0xfd4004401b804a003200cc4ef0019004e7a280118ad6003e0008005001a00442d38f470f9a1e743c48553001e43ba008c005001a006c2d380130022003400286a71b9a170431885db0ca63c6c3e685ef1bea02d47ec80dc8027002c00c81570026373403080e70055004e002800d0023004c2154003801a002c0be8003002200dc3aa914102a218c43a280d701490036006800500d90036006801b0076000407980f90046030a006c00b007600542b5800101e602c407c8029001e00b400e8023001a009c070877b09fe06741fa81c30126055c0aa8031006500ee03886a701ca17040cc866503220d8c2f785db003647ac81d87be802345940084039870e004201bcde5002100360068417002100d6042801080672644006402da26a0042014cf370021009e7c1800c804b39e4008402388760032010c2ed0021007e1c28010803b1214006401b891e0032007c3890021000e1d6801080030044014809d00220034000848f000601b427685a702de10ac7a387cd0f9e3a0c3be817d070e13e479e8e7f1aa6434427e85090c121022000c09d020203a4221844503ba0c44007800b00060374033801b0126033400480db009e0004016801f014a3dbc0b4401b80fe432470c8f848007000c00bc015001f002c0e34003802a000c007800b01b6008c2b58067026a04ac02f807f0361003e0078003002a04ac0b7801d09060fd400b801a803b0044007816f09d6169c2f7801d226a498200ec00f003703cc009c01102f2002c1c28ed30f9a37d43a2909f1e860d3400c81930041003e00180bb002a0c442b580930016009c7a2852d0122036c2d0803100ba04ac0ee80e90bde06ac21c8517001e176c33e84bf02a2004c3eb87eb00363d1c079401b80220e243484013801a0f4472687830ed2116c3fe80f2801f196c01286848007004c1548191002a000c033801b03ba033439040038026005401182150036003424782a903220a84001800b008e003c00e8d93194e3004618867d036e00da00ec07f1105006e00a8100802700c40068011003a005400590c70036123c2d3802303f607e40528ee912d639e403e801307ca3512011c0e102c60034008848f05da032a00ec01d002a075c00685a7091e008c1248d688047012c866809b216e41fa00ec015003715ac04881e7025e024c2bc872103b900160028010802b00a4008c015002201a40438170802b00440348087008a02fc02180a4802301bc00686890022008c04f8083087600741fa84d50fbe1e2c3f4800b09de43543468f83003214141be8119003605e401e801500b1007600886890046027c041801d001a10ec296808b0ad5)) (q (ReplayFast.packedGroup 3 0x1e2a88000800b1504000c001000e006400280090b420fd400a849900190026008800f003a01aa002c005001e0022003c00b000d006e008801d00810066007800503b5005e0058017005d000e001800b03f1003601189570019004e7f3800c8003004400980010c05005600d801300f900460018005001e004405140058006003c00a80928007038401080050032000a002c01f0009008e29480058036004c002842a803b006c00980c880370004002800d0022006c00e80a51eca17b42a980390a02218200ec0150022001400080130016003c00d8553003a008c01a80e10126028c0e381f9005e00e43018027000e) (ReplayFast.packedGroup 1 0x40a880030025000600590c70012000400280070c91000e31880088003000c000400b80620002004c007000a006a000c0170001))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26921 : (runProg 6 (evenMask 217) (s26921,get4 s26921 0) p26921).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2071 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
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
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [18] [40, 46] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 54] [40] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h16 h27 h28 h30 h56 h60 h64 h76 h78 h80 h87 h91 h94 h104 h110 h112 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u48 := (R u112 Z2435 112)
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u60 (R u43 (R u27 Z3009 27) 43) 60)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s26921 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3988,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z927,(R Z5117 u78 78),Z927,Z927⟩,⟨(R u107 Z1827 107),(R Z7022 u104 104),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u87 Z2833 87)⟩,⟨⟨Z165,Z4318,Z165,Z165⟩,⟨Z1105,Z5297,Z1105,Z1105⟩,⟨(R (R Z2046 u104 104) u111 111),Z7429,(R (R Z2046 u104 104) u111 111),(R (R Z2046 u104 104) u111 111)⟩,(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩,⟨⟨(R u87 Z336 87),(R Z4762 u78 78),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1238,Z5767,Z1238,Z1238⟩,⟨(R u45 Z2305 45),(R (R Z7653 u30 30) u94 94),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3455⟩,⟨⟨(R u107 Z551 107),(R Z4936 u76 76),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1575,(R (R Z6797 u30 30) u94 94),Z1575,Z1575⟩,⟨(R u113 Z2556 113),(R (R (R Z7796 u30 30) u64 64) u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4060 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z999,(R Z5159 u78 78),Z999,Z999⟩,⟨Z1866,(R (R (R Z7128 u28 28) u30 30) u94 94),Z1866,Z1866⟩,(R (R u56 Z2866 56) u64 64)⟩,⟨⟨(R u1 Z195 1),Z4466,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1142 u94 94),Z5396,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7462 u104 104),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R Z3261 u111 111)⟩,⟨⟨Z369,Z4802,Z369,Z369⟩,⟨(R Z1306 u91 91),(R (R Z6314 u30 30) u94 94),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u45 Z2336 45),(R (R Z7691 u28 28) u104 104),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3501⟩,⟨⟨(R u109 Z659 109),(R Z4983 u76 76),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u87 Z1618 87),(R (R (R Z6850 u30 30) u94 94) u104 104),(R u87 Z1618 87),(R u87 Z1618 87)⟩,Z2628,Z3722⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4146 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1027,Z5211,Z1027,Z1027⟩,⟨(R u109 Z1925 109),(R (R Z7218 u30 30) u94 94),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u126 Z2989 126)⟩,⟨⟨Z261,Z4564,Z261,Z261⟩,⟨(R u87 Z1186 87),Z5599,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u43 Z2211 43),(R Z7528 u28 28),(R u43 Z2211 43),(R u43 Z2211 43)⟩,Z3335⟩,⟨⟨Z429,Z4860,Z429,Z429⟩,⟨(R Z1354 u94 94),(R (R Z6570 u30 30) u94 94),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u113 Z2507 113),(R (R Z7742 u28 28) u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3560⟩,⟨⟨(R Z749 u16 16),(R Z5022 u76 76),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u80 Z1670 80),(R Z6895 u104 104),(R u80 Z1670 80),(R u80 Z1670 80)⟩,(R u49 Z2688 49),Z3829⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4201,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1065 u23 23),Z5260,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1976,(R Z7278 u104 104),Z1976,Z1976⟩,(R u45 Z3119 45)⟩,⟨⟨Z292,(R Z4738 u76 76),Z292,Z292⟩,⟨Z1213,Z5708,Z1213,Z1213⟩,⟨(R (R u107 Z2241 107) u111 111),(R (R Z7598 u30 30) u94 94),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,Z3394⟩,⟨⟨Z483,(R (R Z4910 u76 76) u78 78),Z483,Z483⟩,⟨Z1477,Z6719,Z1477,Z1477⟩,⟨(R u49 Z2524 49),(R (R (R Z7776 u30 30) u94 94) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3620⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5072 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1771,Z6978,Z1771,Z1771⟩,(R u126 Z2768 126),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4007,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z933,(R Z5126 u78 78),Z933,Z933⟩,⟨Z1841,(R (R Z7073 u30 30) u94 94),Z1841,Z1841⟩,(R u56 Z2844 56)⟩,⟨⟨Z174,Z4331,Z174,Z174⟩,⟨Z1114,Z5317,Z1114,Z1114⟩,⟨(R u56 Z2055 56),(R (R (R Z7444 u28 28) u30 30) u94 94),(R u56 Z2055 56),(R u56 Z2055 56)⟩,Z3211⟩,⟨⟨(R u87 Z345 87),Z4771,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1254,Z5790,Z1254,Z1254⟩,⟨(R u45 Z2309 45),(R (R Z7657 u30 30) u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3462⟩,⟨⟨(R Z587 u16 16),(R Z4946 u76 76),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1582,(R (R Z6820 u30 30) u94 94),Z1582,Z1582⟩,⟨(R u49 Z2579 49),Z7825,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3683⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4082 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1008,(R Z5171 u78 78),Z1008,Z1008⟩,⟨Z1879,(R (R (R Z7139 u30 30) u94 94) u104 104),Z1879,Z1879⟩,(R u113 Z2928 113)⟩,⟨⟨(R u65 Z225 65),Z4520,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1147 u94 94),Z5458,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2175,(R Z7476 u104 104),Z2175,Z2175⟩,(R u126 Z3294 126)⟩,⟨⟨Z380,Z4827,Z380,Z380⟩,⟨Z1317,Z6338,Z1317,Z1317⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7701 u30 30) u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3519⟩,⟨⟨(R Z665 u78 78),(R Z5002 u76 76),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R Z6854 u30 30) u94 94),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,(R u60 (R u56 Z2646 56) 60),Z3756⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4154 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1031,Z5215,Z1031,Z1031⟩,⟨Z1943,(R (R (R Z7248 u28 28) u30 30) u94 94),Z1943,Z1943⟩,(R Z2996 u124 124)⟩,⟨⟨Z267,Z4588,Z267,Z267⟩,⟨(R u87 Z1190 87),Z5607,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u43 Z2223 43),(R (R Z7534 u30 30) u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3352⟩,⟨⟨(R u65 Z443 65),Z4870,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1359 u94 94),(R (R Z6582 u30 30) u94 94),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u113 Z2511 113),(R (R Z7756 u28 28) u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3575⟩,⟨⟨(R u80 Z755 80),(R Z5035 u76 76),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6910,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R u113 Z2712 113),Z3848⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4218,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u87 Z1071 87),Z5268,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R (R Z1991 u104 104) u110 110),(R Z7291 u64 64),(R (R Z1991 u104 104) u110 110),(R (R Z1991 u104 104) u110 110)⟩,(R u126 (R u109 Z3139 109) 126)⟩,⟨⟨(R Z297 u78 78),(R Z4743 u76 76),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u56 Z1217 56),Z5716,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u43 Z2246 43),(R (R Z7602 u30 30) u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3417⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z4914 u76 76) u78 78),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1504,Z6736,Z1504,Z1504⟩,⟨(R u49 Z2528 49),(R (R (R Z7782 u30 30) u94 94) u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3637⟩,⟨⟨Z883,(R Z5078 u78 78),Z883,Z883⟩,⟨Z1775,(R (R Z6995 u28 28) u104 104),Z1775,Z1775⟩,Z2779,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4012,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u87 Z969 87),(R Z5141 u78 78),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1850,(R (R Z7098 u30 30) u94 94),Z1850,Z1850⟩,(R u56 Z2852 56)⟩,⟨⟨Z183,Z4348,Z183,Z183⟩,⟨Z1125,Z5363,Z1125,Z1125⟩,⟨(R u56 Z2065 56),(R (R Z7453 u30 30) u94 94),(R u56 Z2065 56),(R u56 Z2065 56)⟩,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z354,Z4783,Z354,Z354⟩,⟨Z1279,(R (R Z6066 u30 30) u94 94),Z1279,Z1279⟩,⟨(R u109 Z2322 109),(R Z7666 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3467⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z4956 u76 76),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u27 Z1591 27),(R (R Z6830 u30 30) u94 94),(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u113 Z2603 113),(R Z7835 u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4100 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1018,Z5193,Z1018,Z1018⟩,⟨(R Z1886 u104 104),(R Z7158 u104 104),(R Z1886 u104 104),(R Z1886 u104 104)⟩,Z2946⟩,⟨⟨(R u65 Z232 65),Z4552,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1178 87),Z5467,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2179,(R (R Z7503 u30 30) u94 94),Z2179,Z2179⟩,Z3319⟩,⟨⟨Z385,Z4832,Z385,Z385⟩,⟨Z1336,(R (R Z6458 u30 30) u94 94),Z1336,Z1336⟩,⟨(R u49 Z2491 49),(R (R (R Z7733 u28 28) u30 30) u94 94),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3528⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z5006 u76 76),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1656,Z6858,Z1656,Z1656⟩,Z2670,Z3773⟩⟩,⟨⟨⟨Z88,(R Z4161 u78 78),Z88,Z88⟩,⟨Z1035,Z5237,Z1035,Z1035⟩,⟨Z1962,(R (R (R Z7259 u30 30) u94 94) u104 104),Z1962,Z1962⟩,(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩,⟨⟨Z271,Z4628,Z271,Z271⟩,⟨(R u87 Z1195 87),Z5611,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u107 Z2229 107),(R Z7552 u104 104),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3373⟩,⟨⟨Z459,Z4882,Z459,Z459⟩,⟨(R (R (R u27 Z1385 27) u28 28) u59 59),(R (R (R Z6598 u30 30) u64 64) u94 94),(R (R (R u27 Z1385 27) u28 28) u59 59),(R (R (R u27 Z1385 27) u28 28) u59 59)⟩,⟨(R u113 Z2515 113),(R (R Z7762 u28 28) u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3591⟩,⟨⟨(R u112 (R u80 Z812 80) 112),(R Z5058 u78 78),(R u112 (R u80 Z812 80) 112),(R u112 (R u80 Z812 80) 112)⟩,⟨Z1731,Z6942,Z1731,Z1731⟩,(R u113 Z2719 113),Z3860⟩⟩,⟨⟨⟨Z150,Z4249,Z150,Z150⟩,⟨(R u87 Z1083 87),Z5276,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1996,(R (R Z7402 u30 30) u94 94),Z1996,Z1996⟩,(R u109 Z3147 109)⟩,⟨⟨Z309,(R Z4751 u78 78),Z309,Z309⟩,⟨(R u56 Z1221 56),Z5731,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u112 (R u107 Z2269 107) 112),(R (R (R Z7643 u28 28) u30 30) u94 94),(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩,Z3433⟩,⟨⟨(R Z510 u78 78),(R Z4922 u76 76),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1513 u94 94),(R Z6758 u104 104),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u49 Z2532 49),(R (R (R (R Z7786 u30 30) u64 64) u94 94) u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3652⟩,⟨⟨Z905,(R Z5087 u78 78),Z905,Z905⟩,⟨Z1781,(R (R Z7001 u30 30) u94 94),Z1781,Z1781⟩,(R u56 Z2789 56),(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4050 u76 76) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z992,(R Z5149 u78 78),Z992,Z992⟩,⟨Z1859,Z7111,Z1859,Z1859⟩,(R (R u56 Z2861 56) u64 64)⟩,⟨⟨Z190,Z4429,Z190,Z190⟩,⟨Z1133,Z5375,Z1133,Z1133⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7457 u30 30) u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3244⟩,⟨⟨Z360,Z4792,Z360,Z360⟩,⟨(R Z1301 u91 91),(R (R Z6134 u30 30) u94 94),(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨(R u109 Z2326 109),Z7678,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3495⟩,⟨⟨(R u45 Z627 45),(R Z4965 u76 76),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u87 Z1607 87),(R Z6845 u28 28),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u113 Z2613 113),(R Z7847 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4126 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1023,Z5200,Z1023,Z1023⟩,⟨Z1890,(R (R Z7193 u30 30) u94 94),Z1890,Z1890⟩,(R u60 Z2962 60)⟩,⟨⟨Z244,Z4556,Z244,Z244⟩,⟨(R u87 Z1182 87),Z5488,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R Z2202 u110 110),(R (R Z7513 u30 30) u94 94),(R Z2202 u110 110),(R Z2202 u110 110)⟩,Z3325⟩,⟨⟨(R u80 Z393 80),Z4851,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1347,Z6478,Z1347,Z1347⟩,⟨(R u49 Z2499 49),(R (R (R Z7737 u28 28) u30 30) u94 94),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3553⟩,⟨⟨Z724,(R Z5014 u76 76),Z724,Z724⟩,⟨Z1660,Z6889,Z1660,Z1660⟩,(R (R Z2679 u120 120) u124 124),Z3823⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4186 u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1040,Z5241,Z1040,Z1040⟩,⟨Z1967,(R (R Z7263 u30 30) u94 94),Z1967,Z1967⟩,(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64)⟩,⟨⟨Z283,(R (R Z4733 u76 76) u78 78),Z283,Z283⟩,⟨(R u87 Z1199 87),Z5624,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u107 Z2234 107),(R (R (R Z7588 u28 28) u30 30) u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3384⟩,⟨⟨Z472,(R (R Z4904 u76 76) u78 78),Z472,Z472⟩,⟨(R (R (R Z1463 u76 76) u91 91) u124 124),Z6674,(R (R (R Z1463 u76 76) u91 91) u124 124),(R (R (R Z1463 u76 76) u91 91) u124 124)⟩,⟨(R u113 Z2519 113),(R (R Z7772 u30 30) u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3616⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5064 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1756,(R Z6972 u28 28),Z1756,Z1756⟩,Z2731,Z3864⟩⟩,⟨⟨⟨Z159,Z4272,Z159,Z159⟩,⟨Z1098,Z5284,Z1098,Z1098⟩,⟨Z2020,(R Z7417 u104 104),Z2020,Z2020⟩,(R u126 Z3186 126)⟩,⟨⟨Z330,(R Z4757 u78 78),Z330,Z330⟩,⟨(R u87 Z1230 87),Z5755,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R u45 Z2298 45),(R Z7648 u28 28),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3439⟩,⟨⟨(R u43 Z519 43),(R Z4928 u76 76),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1517 u94 94),(R (R Z6784 u30 30) u94 94),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u113 Z2552 113),(R (R Z7791 u30 30) u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3660⟩,⟨⟨Z920,(R Z5093 u78 78),Z920,Z920⟩,⟨Z1807,(R (R Z7005 u30 30) u94 94),Z1807,Z1807⟩,(R u87 Z2829 87),(R Z3979 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3998,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z930,(R Z5118 u78 78),Z930,Z930⟩,⟨(R u107 Z1828 107),(R Z7024 u104 104),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R Z2834 u120 120)⟩,⟨⟨Z166,Z4326,Z166,Z166⟩,⟨Z1107,Z5302,Z1107,Z1107⟩,⟨(R (R Z2047 u104 104) u111 111),Z7430,(R (R Z2047 u104 104) u111 111),(R (R Z2047 u104 104) u111 111)⟩,(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩,⟨⟨(R u87 Z340 87),(R Z4767 u78 78),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1239,Z5768,Z1239,Z1239⟩,⟨(R u45 Z2306 45),(R (R (R Z7654 u30 30) u94 94) u104 104),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3456⟩,⟨⟨(R u107 Z556 107),(R Z4937 u76 76),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1576,Z6801,Z1576,Z1576⟩,⟨(R u113 Z2557 113),(R Z7797 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4070 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1001,(R Z5164 u78 78),Z1001,Z1001⟩,⟨Z1867,(R (R Z7131 u28 28) u104 104),Z1867,Z1867⟩,(R u49 Z2902 49)⟩,⟨⟨(R u1 Z200 1),Z4513,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1143 u94 94),Z5407,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7468 u104 104),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R Z3262 u111 111)⟩,⟨⟨Z372,Z4803,Z372,Z372⟩,⟨Z1307,Z6318,Z1307,Z1307⟩,⟨(R u45 Z2338 45),(R (R Z7696 u28 28) u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3505⟩,⟨⟨(R u109 Z660 109),(R Z4984 u76 76),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1621 u91 91),(R (R Z6851 u30 30) u94 94),(R Z1621 u91 91),(R Z1621 u91 91)⟩,(R u60 (R u56 Z2633 56) 60),Z3733⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4148 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1028,Z5212,Z1028,Z1028⟩,⟨(R u109 Z1930 109),(R (R Z7229 u30 30) u94 94),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u126 Z2990 126)⟩,⟨⟨Z262,Z4566,Z262,Z262⟩,⟨(R u87 Z1187 87),Z5600,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u43 Z2212 43),(R (R Z7531 u30 30) u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3337⟩,⟨⟨(R u65 Z434 65),Z4861,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1355 u94 94),(R (R Z6574 u30 30) u94 94),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u113 Z2508 113),(R (R Z7747 u28 28) u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3569⟩,⟨⟨(R u80 Z751 80),(R Z5023 u76 76),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u80 Z1671 80),Z6898,(R u80 Z1671 80),(R u80 Z1671 80)⟩,(R u49 Z2694 49),Z3830⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4202,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1067,Z5261,Z1067,Z1067⟩,⟨Z1979,(R Z7280 u104 104),Z1979,Z1979⟩,(R u45 Z3121 45)⟩,⟨⟨(R Z294 u78 78),(R Z4740 u76 76),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u56 Z1214 56),Z5709,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2242,(R (R (R Z7599 u30 30) u94 94) u104 104),Z2242,Z2242⟩,Z3395⟩,⟨⟨Z484,(R (R Z4911 u76 76) u78 78),Z484,Z484⟩,⟨Z1483,(R (R Z6722 u30 30) u94 94),Z1483,Z1483⟩,⟨(R u49 Z2525 49),(R (R Z7777 u30 30) u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3632⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5073 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1772,Z6979,Z1772,Z1772⟩,(R u126 Z2769 126),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4008,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z934,(R Z5138 u78 78),Z934,Z934⟩,⟨Z1844,(R Z7076 u104 104),Z1844,Z1844⟩,(R u56 Z2846 56)⟩,⟨⟨Z177,Z4332,Z177,Z177⟩,⟨(R Z1119 u30 30),Z5321,(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z2056,(R (R Z7447 u28 28) u104 104),Z2056,Z2056⟩,Z3226⟩,⟨⟨(R u87 Z346 87),Z4773,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u27 Z1255 27),Z5827,(R u27 Z1255 27),(R u27 Z1255 27)⟩,⟨(R u45 Z2310 45),(R (R Z7658 u30 30) u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3463⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z4951 u76 76),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u27 Z1584 27),Z6821,(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨(R u49 Z2588 49),(R Z7826 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4084 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1015 u28 28),(R Z5172 u78 78),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨Z1883,(R (R Z7140 u30 30) u94 94),Z1883,Z1883⟩,(R u113 Z2934 113)⟩,⟨⟨(R u65 Z226 65),Z4528,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1175 87),Z5464,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2176,(R Z7485 u64 64),Z2176,Z2176⟩,(R u112 Z3300 112)⟩,⟨⟨(R u80 Z381 80),Z4828,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1327,(R (R Z6366 u30 30) u94 94),Z1327,Z1327⟩,⟨(R u112 (R u80 Z2480 80) 112),(R (R Z7703 u30 30) u94 94),(R u112 (R u80 Z2480 80) 112),(R u112 (R u80 Z2480 80) 112)⟩,Z3521⟩,⟨⟨Z689,(R Z5003 u76 76),Z689,Z689⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z6855 u30 30) u64 64) u94 94),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,(R u56 Z2647 56),Z3763⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4156 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1032,Z5216,Z1032,Z1032⟩,⟨Z1950,(R (R Z7251 u28 28) u104 104),Z1950,Z1950⟩,(R u107 Z3037 107)⟩,⟨⟨Z268,Z4600,Z268,Z268⟩,⟨(R u87 Z1191 87),Z5608,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R (R u43 Z2225 43) u59 59),(R (R Z7535 u30 30) u94 94),(R (R u43 Z2225 43) u59 59),(R (R u43 Z2225 43) u59 59)⟩,Z3357⟩,⟨⟨(R u65 Z446 65),Z4875,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u27 Z1371 27),(R (R Z6586 u30 30) u94 94),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u113 Z2512 113),(R (R (R Z7758 u28 28) u64 64) u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3578⟩,⟨⟨(R u80 Z756 80),(R Z5041 u76 76),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z6937 u30 30) u94 94),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2713 113),Z3854⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4220,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z1072 87),Z5269,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R (R Z1993 u104 104) u110 110),Z7399,(R (R Z1993 u104 104) u110 110),(R (R Z1993 u104 104) u110 110)⟩,(R u126 (R u109 Z3141 109) 126)⟩,⟨⟨(R Z298 u78 78),(R Z4744 u76 76),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1218,Z5719,Z1218,Z1218⟩,⟨(R u60 (R u43 Z2250 43) 60),(R (R Z7603 u30 30) u94 94),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3418⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z4915 u76 76) u78 78),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1506,(R (R Z6739 u30 30) u94 94),Z1506,Z1506⟩,⟨(R u49 Z2529 49),(R (R (R Z7783 u30 30) u94 94) u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3639⟩,⟨⟨Z894,(R Z5079 u78 78),Z894,Z894⟩,⟨Z1778,(R Z6996 u28 28),Z1778,Z1778⟩,(R u126 Z2780 126),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4016,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z986 u91 91),(R Z5142 u78 78),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1853,(R Z7108 u28 28),Z1853,Z1853⟩,(R u56 Z2853 56)⟩,⟨⟨Z186,Z4367,Z186,Z186⟩,⟨Z1127,Z5372,Z1127,Z1127⟩,⟨(R u56 Z2068 56),(R (R Z7454 u30 30) u94 94),(R u56 Z2068 56),(R u56 Z2068 56)⟩,(R Z3237 u59 59)⟩,⟨⟨Z356,Z4784,Z356,Z356⟩,⟨Z1286,Z6082,Z1286,Z1286⟩,⟨(R u109 Z2323 109),(R Z7673 u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3488⟩,⟨⟨Z618,(R Z4957 u76 76),Z618,Z618⟩,⟨(R u87 Z1600 87),(R (R (R Z6839 u28 28) u30 30) u94 94),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u113 Z2604 113),(R (R Z7836 u64 64) u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4120 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1019,Z5197,Z1019,Z1019⟩,⟨Z1887,(R Z7160 u104 104),Z1887,Z1887⟩,(R u60 Z2950 60)⟩,⟨⟨(R u65 Z233 65),Z4553,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1179 87),Z5472,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2195,(R Z7506 u104 104),Z2195,Z2195⟩,Z3321⟩,⟨⟨(R u80 Z387 80),Z4837,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1337,Z6466,Z1337,Z1337⟩,⟨(R u49 Z2492 49),(R (R (R Z7734 u28 28) u30 30) u94 94),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3545⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z5011 u76 76),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u80 Z1657 80),(R Z6862 u64 64),(R u80 Z1657 80),(R u80 Z1657 80)⟩,(R (R Z2675 u120 120) u124 124),Z3774⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4164 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1036,Z5238,Z1036,Z1036⟩,⟨Z1964,(R (R Z7260 u30 30) u94 94),Z1964,Z1964⟩,(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64)⟩,⟨⟨Z273,Z4652,Z273,Z273⟩,⟨(R u87 Z1196 87),Z5616,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u107 Z2230 107),(R (R Z7569 u30 30) u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3375⟩,⟨⟨Z460,Z4883,Z460,Z460⟩,⟨Z1450,(R Z6626 u64 64),Z1450,Z1450⟩,⟨(R u113 Z2516 113),(R Z7763 u28 28),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3613⟩,⟨⟨(R u112 (R u80 Z813 80) 112),(R Z5060 u78 78),(R u112 (R u80 Z813 80) 112),(R u112 (R u80 Z813 80) 112)⟩,⟨Z1742,(R (R Z6950 u30 30) u94 94),Z1742,Z1742⟩,(R u113 Z2720 113),Z3861⟩⟩,⟨⟨⟨Z151,Z4250,Z151,Z151⟩,⟨Z1093,Z5277,Z1093,Z1093⟩,⟨Z2006,(R Z7405 u104 104),Z2006,Z2006⟩,(R u109 Z3150 109)⟩,⟨⟨(R Z321 u23 23),(R Z4752 u78 78),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R Z1222 u23 23),Z5742,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u107 Z2270 107),(R Z7644 u28 28),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3434⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R Z4924 u76 76),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R Z1514 u94 94),Z6779,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u113 Z2549 113),(R (R Z7787 u30 30) u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3653⟩,⟨⟨Z906,(R Z5089 u78 78),Z906,Z906⟩,⟨Z1782,(R (R Z7002 u30 30) u94 94),Z1782,Z1782⟩,(R u56 Z2795 56),(R Z3975 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4052 u76 76) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z993,(R Z5150 u78 78),Z993,Z993⟩,⟨Z1861,(R Z7112 u104 104),Z1861,Z1861⟩,(R (R u56 Z2862 56) u64 64)⟩,⟨⟨(R Z191 u76 76),Z4430,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1134,Z5376,Z1134,Z1134⟩,⟨(R u45 (R u43 Z2113 43) 45),(R (R Z7458 u30 30) u94 94),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,Z3246⟩,⟨⟨Z363,Z4793,Z363,Z363⟩,⟨(R Z1302 u91 91),Z6174,(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨(R u109 Z2327 109),Z7679,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3496⟩,⟨⟨(R u45 Z628 45),(R Z4980 u76 76),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u87 Z1612 87),(R (R Z6847 u28 28) u64 64),(R u87 Z1612 87),(R u87 Z1612 87)⟩,(R u113 Z2616 113),Z3718⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4128 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1024,Z5202,Z1024,Z1024⟩,⟨(R u45 Z1892 45),Z7195,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R Z2971 u62 62)⟩,⟨⟨Z247,Z4558,Z247,Z247⟩,⟨(R u87 Z1183 87),Z5493,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R Z2203 u110 110),(R (R (R Z7522 u28 28) u30 30) u94 94),(R Z2203 u110 110),(R Z2203 u110 110)⟩,Z3326⟩,⟨⟨(R u80 Z396 80),Z4853,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1348,(R (R Z6498 u30 30) u94 94),Z1348,Z1348⟩,⟨(R u49 Z2500 49),(R (R (R Z7738 u28 28) u30 30) u94 94),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3555⟩,⟨⟨(R Z746 u16 16),(R Z5015 u76 76),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u80 Z1661 80),(R Z6891 u28 28),(R u80 Z1661 80),(R u80 Z1661 80)⟩,(R (R Z2680 u120 120) u124 124),Z3826⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4188 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1041,Z5246,Z1041,Z1041⟩,⟨Z1968,(R (R (R Z7264 u30 30) u64 64) u94 94),Z1968,Z1968⟩,(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩,⟨⟨Z285,(R Z4734 u76 76),Z285,Z285⟩,⟨(R u87 Z1200 87),Z5631,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u107 Z2238 107),(R (R Z7591 u28 28) u104 104),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3385⟩,⟨⟨Z475,(R (R Z4905 u76 76) u78 78),Z475,Z475⟩,⟨(R (R (R Z1464 u76 76) u91 91) u124 124),Z6682,(R (R (R Z1464 u76 76) u91 91) u124 124),(R (R (R Z1464 u76 76) u91 91) u124 124)⟩,⟨(R u113 Z2520 113),(R (R Z7773 u30 30) u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3617⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5065 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1768,(R (R Z6973 u30 30) u94 94),Z1768,Z1768⟩,Z2734,Z3866⟩⟩,⟨⟨⟨Z160,Z4273,Z160,Z160⟩,⟨Z1099,Z5286,Z1099,Z1099⟩,⟨Z2038,(R Z7424 u28 28),Z2038,Z2038⟩,(R u126 Z3189 126)⟩,⟨⟨(R u87 Z332 87),(R Z4758 u78 78),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1232 87),Z5760,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u45 Z2299 45),(R Z7649 u28 28),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3451⟩,⟨⟨(R u43 Z521 43),(R Z4929 u76 76),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1518,Z6786,Z1518,Z1518⟩,⟨(R u113 Z2553 113),(R (R Z7792 u30 30) u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3671⟩,⟨⟨Z922,(R Z5096 u78 78),Z922,Z922⟩,⟨(R u107 Z1815 107),(R (R Z7006 u30 30) u94 94),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2830,(R Z3980 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3999,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z931,(R Z5119 u78 78),Z931,Z931⟩,⟨Z1837,Z7031,Z1837,Z1837⟩,(R u56 Z2841 56)⟩,⟨⟨Z167,Z4329,Z167,Z167⟩,⟨Z1108,Z5314,Z1108,Z1108⟩,⟨(R u56 Z2052 56),Z7431,(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩,⟨⟨(R u87 Z342 87),Z4768,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1241,Z5773,Z1241,Z1241⟩,⟨(R u45 Z2307 45),(R (R Z7655 u30 30) u94 94),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3458⟩,⟨⟨(R (R Z559 u76 76) u91 91),(R Z4941 u76 76),(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨(R u27 Z1578 27),(R (R Z6809 u30 30) u94 94),(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u113 Z2558 113),Z7798,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4078 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1002,(R Z5165 u78 78),Z1002,Z1002⟩,⟨Z1873,(R (R Z7136 u28 28) u64 64),Z1873,Z1873⟩,(R u113 Z2921 113)⟩,⟨⟨(R u1 Z206 1),Z4514,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1145 u94 94),Z5433,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7473 u64 64),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R Z3263 u111 111)⟩,⟨⟨(R Z377 u16 16),Z4807,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1315,Z6330,Z1315,Z1315⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7697 u30 30) u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3515⟩,⟨⟨(R u109 Z663 109),(R Z4985 u76 76),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1625,(R (R Z6852 u30 30) u94 94),Z1625,Z1625⟩,(R u60 (R u56 Z2639 56) 60),Z3735⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4150 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1029,Z5213,Z1029,Z1029⟩,⟨(R u109 Z1931 109),(R Z7237 u64 64),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u126 Z2991 126)⟩,⟨⟨Z263,Z4568,Z263,Z263⟩,⟨(R u87 Z1188 87),Z5601,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u43 Z2214 43),(R (R Z7532 u30 30) u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3339⟩,⟨⟨(R u65 Z437 65),Z4862,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1356 u94 94),(R (R (R Z6578 u30 30) u94 94) u104 104),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u113 Z2509 113),(R (R Z7754 u28 28) u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3572⟩,⟨⟨(R u80 Z752 80),(R Z5028 u76 76),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R Z1673 u94 94),Z6902,(R Z1673 u94 94),(R Z1673 u94 94)⟩,(R u49 Z2700 49),Z3831⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4212,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1068 u23 23),Z5262,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1988,(R (R Z7282 u64 64) u104 104),Z1988,Z1988⟩,(R u126 (R u109 Z3134 109) 126)⟩,⟨⟨(R Z295 u78 78),(R Z4741 u76 76),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1215,Z5710,Z1215,Z1215⟩,⟨(R u43 Z2244 43),(R (R Z7600 u30 30) u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3403⟩,⟨⟨Z495,(R (R Z4912 u76 76) u78 78),Z495,Z495⟩,⟨Z1484,Z6723,Z1484,Z1484⟩,⟨(R u49 Z2526 49),(R (R Z7778 u30 30) u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3633⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5075 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1773,(R (R Z6983 u30 30) u94 94),Z1773,Z1773⟩,(R u126 Z2777 126),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4010,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z959 u23 23),(R Z5139 u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1847,(R Z7081 u64 64),Z1847,Z1847⟩,(R u56 Z2847 56)⟩,⟨⟨Z179,Z4334,Z179,Z179⟩,⟨Z1122,Z5326,Z1122,Z1122⟩,⟨(R u56 Z2059 56),(R Z7448 u28 28),(R u56 Z2059 56),(R u56 Z2059 56)⟩,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z348,Z4774,Z348,Z348⟩,⟨(R u27 Z1266 27),Z5899,(R u27 Z1266 27),(R u27 Z1266 27)⟩,⟨(R u45 Z2311 45),(R (R (R Z7659 u30 30) u64 64) u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3464⟩,⟨⟨(R Z589 u28 28),(R Z4953 u76 76),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u27 Z1585 27),Z6824,(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨(R u49 Z2591 49),(R Z7833 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4088 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1016,(R Z5177 u78 78),Z1016,Z1016⟩,⟨(R Z1884 u104 104),(R (R Z7141 u30 30) u94 94),(R Z1884 u104 104),(R Z1884 u104 104)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u65 Z227 65),Z4532,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1176 87),Z5465,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2177,(R (R Z7492 u30 30) u94 94),Z2177,Z2177⟩,(R u126 (R u112 Z3306 112) 126)⟩,⟨⟨Z382,Z4829,Z382,Z382⟩,⟨(R (R Z1330 u28 28) u30 30),(R (R Z6414 u30 30) u94 94),(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨(R u112 (R (R (R Z2482 u104 104) u110 110) u111 111) 112),(R (R (R Z7704 u30 30) u64 64) u94 94),(R u112 (R (R (R Z2482 u104 104) u110 110) u111 111) 112),(R u112 (R (R (R Z2482 u104 104) u110 110) u111 111) 112)⟩,Z3522⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z5004 u76 76),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z6856,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,(R u60 Z2648 60),Z3769⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4158 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1033,Z5221,Z1033,Z1033⟩,⟨Z1955,(R (R Z7256 u28 28) u64 64),Z1955,Z1955⟩,(R u107 Z3042 107)⟩,⟨⟨Z269,Z4620,Z269,Z269⟩,⟨(R u87 Z1192 87),Z5609,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u107 Z2226 107),(R (R Z7536 u30 30) u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3359⟩,⟨⟨(R u65 Z449 65),Z4876,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R (R u27 Z1383 27) u28 28) u59 59),(R (R Z6590 u30 30) u94 94),(R (R (R u27 Z1383 27) u28 28) u59 59),(R (R (R u27 Z1383 27) u28 28) u59 59)⟩,⟨(R u113 Z2513 113),(R Z7759 u28 28),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3579⟩,⟨⟨(R Z776 u111 111),(R Z5046 u76 76),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6939,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2714 113),Z3858⟩⟩,⟨⟨⟨Z139,Z4228,Z139,Z139⟩,⟨Z1076,Z5270,Z1076,Z1076⟩,⟨(R Z1994 u110 110),Z7400,(R Z1994 u110 110),(R Z1994 u110 110)⟩,(R u109 Z3143 109)⟩,⟨⟨(R Z299 u78 78),(R Z4745 u76 76),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u56 Z1219 56),Z5724,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u43 Z2251 43),(R (R (R Z7604 u30 30) u64 64) u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3420⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R (R Z4920 u76 76) u78 78),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1507,Z6740,Z1507,Z1507⟩,⟨(R u49 Z2530 49),(R (R (R Z7784 u30 30) u94 94) u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3641⟩,⟨⟨Z896,(R Z5081 u78 78),Z896,Z896⟩,⟨Z1779,(R Z6998 u28 28),Z1779,Z1779⟩,(R Z2783 u120 120),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4047,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z989,(R Z5147 u78 78),Z989,Z989⟩,⟨Z1856,(R (R Z7109 u30 30) u94 94),Z1856,Z1856⟩,(R u56 Z2856 56)⟩,⟨⟨(R Z188 u76 76),Z4426,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1128,Z5373,Z1128,Z1128⟩,⟨(R Z2071 u48 48),(R (R (R Z7455 u30 30) u94 94) u104 104),(R Z2071 u48 48),(R Z2071 u48 48)⟩,Z3241⟩,⟨⟨Z357,Z4789,Z357,Z357⟩,⟨Z1287,Z6089,Z1287,Z1287⟩,⟨(R u109 Z2324 109),(R Z7674 u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3489⟩,⟨⟨(R u45 Z622 45),(R Z4959 u76 76),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1602,(R Z6843 u28 28),Z1602,Z1602⟩,⟨(R u113 Z2605 113),(R Z7837 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4122 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1020,Z5198,Z1020,Z1020⟩,⟨(R Z1888 u104 104),(R Z7166 u64 64),(R Z1888 u104 104),(R Z1888 u104 104)⟩,(R u60 Z2960 60)⟩,⟨⟨(R u65 Z237 65),Z4554,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1180 87),Z5475,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2196,Z7507,Z2196,Z2196⟩,Z3322⟩,⟨⟨(R u80 Z390 80),Z4849,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1341,(R Z6470 u104 104),Z1341,Z1341⟩,⟨(R u49 Z2493 49),(R (R (R (R Z7735 u28 28) u30 30) u94 94) u104 104),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3546⟩,⟨⟨(R Z696 u30 30),(R Z5012 u76 76),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1658,(R Z6869 u104 104),Z1658,Z1658⟩,(R (R Z2676 u120 120) u124 124),Z3810⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4166 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1037,Z5239,Z1037,Z1037⟩,⟨Z1965,(R (R Z7261 u30 30) u94 94),Z1965,Z1965⟩,(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64)⟩,⟨⟨Z276,Z4672,Z276,Z276⟩,⟨(R u87 Z1197 87),Z5617,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u107 Z2232 107),(R Z7572 u104 104),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3378⟩,⟨⟨Z466,Z4888,Z466,Z466⟩,⟨(R (R Z1461 u91 91) u124 124),(R Z6654 u104 104),(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨(R u113 Z2517 113),(R (R (R Z7770 u30 30) u94 94) u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3614⟩,⟨⟨(R u112 (R u80 Z823 80) 112),(R Z5062 u78 78),(R u112 (R u80 Z823 80) 112),(R u112 (R u80 Z823 80) 112)⟩,⟨Z1754,Z6955,Z1754,Z1754⟩,(R u113 Z2725 113),Z3862⟩⟩,⟨⟨⟨Z156,Z4252,Z156,Z156⟩,⟨Z1095,Z5278,Z1095,Z1095⟩,⟨Z2017,Z7406,Z2017,Z2017⟩,(R u109 Z3151 109)⟩,⟨⟨(R Z323 u23 23),(R Z4753 u78 78),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1228 87),Z5753,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R u112 (R u107 Z2273 107) 112),(R (R Z7646 u28 28) u104 104),(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩,Z3436⟩,⟨⟨Z512,(R Z4926 u76 76),Z512,Z512⟩,⟨(R Z1515 u94 94),Z6781,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u113 Z2550 113),(R (R Z7788 u30 30) u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3654⟩,⟨⟨Z907,(R Z5091 u78 78),Z907,Z907⟩,⟨Z1784,(R (R (R Z7003 u30 30) u94 94) u104 104),Z1784,Z1784⟩,Z2827,(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4054 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z995,(R Z5151 u78 78),Z995,Z995⟩,⟨Z1862,Z7114,Z1862,Z1862⟩,(R (R u56 Z2864 56) u64 64)⟩,⟨⟨(R Z192 u76 76),Z4432,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1137,Z5381,Z1137,Z1137⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z7459 u30 30) u94 94),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R Z3258 u111 111)⟩,⟨⟨Z365,Z4798,Z365,Z365⟩,⟨(R Z1304 u91 91),(R (R Z6198 u30 30) u94 94),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),Z7682,(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,Z3498⟩,⟨⟨(R u45 Z634 45),(R Z4981 u76 76),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u87 Z1613 87),(R (R Z6848 u30 30) u94 94),(R u87 Z1613 87),(R u87 Z1613 87)⟩,(R u113 Z2617 113),Z3719⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4138 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1025,Z5207,Z1025,Z1025⟩,⟨(R u109 Z1918 109),(R (R Z7206 u30 30) u94 94),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u126 Z2978 126)⟩,⟨⟨Z249,Z4560,Z249,Z249⟩,⟨(R u87 Z1184 87),Z5498,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R Z2204 u110 110),(R (R Z7525 u28 28) u104 104),(R Z2204 u110 110),(R Z2204 u110 110)⟩,Z3327⟩,⟨⟨(R Z402 u104 104),Z4858,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1349,(R (R (R Z6534 u28 28) u30 30) u94 94),Z1349,Z1349⟩,⟨(R u49 Z2505 49),(R (R (R Z7739 u28 28) u30 30) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3557⟩,⟨⟨(R Z747 u16 16),(R Z5020 u76 76),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u80 Z1668 80),(R (R Z6892 u30 30) u94 94),(R u80 Z1668 80),(R u80 Z1668 80)⟩,Z2681,Z3827⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4192,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1042,Z5258,Z1042,Z1042⟩,⟨Z1969,Z7270,Z1969,Z1969⟩,Z3105⟩,⟨⟨Z286,(R Z4735 u76 76),Z286,Z286⟩,⟨Z1201,Z5632,Z1201,Z1201⟩,⟨(R u107 Z2239 107),(R Z7592 u28 28),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3388⟩,⟨⟨Z478,(R (R Z4906 u76 76) u78 78),Z478,Z478⟩,⟨(R (R Z1465 u76 76) u124 124),(R Z6685 u64 64),(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u113 Z2521 113),(R (R Z7774 u30 30) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3618⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5066 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1769,Z6974,Z1769,Z1769⟩,(R u56 Z2750 56),Z3868⟩⟩,⟨⟨⟨Z161,Z4274,Z161,Z161⟩,⟨Z1101,Z5291,Z1101,Z1101⟩,⟨(R (R Z2043 u104 104) u111 111),(R (R Z7425 u30 30) u94 94),(R (R Z2043 u104 104) u111 111),(R (R Z2043 u104 104) u111 111)⟩,(R u126 Z3195 126)⟩,⟨⟨Z333,(R Z4759 u78 78),Z333,Z333⟩,⟨(R u87 Z1233 87),Z5761,(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u45 Z2300 45),(R (R Z7651 u28 28) u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3452⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R Z4930 u76 76),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨Z1572,Z6788,Z1572,Z1572⟩,⟨(R u113 Z2554 113),(R (R (R Z7793 u30 30) u64 64) u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3672⟩,⟨⟨Z923,(R Z5101 u78 78),Z923,Z923⟩,⟨(R u107 Z1818 107),(R (R Z7007 u30 30) u94 94),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u87 Z2831 87),Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4006,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z932,(R Z5120 u78 78),Z932,Z932⟩,⟨Z1840,Z7041,Z1840,Z1840⟩,(R u56 Z2843 56)⟩,⟨⟨Z173,Z4330,Z173,Z173⟩,⟨Z1111,Z5316,Z1111,Z1111⟩,⟨Z2053,(R (R Z7435 u30 30) u94 94),Z2053,Z2053⟩,(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩,⟨⟨(R u87 Z343 87),Z4769,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R Z1253 u120 120),Z5778,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u45 Z2308 45),(R (R Z7656 u30 30) u94 94),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3460⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z4942 u76 76),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u27 Z1579 27),(R Z6819 u28 28),(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨Z2575,(R Z7803 u104 104),Z2575,Z2575⟩,Z3680⟩⟩,⟨⟨⟨Z35,(R Z4080 u76 76),Z35,Z35⟩,⟨Z1005,(R Z5166 u78 78),Z1005,Z1005⟩,⟨Z1877,(R (R Z7138 u30 30) u94 94),Z1877,Z1877⟩,(R u113 Z2924 113)⟩,⟨⟨(R u65 Z221 65),Z4516,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1146 u94 94),Z5454,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2155,(R Z7474 u104 104),Z2155,Z2155⟩,(R u126 (R u112 Z3293 112) 126)⟩,⟨⟨(R Z379 u16 16),Z4812,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1316,Z6334,Z1316,Z1316⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7700 u30 30) u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3517⟩,⟨⟨(R u109 Z664 109),(R Z4990 u76 76),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R Z6853 u30 30) u94 94),(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,(R u60 (R u56 Z2645 56) 60),Z3741⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4152 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1030,Z5214,Z1030,Z1030⟩,⟨Z1939,(R (R Z7239 u30 30) u94 94),Z1939,Z1939⟩,Z2992⟩,⟨⟨Z264,Z4586,Z264,Z264⟩,⟨(R u87 Z1189 87),Z5602,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u43 Z2216 43),(R (R (R Z7533 u30 30) u94 94) u104 104),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3351⟩,⟨⟨(R u65 Z440 65),Z4867,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1358 u94 94),(R (R Z6581 u30 30) u94 94),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u113 Z2510 113),(R (R Z7755 u28 28) u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3574⟩,⟨⟨(R u80 Z753 80),(R Z5030 u76 76),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z6908 u30 30) u94 94),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2708 113),Z3842⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4214,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u87 Z1070 87),Z5267,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R (R Z1990 u104 104) u110 110),(R Z7286 u64 64),(R (R Z1990 u104 104) u110 110),(R (R Z1990 u104 104) u110 110)⟩,(R u126 (R u109 Z3137 109) 126)⟩,⟨⟨Z296,(R Z4742 u76 76),Z296,Z296⟩,⟨(R u56 Z1216 56),Z5711,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u60 (R u43 Z2245 43) 60),(R (R Z7601 u30 30) u94 94),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3412⟩,⟨⟨Z505,(R (R Z4913 u76 76) u78 78),Z505,Z505⟩,⟨(R Z1489 u30 30),Z6724,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u49 Z2527 49),(R (R (R Z7781 u30 30) u64 64) u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3635⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5077 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1774,(R (R (R Z6992 u28 28) u30 30) u94 94),Z1774,Z1774⟩,(R u126 Z2778 126),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4011,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u87 Z968 87),(R Z5140 u78 78),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1849,(R (R Z7086 u30 30) u94 94),Z1849,Z1849⟩,(R u56 Z2850 56)⟩,⟨⟨Z180,Z4346,Z180,Z180⟩,⟨Z1124,Z5342,Z1124,Z1124⟩,⟨(R u56 Z2061 56),(R (R Z7452 u28 28) u64 64),(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z353,Z4778,Z353,Z353⟩,⟨(R u27 Z1267 27),(R (R Z5994 u30 30) u94 94),(R u27 Z1267 27),(R u27 Z1267 27)⟩,⟨(R u45 Z2312 45),(R Z7661 u104 104),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3465⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z4955 u76 76),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1588,Z6826,Z1588,Z1588⟩,⟨(R u113 Z2602 113),(R Z7834 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4096 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1017,(R Z5182 u78 78),Z1017,Z1017⟩,⟨(R Z1885 u104 104),(R (R (R Z7144 u30 30) u64 64) u94 94),(R Z1885 u104 104),(R Z1885 u104 104)⟩,Z2942⟩,⟨⟨(R u65 Z231 65),Z4549,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1177 87),Z5466,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2178,(R Z7502 u28 28),Z2178,Z2178⟩,Z3317⟩,⟨⟨(R u80 Z384 80),Z4831,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1335,(R Z6454 u28 28),Z1335,Z1335⟩,⟨(R u49 Z2490 49),Z7710,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3524⟩,⟨⟨(R Z693 u16 16),(R Z5005 u76 76),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R Z6857 u104 104),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,Z2664,Z3771⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4160 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1034,Z5236,Z1034,Z1034⟩,⟨Z1956,(R (R Z7258 u30 30) u94 94),Z1956,Z1956⟩,(R (R Z3047 u91 91) u124 124)⟩,⟨⟨Z270,Z4626,Z270,Z270⟩,⟨(R u87 Z1194 87),Z5610,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u107 Z2228 107),(R (R (R Z7538 u30 30) u64 64) u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3372⟩,⟨⟨Z455,Z4877,Z455,Z455⟩,⟨(R (R (R u27 Z1384 27) u28 28) u59 59),(R (R Z6594 u30 30) u94 94),(R (R (R u27 Z1384 27) u28 28) u59 59),(R (R (R u27 Z1384 27) u28 28) u59 59)⟩,⟨(R u113 Z2514 113),(R Z7760 u28 28),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3589⟩,⟨⟨(R u80 Z811 80),(R Z5057 u78 78),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6940 u104 104),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2718 113),Z3859⟩⟩,⟨⟨⟨Z141,Z4232,Z141,Z141⟩,⟨(R u87 Z1082 87),Z5271,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R (R Z1995 u104 104) u110 110),(R Z7401 u28 28),(R (R Z1995 u104 104) u110 110),(R (R Z1995 u104 104) u110 110)⟩,(R u109 Z3145 109)⟩,⟨⟨Z300,(R Z4750 u76 76),Z300,Z300⟩,⟨(R u56 Z1220 56),Z5726,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u60 (R u43 Z2252 43) 60),(R (R Z7634 u30 30) u94 94),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3432⟩,⟨⟨(R Z509 u76 76),(R Z4921 u76 76),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1509,(R (R Z6755 u30 30) u94 94),Z1509,Z1509⟩,⟨(R u49 Z2531 49),(R (R (R Z7785 u30 30) u94 94) u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3649⟩,⟨⟨Z904,(R Z5082 u78 78),Z904,Z904⟩,⟨Z1780,(R (R Z7000 u28 28) u64 64),Z1780,Z1780⟩,Z2787,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4048,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z990,(R Z5148 u78 78),Z990,Z990⟩,⟨Z1858,Z7110,Z1858,Z1858⟩,(R u56 Z2859 56)⟩,⟨⟨(R Z189 u76 76),Z4428,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1131,Z5374,Z1131,Z1131⟩,⟨Z2102,(R (R Z7456 u30 30) u94 94),Z2102,Z2102⟩,Z3242⟩,⟨⟨Z359,Z4790,Z359,Z359⟩,⟨Z1299,(R Z6130 u28 28),Z1299,Z1299⟩,⟨(R u109 Z2325 109),(R Z7675 u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3491⟩,⟨⟨(R u45 Z625 45),(R Z4960 u76 76),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u87 Z1606 87),(R Z6844 u28 28),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u113 Z2612 113),Z7843,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4124 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1022,Z5199,Z1022,Z1022⟩,⟨(R Z1889 u104 104),Z7167,(R Z1889 u104 104),(R Z1889 u104 104)⟩,(R u60 Z2961 60)⟩,⟨⟨(R u65 Z239 65),Z4555,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1181 87),Z5487,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2201,Z7508,Z2201,Z2201⟩,Z3324⟩,⟨⟨Z391,Z4850,Z391,Z391⟩,⟨Z1342,Z6474,Z1342,Z1342⟩,⟨(R u49 Z2495 49),(R (R (R Z7736 u28 28) u30 30) u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3547⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z5013 u76 76),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u80 Z1659 80),(R Z6877 u64 64),(R u80 Z1659 80),(R u80 Z1659 80)⟩,(R Z2677 u120 120),Z3813⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4168 u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1038,Z5240,Z1038,Z1038⟩,⟨Z1966,(R (R Z7262 u30 30) u94 94),Z1966,Z1966⟩,(R u60 (R (R Z3076 u28 28) u59 59) 60)⟩,⟨⟨Z277,Z4692,Z277,Z277⟩,⟨(R u87 Z1198 87),Z5619,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u107 Z2233 107),(R (R Z7579 u30 30) u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3382⟩,⟨⟨Z471,Z4893,Z471,Z471⟩,⟨(R (R (R Z1462 u76 76) u91 91) u124 124),(R Z6658 u104 104),(R (R (R Z1462 u76 76) u91 91) u124 124),(R (R (R Z1462 u76 76) u91 91) u124 124)⟩,⟨(R u113 Z2518 113),(R (R Z7771 u30 30) u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3615⟩,⟨⟨(R u80 (R (R Z824 u76 76) u78 78) 80),(R Z5063 u78 78),(R u80 (R (R Z824 u76 76) u78 78) 80),(R u80 (R (R Z824 u76 76) u78 78) 80)⟩,⟨Z1755,(R (R Z6962 u30 30) u94 94),Z1755,Z1755⟩,(R u113 Z2726 113),Z3863⟩⟩,⟨⟨⟨Z158,Z4270,Z158,Z158⟩,⟨Z1096,Z5279,Z1096,Z1096⟩,⟨Z2018,(R (R Z7414 u30 30) u94 94),Z2018,Z2018⟩,(R u126 Z3185 126)⟩,⟨⟨(R u87 Z329 87),(R Z4755 u78 78),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1229 87),Z5754,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u45 Z2297 45),(R Z7647 u28 28),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3437⟩,⟨⟨(R u43 Z516 43),(R Z4927 u76 76),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R Z1516 u94 94),(R Z6783 u28 28),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u113 Z2551 113),(R (R (R Z7790 u30 30) u64 64) u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3656⟩,⟨⟨Z908,(R Z5092 u78 78),Z908,Z908⟩,⟨(R u43 Z1789 43),(R (R Z7004 u30 30) u94 94),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u87 Z2828 87),(R Z3978 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4056 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z996,(R Z5156 u78 78),Z996,Z996⟩,⟨Z1863,Z7116,Z1863,Z1863⟩,(R (R u56 Z2865 56) u64 64)⟩,⟨⟨(R Z193 u76 76),Z4465,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1140,Z5384,Z1140,Z1140⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R (R Z7460 u30 30) u64 64) u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R Z3260 u111 111)⟩,⟨⟨Z366,Z4800,Z366,Z366⟩,⟨Z1305,(R Z6310 u28 28),Z1305,Z1305⟩,⟨(R u45 Z2334 45),(R (R (R Z7688 u28 28) u30 30) u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3500⟩,⟨⟨(R u109 Z657 109),(R Z4982 u76 76),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1614,(R (R Z6849 u30 30) u94 94),Z1614,Z1614⟩,Z2626,Z3721⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4145 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1026,Z5209,Z1026,Z1026⟩,⟨(R u109 Z1924 109),(R Z7209 u104 104),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u126 Z2979 126)⟩,⟨⟨Z258,Z4561,Z258,Z258⟩,⟨(R u87 Z1185 87),Z5598,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R Z2206 u110 110),(R Z7526 u28 28),(R Z2206 u110 110),(R Z2206 u110 110)⟩,Z3328⟩,⟨⟨(R u1 Z414 1),Z4859,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1353,(R Z6538 u28 28),Z1353,Z1353⟩,⟨(R u113 Z2506 113),(R (R (R (R Z7740 u28 28) u30 30) u64 64) u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3559⟩,⟨⟨(R Z748 u16 16),(R Z5021 u76 76),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1669,Z6893,Z1669,Z1669⟩,(R u49 Z2682 49),Z3828⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4194,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1063 u23 23),Z5259,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1975,(R Z7272 u104 104),Z1975,Z1975⟩,(R u45 Z3117 45)⟩,⟨⟨Z289,(R Z4736 u76 76),Z289,Z289⟩,⟨Z1212,Z5642,Z1212,Z1212⟩,⟨(R u107 Z2240 107),(R (R Z7597 u30 30) u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3390⟩,⟨⟨Z481,(R (R Z4908 u76 76) u78 78),Z481,Z481⟩,⟨Z1466,Z6713,Z1466,Z1466⟩,⟨Z2522,(R (R (R Z7775 u30 30) u64 64) u94 94),Z2522,Z2522⟩,Z3619⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5067 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1770,(R Z6976 u104 104),Z1770,Z1770⟩,(R Z2759 u62 62),Z3875⟩⟩,⟨⟨⟨Z164,Z4292,Z164,Z164⟩,⟨Z1102,Z5292,Z1102,Z1102⟩,⟨(R (R Z2044 u104 104) u111 111),(R Z7428 u104 104),(R (R Z2044 u104 104) u111 111),(R (R Z2044 u104 104) u111 111)⟩,(R u126 (R Z3205 u110 110) 126)⟩,⟨⟨(R u87 Z334 87),(R Z4761 u78 78),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u87 Z1235 87),Z5762,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R u45 Z2301 45),(R (R Z7652 u30 30) u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3454⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R Z4931 u76 76),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u27 Z1573 27),Z6794,(R u27 Z1573 27),(R u27 Z1573 27)⟩,⟨(R u113 Z2555 113),(R (R (R Z7795 u30 30) u64 64) u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3674⟩,⟨⟨Z926,(R Z5116 u78 78),Z926,Z926⟩,⟨(R u107 Z1819 107),(R (R (R Z7008 u30 30) u64 64) u94 94),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u87 Z2832 87),Z3984⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26921 ok26921)
