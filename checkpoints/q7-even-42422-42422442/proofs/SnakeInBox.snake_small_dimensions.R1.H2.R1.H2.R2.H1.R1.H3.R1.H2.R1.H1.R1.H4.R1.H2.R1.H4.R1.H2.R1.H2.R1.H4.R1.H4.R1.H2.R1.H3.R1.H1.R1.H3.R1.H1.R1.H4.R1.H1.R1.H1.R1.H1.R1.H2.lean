import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s36500 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244331) (lf 8707655926492527198244) (lf 57349)) (node (lf 26940786663461) (lf 1135039058432458864) (lf 26940786663461) (lf 26940786663461)) (node (lf 99135754527527676485877828) (lf 9371810772940340330536) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 108807456308923179341512744) (lf 91268592222216) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 110512261111943) (lf 3178857) (lf 855780690384846896) (lf 110512261111943)) (node (lf 103915728511141) (lf 8265006119719660945432) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436448841) (lf 1144013269854945332) (lf 5436448841) (lf 5436448841)) (node (lf 140203907735783) (lf 792710503989641228) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 3422724115) (lf 107212987154460) (lf 107764890763326) (lf 3422724115)) (node (lf 98968060313746) (lf 12885426204) (lf 98968060313746) (lf 98968060313746)) (node (lf 5973385241) (lf 9371954901322555981888) (lf 5973385241) (lf 5973385241)) (node (lf 16980549845) (lf 7010510426915794632724) (lf 16980549845) (lf 16980549845))) (node (node (lf 1946378251) (lf 12080930868) (lf 1946378251) (lf 1946378251)) (node (lf 8523358271) (lf 8264952079822667284510) (lf 8523358271) (lf 8523358271)) (node (lf 1585320401457315920) (lf 950373881725190182) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 1148555360443678942) (lf 1044928582776586282) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1335443) (lf 3522881) (lf 12617809956) (lf 1335443)) (node (lf 31339370061833) (lf 1143997876691763224) (lf 31339370061833) (lf 31339370061833)) (node (lf 8560262138234951729288) (lf 105564659515436) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1925227) (lf 114358336749576) (lf 1925227) (lf 1925227))) (node (node (lf 13624254603) (lf 3457393) (lf 8707800048277673082928) (lf 13624254603)) (node (lf 12819243179) (lf 9298113859841822457880) (lf 12819243179) (lf 12819243179)) (node (lf 131956429430984) (lf 139650862661696) (lf 131956429430984) (lf 131956429430984)) (node (lf 62129856946225) (lf 936852085981970444) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 83418980732527781374738436) (lf 116559171977244) (lf 130857722298476) (lf 83418980732527781374738436)) (node (lf 11363716797751741415444) (lf 1144019866924613660) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1007709) (lf 1080977167783411788) (lf 1007709) (lf 1007709)) (node (lf 2023655) (lf 8707664924895688933396) (lf 2023655) (lf 2023655))) (node (node (lf 105014166282395) (lf 13825761358) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115691421873) (lf 8265006123018195828766) (lf 106115691421873) (lf 106115691421873)) (node (lf 1876131) (lf 1826872) (lf 1876131) (lf 1876131)) (node (lf 3178761) (lf 855781796473192498) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074084997) (lf 3457357) (lf 855787294433984550) (lf 11074084997)) (node (lf 1044928033423917192) (lf 7822176175558769311768) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100344237589254090412032012) (lf 1144008871808434220) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129722712141) (lf 81373255860236) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 9463480452) (lf 3473789) (lf 104465550524466) (lf 9463480452)) (node (lf 16040583335) (lf 954849988058529820) (lf 16040583335) (lf 16040583335)) (node (lf 134704470204565) (lf 131955220676686) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192074449) (lf 747685508603494414) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 204823) (lf 10603749406) (lf 204823) (lf 204823)) (node (lf 4228325427) (lf 1144027563506122780) (lf 4228325427) (lf 4228325427)) (node (lf 1728667) (lf 9372026969911710318676) (lf 1728667) (lf 1728667)) (node (lf 16980599019) (lf 8781695095570539806740) (lf 16980599019) (lf 16980599019))) (node (node (lf 1008911880453079192) (lf 900827140743299136) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 46734412161093) (lf 9298086841542593069086) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852630117) (lf 76974940848136) (lf 7852630117) (lf 7852630117)) (node (lf 3293461) (lf 1540256) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13355786375) (lf 3473751) (lf 11408965674) (lf 13355786375)) (node (lf 59926403964965) (lf 8264952076524132401176) (lf 59926403964965) (lf 59926403964965)) (node (lf 8781650092566125297806) (lf 131953475846196) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1135039063399416036) (lf 6272631652368769122316) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1006739465) (lf 10939990040) (lf 1071986461069115448) (lf 1006739465)) (node (lf 7583703081) (lf 810742494416699420) (lf 7583703081) (lf 7583703081)) (node (lf 1777863) (lf 8855337980866691924032) (lf 1777863) (lf 1777863)) (node (lf 2007157) (lf 765699907515662356) (lf 2007157) (lf 2007157))) (node (node (lf 10330573028832560988168) (lf 1144003926154002462) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 3825541145) (lf 9371702681051725103134) (lf 3825541145) (lf 3825541145)) (node (lf 15101305045) (lf 116012436684880) (lf 15101305045) (lf 15101305045)) (node (lf 139104664395965) (lf 1098968479770247204) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 95119098552453) (lf 1080973874818842696) (lf 95119098552453) (lf 95119098552453)) (node (lf 4899528711) (lf 105564391079976) (lf 4899528711) (lf 4899528711)) (node (lf 7047274535) (lf 103364831543304) (lf 7047274535) (lf 7047274535)) (node (lf 3473695) (lf 6494001601647080685604) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1106053) (lf 3244337) (lf 8707664933691781955620) (lf 1106053)) (node (lf 31339370061863) (lf 1144052856904466556) (lf 31339370061863) (lf 31339370061863)) (node (lf 128106595147973) (lf 927833887450169384) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175145191) (lf 96766150443016) (lf 16175145191) (lf 16175145191))) (node (node (lf 756688309476966532) (lf 3342697) (lf 1071953475719856176) (lf 756688309476966532)) (node (lf 130304812916909) (lf 8265042148516679974936) (lf 130304812916909) (lf 130304812916909)) (node (lf 62128917192777) (lf 9371900851529957670964) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194319) (lf 8707655913298387664908) (lf 16175194319) (lf 16175194319))) (node (node (lf 12013723795) (lf 98966985670684) (lf 134153170223166) (lf 12013723795)) (node (lf 133052920774802) (lf 14227767324) (lf 133052920774802) (lf 133052920774802)) (node (lf 15101272277) (lf 927851479636213832) (lf 15101272277) (lf 15101272277)) (node (lf 16443416757) (lf 8707628896098669903892) (lf 16443416757) (lf 16443416757))) (node (node (lf 1279038238836817932) (lf 927840490224205876) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 17114341567) (lf 105563719991326) (lf 17114341567) (lf 17114341567)) (node (lf 8302034753247350751392) (lf 116011094638640) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 9408965512754617893054) (lf 801737501433020464) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 872488965) (lf 3227973) (lf 9003074047650059616292) (lf 872488965)) (node (lf 97318121824421) (lf 86871619387416) (lf 97318121824421) (lf 97318121824421)) (node (lf 5302231115) (lf 116559775957036) (lf 5302231115) (lf 5302231115)) (node (lf 7181262891) (lf 7674485122781442850828) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624500363) (lf 3178869) (lf 8781695110963702595632) (lf 13624500363)) (node (lf 11879637135) (lf 9371954879332323426328) (lf 11879637135) (lf 11879637135)) (node (lf 1728707) (lf 123158724870216) (lf 1728707) (lf 1728707)) (node (lf 62129722695761) (lf 7231979437793722482700) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 117108257235091) (lf 131952334995484) (lf 117108257235091) (lf 117108257235091)) (node (lf 99517816152213) (lf 1080973869248479260) (lf 99517816152213) (lf 99517816152213)) (node (lf 679963) (lf 1144037459110920268) (lf 679963) (lf 679963)) (node (lf 135256306680024) (lf 855765297222058004) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 8191210140627843104918) (lf 15033720928) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 869299194305052832) (lf 900806791993557022) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1892515) (lf 1540191) (lf 1892515) (lf 1892515)) (node (lf 3178765) (lf 1098976176351641650) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221601413) (lf 3440975) (lf 129753513033766) (lf 13221601413)) (node (lf 1342130966025822242) (lf 94568200896536) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 100344827939109294114897932) (lf 8265096202707324796972) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129722466349) (lf 792721504743063564) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 11543879812) (lf 3383707) (lf 8781713126461723738162) (lf 11543879812)) (node (lf 1071953479747289230) (lf 1144001175226662940) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 9002984002601856041108) (lf 131955623329876) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507057856689) (lf 10738581518) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10268893331) (lf 900809546275553310) (lf 10268893331) (lf 10268893331)) (node (lf 4228325399) (lf 1080987063388209180) (lf 4228325399) (lf 4228325399)) (node (lf 9224371956932425629850) (lf 9372081028500401651824) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2072701) (lf 134150351650836) (lf 2072701) (lf 2072701))) (node (node (lf 352291) (lf 107215269232704) (lf 352291) (lf 352291)) (node (lf 97926681115941660810297348) (lf 9298113863140357341214) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778560549) (lf 78074452492296) (lf 6778560549) (lf 6778560549)) (node (lf 3473689) (lf 936856485370658884) (lf 3473689) (lf 3473689)))) (node (node (node (lf 7305658333200028598407) (lf 3318163) (lf 104465013653546) (lf 7305658333200028598407)) (node (lf 59926672416781) (lf 109961363914776) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535523156041) (lf 864790089602433076) (lf 44535523156041) (lf 44535523156041)) (node (lf 1135037413930598572) (lf 846766899294666764) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 5435940873) (lf 900809545872900120) (lf 16375513144) (lf 5435940873)) (node (lf 12953460909) (lf 927836086473162780) (lf 12953460909) (lf 12953460909)) (node (lf 2023635) (lf 1135012667535753280) (lf 2023635) (lf 2023635)) (node (lf 68727329300565) (lf 103364831641620) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 88520954912905) (lf 878307491728326696) (lf 88520954912905) (lf 88520954912905)) (node (lf 35737953443865) (lf 774706002426953758) (lf 35737953443865) (lf 35737953443865)) (node (lf 778319) (lf 950356289404665892) (lf 778319) (lf 778319)) (node (lf 1139548161054572732) (lf 801732003874881574) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 99517413499013) (lf 116561319460940) (lf 99517413499013) (lf 99517413499013)) (node (lf 13893181639) (lf 116559507521576) (lf 13893181639) (lf 13893181639)) (node (lf 16577798375) (lf 1098966279136378888) (lf 16577798375) (lf 16577798375)) (node (lf 3195173) (lf 91270471270436) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1597573) (lf 3359031) (lf 936838887815708708) (lf 1597573)) (node (lf 57728185999399) (lf 810731499300290584) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107132035269) (lf 9298167911833444024360) (lf 128107132035269) (lf 128107132035269)) (node (lf 16175145189) (lf 1044909887320424456) (lf 16175145189) (lf 16175145189))) (node (node (lf 900812294652502148) (lf 3309933) (lf 882808892869345328) (lf 900812294652502148)) (node (lf 130303739076749) (lf 1008889885857775640) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085573321) (lf 9372080995515052818484) (lf 123709085573321) (lf 123709085573321)) (node (lf 140203773452495) (lf 9002812825677532119052) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 15944596496403) (lf 548892) (lf 8781695128555888640080) (lf 15944596496403)) (node (lf 64325255864371) (lf 17046683676) (lf 64325255864371) (lf 64325255864371)) (node (lf 15101272265) (lf 1144024264971223112) (lf 15101272265) (lf 15101272265)) (node (lf 9298262528114529304756) (lf 792714902036152340) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10478164980977407000588) (lf 12886237248) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1581121) (lf 123155906297886) (lf 1581121) (lf 1581121)) (node (lf 843877) (lf 1062972119552196658) (lf 843877) (lf 843877)) (node (lf 3219847) (lf 936845490254381104) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409392645) (lf 3211591) (lf 846773498109362214) (lf 1409392645)) (node (lf 128104984289447) (lf 8264852997332330070040) (lf 128104984289447) (lf 128104984289447)) (node (lf 13893197963) (lf 139649520484396) (lf 13893197963) (lf 13893197963)) (node (lf 15906726059) (lf 6272559594774731063308) (lf 15906726059) (lf 15906726059))) (node (node (lf 1946263557) (lf 3252619) (lf 130853695766576) (lf 1946263557)) (node (lf 16040468623) (lf 756691601501437980) (lf 16040468623) (lf 16040468623)) (node (lf 64327403610181) (lf 13825065036) (lf 64327403610181) (lf 64327403610181)) (node (lf 13577312605488510992464) (lf 8707800028486463782924) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 117110136283269) (lf 139651063988252) (lf 117110136283269) (lf 117110136283269)) (node (lf 134702859460773) (lf 116553870311452) (lf 134702859460773) (lf 134702859460773)) (node (lf 104576584825608356753915930) (lf 8855392031758801862734) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16510681304) (lf 882808890990297108) (lf 16510681304) (lf 16510681304))) (node (node (lf 106113677910169) (lf 16912449571) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115624206496) (lf 9371846796239801221150) (lf 106115624206496) (lf 106115624206496)) (node (lf 1990851) (lf 5239505895649074839560) (lf 1990851) (lf 1990851)) (node (lf 3375377) (lf 114359947362360) (lf 3375377) (lf 3375377)))) (node (node (node (lf 7231862348606289805445) (lf 3391829) (lf 8707655929791062081578) (lf 7231862348606289805445)) (node (lf 15772000427) (lf 8264916047727113371672) (lf 15772000427) (lf 15772000427)) (node (lf 100948774286038799349235726) (lf 9372026947921477763116) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 110016824868412175078228012) (lf 855771899526365196) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 9961593097067773902854) (lf 3506559) (lf 104466221613112) (lf 9961593097067773902854)) (node (lf 35737416605737) (lf 900812289282998300) (lf 35737416605737) (lf 35737416605737)) (node (lf 729111) (lf 138553498501216) (lf 729111) (lf 729111)) (node (lf 1085498367919390896) (lf 7674638246268285353998) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10671546503) (lf 954852741804097566) (lf 10671546503) (lf 10671546503)) (node (lf 11437512784544570687510) (lf 1144046255204073500) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 8389402717) (lf 122606285062156) (lf 8389402717) (lf 8389402717)) (node (lf 1711436586065690716) (lf 801730904363253796) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 1400995) (lf 1008913531800387648) (lf 1400995) (lf 1400995)) (node (lf 1026937276696404162) (lf 9371954882630858309662) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15638241445) (lf 7231790284410349322248) (lf 15638241445) (lf 15638241445)) (node (lf 3391773) (lf 1071984265401319528) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1677795333) (lf 3473761) (lf 846774598292095024) (lf 1677795333)) (node (lf 97318390292621) (lf 123155503644696) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750412361) (lf 9298023803242437673012) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826572574799) (lf 846767998806310924) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 5436219405) (lf 954870333587488792) (lf 1062957276816310340) (lf 5436219405)) (node (lf 16174817457) (lf 1144008871808172060) (lf 16174817457) (lf 16174817457)) (node (lf 1826967) (lf 9298086860234290741312) (lf 1826967) (lf 1826967)) (node (lf 13724904574675183108148) (lf 1098966279941685268) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 7969714099905612644488) (lf 107213927055404) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 139100905971885) (lf 9297933719155262193694) (lf 139100905971885) (lf 139100905971885)) (node (lf 1827023) (lf 116009483042852) (lf 1827023) (lf 1827023)) (node (lf 2089087) (lf 1062940782262845478) (lf 2089087) (lf 2089087))) (node (node (lf 8412490009117514285188) (lf 139651063988300) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13893165191) (lf 139649252048936) (lf 13893165191) (lf 13893165191)) (node (lf 16040911015) (lf 738665109437841416) (lf 16040911015) (lf 16040911015)) (node (lf 3326245) (lf 846770199440212004) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1597575) (lf 3408193) (lf 11006312484) (lf 1597575)) (node (lf 57727649128485) (lf 83567984214040) (lf 57727649128485) (lf 57727649128485)) (node (lf 128107132035209) (lf 7600869300864496861228) (lf 128107132035209) (lf 128107132035209)) (node (lf 16175145129) (lf 12617580552) (lf 16175145129) (lf 16175145129))) (node (node (lf 2885804043) (lf 3285391) (lf 12617908272) (lf 2885804043)) (node (lf 8707709976289488486540) (lf 9298086838244058185752) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 123159329751240) (lf 116561118134336) (lf 123159329751240) (lf 123159329751240)) (node (lf 9372026984762366017742) (lf 1098955282677432332) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 46732801155093) (lf 109962102112284) (lf 130855843250256) (lf 46732801155093)) (node (lf 31339638464533) (lf 954868679756480540) (lf 31339638464533) (lf 31339638464533)) (node (lf 14564270233) (lf 8855446071655795523656) (lf 14564270233) (lf 14564270233)) (node (lf 1040503) (lf 8781442893991406600212) (lf 1040503) (lf 1040503))) (node (node (lf 10551960982613777399830) (lf 13422362691) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 175926223028280) (lf 7379562407478526738462) (lf 175926223028280) (lf 175926223028280)) (node (lf 1892581) (lf 116012436029496) (lf 1892581) (lf 1892581)) (node (lf 3318163) (lf 1098975076840013872) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630683653) (lf 3424585) (lf 96768163708966) (lf 4630683653)) (node (lf 128104447385737) (lf 6641584554839210524696) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535388872717) (lf 927836086473424940) (lf 44535388872717) (lf 44535388872717)) (node (lf 16846250155) (lf 846758103201513484) (lf 16846250155) (lf 16846250155))) (node (node (lf 42333143932933) (lf 3375485) (lf 1098976173398360114) (lf 42333143932933)) (node (lf 12819193999) (lf 864777994168942620) (lf 12819193999) (lf 12819193999)) (node (lf 102762974726248130400632852) (lf 16912449612) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13577312604388730732592) (lf 129751768203276) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 954862087049461892) (lf 810737553727979550) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1098981675319574692) (lf 139646433067036) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 2056413) (lf 8855446078252865290324) (lf 2056413) (lf 2056413)) (node (lf 8523833459) (lf 12617678868) (lf 8523833459) (lf 8523833459))) (node (node (lf 105563922088088) (lf 17046683683) (lf 105563922088088) (lf 105563922088088)) (node (lf 1614019) (lf 1134993975838081054) (lf 1614019) (lf 1614019)) (node (lf 7315726437) (lf 630578718380752904) (lf 7315726437) (lf 7315726437)) (node (lf 3490065) (lf 1310776) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2617434119) (lf 3539285) (lf 9002812842170206535722) (lf 2617434119)) (node (lf 26941055131685) (lf 98966247473176) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912858267791) (lf 12080218164) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104396091621) (lf 1062937482385784844) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10671480967) (lf 878288798956634136) (lf 13959299128) (lf 10671480967)) (node (lf 62126769446957) (lf 1008898681950502940) (lf 62126769446957) (lf 62126769446957)) (node (lf 581655) (lf 139654889193596) (lf 581655) (lf 581655)) (node (lf 111830139851395719213236274) (lf 7674728318260832927758) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10330428896601853558792) (lf 1080953531370700830) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3825639465) (lf 7084306415907579953182) (lf 3825639465) (lf 3825639465)) (node (lf 6241820701) (lf 14161117196) (lf 6241820701) (lf 6241820701)) (node (lf 139105067245757) (lf 936838893184614436) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 88255274378863047984037892) (lf 1144019869408149568) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1026937276495052932) (lf 94569274638376) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16443547845) (lf 747685508200841224) (lf 16443547845) (lf 16443547845)) (node (lf 3522845) (lf 1099008062188847212) (lf 3522845) (lf 3522845)))) (node (node (node (lf 40134926082057) (lf 3162467) (lf 8781451916583824146480) (lf 40134926082057)) (node (lf 130303739125925) (lf 7379562404179991855128) (lf 130303739125925) (lf 130303739125925)) (node (lf 6510223439) (lf 927840484519936052) (lf 6510223439) (lf 6510223439)) (node (lf 13503584176538450182222) (lf 846770197829599244) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1225023082331226124) (lf 1134996726496591896) (lf 1099008064067895404) (lf 1225023082331226124)) (node (lf 132504104607913) (lf 98961147199516) (lf 132504104607913) (lf 132504104607913)) (node (lf 9076798002143725928598) (lf 9298113881832055013440) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16443662549) (lf 738671706507608084) (lf 16443662549) (lf 16443662549))) (node (node (lf 972865490711117960) (lf 1080971124496269356) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 138551150149804) (lf 7379508364282998194206) (lf 138551150149804) (lf 138551150149804)) (node (lf 12986944728738600517712) (lf 1062972118612672548) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14093884494345342271550) (lf 801734202898137130) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 11342766215) (lf 1144030866671910996) (lf 11342766215) (lf 11342766215)) (node (lf 40136939708425) (lf 7822284270745919422504) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908841) (lf 747672308692598792) (lf 1908841) (lf 1908841)) (node (lf 3309863) (lf 792723698129174564) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 90117) (lf 3326251) (lf 9002803831672416895012) (lf 90117)) (node (lf 31338833174565) (lf 1135039060579942512) (lf 31338833174565) (lf 31338833174565)) (node (lf 99135164195684672269221896) (lf 900812289551695912) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 13282128667113555558440) (lf 792708304966385672) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 92919001325701) (lf 3211625) (lf 936845484885475376) (lf 92919001325701)) (node (lf 97318390243469) (lf 8855301930079440338968) (lf 97318390243469) (lf 97318390243469)) (node (lf 62128917192781) (lf 8855364995867386429492) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194343) (lf 846773496364531724) (lf 16175194343) (lf 16175194343))) (node (node (lf 10134659219) (lf 92369915805724) (lf 114361960628286) (lf 10134659219)) (node (lf 133052988022946) (lf 13422362652) (lf 133052988022946) (lf 133052988022946)) (node (lf 6510288969) (lf 9298239982621621616704) (lf 6510288969) (lf 6510288969)) (node (lf 16980549813) (lf 6494019607249497178132) (lf 16980549813) (lf 16980549813))) (node (node (lf 10671579283) (lf 13087703092) (lf 10671579283) (lf 10671579283)) (node (lf 69823350956063) (lf 8855247890182446678046) (lf 69823350956063) (lf 69823350956063)) (node (lf 123709890896033) (lf 14161362986) (lf 123709890896033) (lf 123709890896033)) (node (lf 1148555360443547838) (lf 1062942981286101034) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 1597587) (lf 3547567) (lf 104464611000356) (lf 1597587)) (node (lf 57728186064937) (lf 6198817661073102192664) (lf 57728186064937) (lf 57728186064937)) (node (lf 8560262142083443769480) (lf 109962706092076) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449976939) (lf 127552476479496) (lf 7449976939) (lf 7449976939))) (node (node (lf 10403045515) (lf 3482023) (lf 8781587024572645507120) (lf 10403045515)) (node (lf 11879669903) (lf 9371900836136794882072) (lf 11879669903) (lf 11879669903)) (node (lf 696403) (lf 13422395464) (lf 696403) (lf 696403)) (node (lf 62129856913489) (lf 1062952875548573708) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 83418980840614172431630340) (lf 116561319460892) (lf 134156257230956) (lf 83418980840614172431630340)) (node (lf 103915996995749) (lf 109956263641116) (lf 103915996995749) (lf 103915996995749)) (node (lf 761883) (lf 1135020364117164108) (lf 761883) (lf 761883)) (node (lf 17114783987) (lf 9002812830075578630164) (lf 17114783987) (lf 17114783987))) (node (node (lf 105014166282391) (lf 13826023502) (lf 105014166282391) (lf 105014166282391)) (node (lf 106115691421857) (lf 8855301933377975222302) (lf 106115691421857) (lf 106115691421857)) (node (lf 1925351) (lf 129756533588076) (lf 1925351) (lf 1925351)) (node (lf 3211529) (lf 936846589766008882) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221568645) (lf 3490125) (lf 12617826342) (lf 13221568645)) (node (lf 1044931881915957384) (lf 8264898033328603856920) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 100344827885064449117683724) (lf 7822347323339725979692) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68726792478797) (lf 738678309214519308) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 94567463469188) (lf 3506557) (lf 114361155321906) (lf 94567463469188)) (node (lf 16040386703) (lf 1008893184392282140) (lf 16040386703) (lf 16040386703)) (node (lf 9003002018649834406084) (lf 138552290541646) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192074417) (lf 765699907113009166) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 188435) (lf 13087522846) (lf 188435) (lf 188435)) (node (lf 3825623079) (lf 1080980466318344220) (lf 3825623079) (lf 3825623079)) (node (lf 2056395) (lf 9298240000213807661152) (lf 2056395) (lf 2056395)) (node (lf 17114816755) (lf 8781713109969049321492) (lf 17114816755) (lf 17114816755))) (node (node (lf 123158188531864) (lf 105558217064483) (lf 123158188531864) (lf 123158188531864)) (node (lf 55531042054213) (lf 9371873817837565493278) (lf 55531042054213) (lf 55531042054213)) (node (lf 7315693637) (lf 720654014831771656) (lf 7315693637) (lf 7315693637)) (node (lf 3375385) (lf 1044939577892864062) (lf 3375385) (lf 3375385)))) (node (node (node (lf 10134610055) (lf 3539287) (lf 936852087995236394) (lf 10134610055)) (node (lf 59926403964941) (lf 9297969744653746339864) (lf 59926403964941) (lf 59926403964941)) (node (lf 8781650092566125265038) (lf 138550545711156) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9298240007368016167084) (lf 6493992581253686394892) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 3288457229) (lf 13087473688) (lf 1099008059235991608) (lf 3288457229)) (node (lf 7583834161) (lf 11543085084) (lf 7583834161) (lf 7583834161)) (node (lf 2023641) (lf 9298059838636526469184) (lf 2023641) (lf 2023641)) (node (lf 68727329415253) (lf 792721505279934484) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10330573028832560971784) (lf 878300894658461736) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 35737953542185) (lf 6641602572536254922782) (lf 35737953542185) (lf 35737953542185)) (node (lf 16980386013) (lf 122609506451536) (lf 16980386013) (lf 16980386013)) (node (lf 139104127525053) (lf 11007164452) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 125905692598437) (lf 1135017070347386952) (lf 125905692598437) (lf 125905692598437)) (node (lf 6912860231) (lf 109962437656616) (lf 6912860231) (lf 6912860231)) (node (lf 7449927719) (lf 882793497022201864) (lf 7449927719) (lf 7449927719)) (node (lf 3490079) (lf 747687701855387684) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1138821) (lf 3162419) (lf 9002812838871671652388) (lf 1138821)) (node (lf 26940786663433) (lf 711652306021744664) (lf 26940786663433) (lf 26940786663433)) (node (lf 128107132035271) (lf 1008898681950797864) (lf 128107132035271) (lf 128107132035271)) (node (lf 132506789404841) (lf 801715504221143048) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 900803497552822404) (lf 3178861) (lf 1098975073886732336) (lf 900803497552822404)) (node (lf 130304007577741) (lf 9298059816646293913624) (lf 130304007577741) (lf 130304007577741)) (node (lf 6510223433) (lf 9298167918430513791028) (lf 6510223433) (lf 6510223433)) (node (lf 140203773485263) (lf 96766418878476) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 12013756563) (lf 107214463729692) (lf 114362363281476) (lf 12013756563)) (node (lf 1482805) (lf 15033171996) (lf 1482805) (lf 1482805)) (node (lf 14564368585) (lf 1008916274136842312) (lf 14564368585) (lf 14564368585)) (node (lf 139104664461525) (lf 9002776801278559600660) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10478164980977407000588) (lf 1008913530995081268) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 140200686117023) (lf 109961766567966) (lf 140200686117023) (lf 140200686117023)) (node (lf 1013431976714764448) (lf 14161412144) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3162371) (lf 96767761121328) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409359877) (lf 3260741) (lf 129753378816036) (lf 1409359877)) (node (lf 92919941079177) (lf 7084261376612771282968) (lf 92919941079177) (lf 92919941079177)) (node (lf 5167996939) (lf 123156845821996) (lf 5167996939) (lf 5167996939)) (node (lf 16040960235) (lf 78074720927756) (lf 16040960235) (lf 16040960235))) (node (node (lf 1155085) (lf 3195253) (lf 127555160834096) (lf 1155085)) (node (lf 16040468647) (lf 9298239960631389061144) (lf 16040468647) (lf 16040468647)) (node (lf 1990867) (lf 131954818023496) (lf 1990867) (lf 1990867)) (node (lf 62129722695729) (lf 104463000387596) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 99516071190661) (lf 131954482479132) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702322573477) (lf 1135017065582231580) (lf 134702322573477) (lf 134702322573477)) (node (lf 1007691) (lf 1135039055815114828) (lf 1007691) (lf 1007691)) (node (lf 16510779624) (lf 1062930883168108564) (lf 16510779624) (lf 16510779624))) (node (node (lf 8191210140627843104910) (lf 15033983072) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 106115624304816) (lf 7822320294045380313118) (lf 106115624304816) (lf 106115624304816)) (node (lf 1990891) (lf 1827004) (lf 1990891) (lf 1990891)) (node (lf 3244301) (lf 11946688562) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074183301) (lf 3457359) (lf 6567833617236861780010) (lf 11074183301)) (node (lf 10994736873683535806474) (lf 774702703892070424) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1695823) (lf 8855392013067104190508) (lf 1695823) (lf 1695823)) (node (lf 68726792429645) (lf 801728703997820940) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1171471) (lf 3408255) (lf 9003074055346641010738) (lf 1171471)) (node (lf 1071961176731369614) (lf 810740295393411100) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 9003002017000365523092) (lf 138552693194836) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507057660081) (lf 6494001589552452780046) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10671562903) (lf 900827138461597726) (lf 10671562903) (lf 10671562903)) (node (lf 7986470969) (lf 1135030259721961500) (lf 7986470969) (lf 7986470969)) (node (lf 1810525) (lf 630578720192692232) (lf 1810525) (lf 1810525)) (node (lf 14020088513050675347548) (lf 747687708834709540) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 417827) (lf 927847087293972544) (lf 417827) (lf 417827)) (node (lf 97926681115943859833552900) (lf 9371900839435329765406) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906709733) (lf 720657313366704136) (lf 15906709733) (lf 15906709733)) (node (lf 3490073) (lf 1062957274937262148) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1122313) (lf 3375457) (lf 114360618450986) (lf 1122313)) (node (lf 59926403915789) (lf 10201169944) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750412365) (lf 7822284277342989189172) (lf 53331750412365) (lf 53331750412365)) (node (lf 1135039063399366828) (lf 8707601870102859120652) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 5436219407) (lf 900827138058944536) (lf 936853188714823742) (lf 5436219407)) (node (lf 16174686381) (lf 954857684640038940) (lf 16174686381) (lf 16174686381)) (node (lf 1728663) (lf 1144019866924712000) (lf 1728663) (lf 1728663)) (node (lf 68727329300533) (lf 882793497827508244) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 119307817394325) (lf 810742501865848876) (lf 119307817394325) (lf 119307817394325)) (node (lf 106115557138605) (lf 7600833264370896437278) (lf 106115557138605) (lf 106115557138605)) (node (lf 1040479) (lf 1004399484933111844) (lf 1040479) (lf 1040479)) (node (lf 1139548160517701820) (lf 91270202982438) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 125906229502117) (lf 131952334995532) (lf 125906229502117) (lf 125906229502117)) (node (lf 15503794375) (lf 123156577386536) (lf 15503794375) (lf 15503794375)) (node (lf 15638257863) (lf 10738532360) (lf 15638257863) (lf 15638257863)) (node (lf 3227941) (lf 6494019616045590200356) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1138823) (lf 3424567) (lf 1044925280483213348) (lf 1138823)) (node (lf 57727112241161) (lf 10200776728) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912455598217) (lf 9372080988917983051816) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638241481) (lf 9127264264) (lf 15638241481) (lf 15638241481))) (node (node (lf 1138699) (lf 3342701) (lf 936852088397889584) (lf 1138699)) (node (lf 6936768500368374268044) (lf 1080947480969445400) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 132505178595529) (lf 109964048269376) (lf 132505178595529) (lf 132505178595529)) (node (lf 17114718439) (lf 97865930522636) (lf 17114718439) (lf 17114718439))) (node (node (lf 46731190509587) (lf 1597468) (lf 127557308317776) (lf 46731190509587)) (node (lf 29140480991253) (lf 900825483422728220) (lf 29140480991253) (lf 29140480991253)) (node (lf 1843417) (lf 8855365006862502707272) (lf 1843417) (lf 1843417)) (node (lf 2023543) (lf 846773496901402644) (lf 2023543) (lf 2023543))) (node (node (lf 1279072873654419468) (lf 12885450816) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 35738356228145) (lf 131951999451166) (lf 35738356228145) (lf 35738356228145)) (node (lf 876647) (lf 1098994319501459506) (lf 876647) (lf 876647)) (node (lf 3252619) (lf 1044931881311469616) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483134469) (lf 3342663) (lf 7010555472807673069606) (lf 2483134469)) (node (lf 128104447402121) (lf 8855148807692109463576) (lf 128104447402121) (lf 128104447402121)) (node (lf 15772246155) (lf 900814488574951468) (lf 15772246155) (lf 15772246155)) (node (lf 16846282987) (lf 6493920523659648335884) (lf 16846282987) (lf 16846282987))) (node (node (lf 3020136461) (lf 3449251) (lf 134152230699056) (lf 3020136461)) (node (lf 12819194023) (lf 774706000279355420) (lf 12819194023) (lf 12819194023)) (node (lf 64327135043605) (lf 14227767372) (lf 64327135043605) (lf 64327135043605)) (node (lf 111225344864161882050265136) (lf 114358605185036) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 810731505810817156) (lf 774708756708950046) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702859460757) (lf 123151745384476) (lf 134702859460757) (lf 134702859460757)) (node (lf 1827037) (lf 8855446074954330406990) (lf 1827037) (lf 1827037)) (node (lf 16376463576) (lf 936852086518841364) (lf 16376463576) (lf 16376463576))) (node (node (lf 123705863954585) (lf 16912769148) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115489988768) (lf 927828389892030494) (lf 106115489988768) (lf 106115489988768)) (node (lf 1597603) (lf 5460866824533992112136) (lf 1597603) (lf 1597603)) (node (lf 3408145) (lf 127554087092280) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1006706695) (lf 3424597) (lf 96768432144426) (lf 1006706695)) (node (lf 129204227498123) (lf 8855211858086892765208) (lf 129204227498123) (lf 129204227498123)) (node (lf 100949364644900102929465358) (lf 9372080991117006307372) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104396091627) (lf 882793497290637324) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10671480971) (lf 3539327) (lf 114361826410552) (lf 10671480971)) (node (lf 3288703017) (lf 92364077334556) (lf 3288703017) (lf 3288703017)) (node (lf 680007) (lf 139653010145376) (lf 680007) (lf 680007)) (node (lf 1085498367650955440) (lf 96766553096206) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 711652314142883974) (lf 954870333990141982) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11437512781245633052694) (lf 1144052852273938460) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 6510321693) (lf 950349690724188172) (lf 6510321693) (lf 6510321693)) (node (lf 14020088513050675347548) (lf 90170691354660) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1466531) (lf 1080971125838446656) (lf 1466531) (lf 1466531)) (node (lf 954873085387358340) (lf 9298239963929923944478) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16443613413) (lf 8559955857719852957704) (lf 16443613413) (lf 16443613413)) (node (lf 3440925) (lf 1099005863165591656) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2751668233) (lf 3490145) (lf 7010564485504485965872) (lf 2751668233)) (node (lf 130304007577771) (lf 131951596797976) (lf 130304007577771) (lf 130304007577771)) (node (lf 62127843434569) (lf 9371810779537410097204) (lf 62127843434569) (lf 62127843434569)) (node (lf 69826438324303) (lf 6494019602851450667020) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 5436219401) (lf 1008895936929988632) (lf 13154877508) (lf 5436219401)) (node (lf 106114751766697) (lf 12080021532) (lf 106114751766697) (lf 106114751766697)) (node (lf 2023623) (lf 9371873836529263165504) (lf 2023623) (lf 2023623)) (node (lf 112434676543674628493180980) (lf 10738630676) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 972865490711134356) (lf 954857689941966892) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 105565801316524) (lf 9371720695450234617886) (lf 105565801316524) (lf 105565801316524)) (node (lf 2089183) (lf 122606552809508) (lf 2089183) (lf 2089183)) (node (lf 14093884496544902529118) (lf 1098969579281874982) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 8412526037914533249156) (lf 1008922875703066708) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486430125394151096454) (lf 7379562412976084877352) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577781927) (lf 8560027915313891016712) (lf 16577781927) (lf 16577781927)) (node (lf 3162407) (lf 8707628904894762926116) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204363) (lf 3440961) (lf 855787294299766820) (lf 1204363)) (node (lf 31338833158153) (lf 927825091356753944) (lf 31338833158153) (lf 31338833158153)) (node (lf 8560262142083443769540) (lf 8264952087519248678956) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132506789159081) (lf 104462731952136) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 9597722763) (lf 3342703) (lf 104465416306736) (lf 9597722763)) (node (lf 8707709974640019669132) (lf 9371873814539030609944) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 131955422773448) (lf 123158187999296) (lf 131955422773448) (lf 131955422773448)) (node (lf 1974385) (lf 9395699724) (lf 1974385) (lf 1974385))) (node (node (lf 46731190509573) (lf 109964249595932) (lf 8781713156148537688168) (lf 46731190509573)) (node (lf 64325255864357) (lf 1008911876090232860) (lf 64325255864357) (lf 64325255864357)) (node (lf 1777817) (lf 9372026963314640552008) (lf 1777817) (lf 1777817)) (node (lf 974951) (lf 96766955749396) (lf 974951) (lf 974951))) (node (node (lf 10551960982613777399822) (lf 13423370312) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 175926223028272) (lf 864777994974527518) (lf 175926223028272) (lf 175926223028272)) (node (lf 1925349) (lf 129757338239032) (lf 1925349) (lf 1925349)) (node (lf 3326211) (lf 11812470832) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630814725) (lf 3457353) (lf 936839987327336486) (lf 4630814725)) (node (lf 128104984289417) (lf 92369177608216) (lf 128104984289417) (lf 128104984289417)) (node (lf 59928820162573) (lf 954857684640301100) (lf 59928820162573) (lf 59928820162573)) (node (lf 15772246187) (lf 7231790286609372577804) (lf 15772246187) (lf 15772246187))) (node (node (lf 42334217805837) (lf 3391869) (lf 11945836594) (lf 42334217805837)) (node (lf 16040583339) (lf 900806791724777500) (lf 16040583339) (lf 16040583339)) (node (lf 134704738771141) (lf 17046683724) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507192107241) (lf 130851279847436) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 954862087250813060) (lf 878300893987373086) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1098981675319574676) (lf 954876376337989660) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1810587) (lf 9298167936022699835476) (lf 1810587) (lf 1810587)) (node (lf 8523833451) (lf 104463537258516) (lf 8523833451) (lf 8523833451))) (node (node (lf 123156108132504) (lf 17046986878) (lf 123156108132504) (lf 123156108132504)) (node (lf 1630403) (lf 1144001175227039774) (lf 1630403) (lf 1630403)) (node (lf 7852597349) (lf 846753704886501384) (lf 7852597349) (lf 7852597349)) (node (lf 3522833) (lf 104466222415934) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4765048839) (lf 3359063) (lf 97867943788586) (lf 4765048839)) (node (lf 26941055131661) (lf 7379508360984463310872) (lf 26941055131661) (lf 26941055131661)) (node (lf 131405666967695) (lf 113261777895476) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507057823917) (lf 1071944681640542220) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 113810124955783) (lf 756694357796782104) (lf 1062977062656868408) (lf 113810124955783)) (node (lf 7583703085) (lf 1080956277062172700) (lf 7583703085) (lf 7583703085)) (node (lf 974871) (lf 900825483691229248) (lf 974871) (lf 974871)) (node (lf 16443662515) (lf 114358739402766) (lf 16443662515) (lf 16443662515))) (node (node (lf 10330573011789929414664) (lf 1080971123556745246) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 3825639449) (lf 7822176178857304195102) (lf 3825639449) (lf 3825639449)) (node (lf 8389369933) (lf 116009483894820) (lf 8389369933) (lf 8389369933)) (node (lf 139105067180221) (lf 1044925284241702948) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 88255274414891845003001860) (lf 1144021520621748288) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630279) (lf 98967321215016) (lf 1630279) (lf 1630279)) (node (lf 16443547813) (lf 765699906710355976) (lf 16443547813) (lf 16443547813)) (node (lf 3359007) (lf 15839002732) (lf 3359007) (lf 3359007)))) (node (node (node (lf 79791760605869319544422404) (lf 3195235) (lf 9002812845468741419056) (lf 79791760605869319544422404)) (node (lf 103915460059277) (lf 864774696439644184) (lf 103915460059277) (lf 103915460059277)) (node (lf 7583965263) (lf 954862082686812212) (lf 7583965263) (lf 7583965263)) (node (lf 140203907735787) (lf 8707628891700623392780) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1225023082331226120) (lf 1135014318682636312) (lf 15839232108) (lf 1225023082331226120)) (node (lf 1080969475564863656) (lf 927840484519739420) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1777753) (lf 9371900858127027437632) (lf 1777753) (lf 1777753)) (node (lf 16443662517) (lf 9002749779680795328532) (lf 16443662517) (lf 16443662517))) (node (node (lf 1269787) (lf 1135014320024813612) (lf 1269787) (lf 1269787)) (node (lf 1135012671898681516) (lf 810734799445983262) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 12986944728738600517712) (lf 1098994318561935396) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 115457101795695841518534718) (lf 93469226237994) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 15503532199) (lf 1135030262339436640) (lf 15503532199) (lf 15503532199)) (node (lf 57729796874309) (lf 8265006128515753967656) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129453998121) (lf 846767998537875464) (lf 62129453998121) (lf 62129453998121)) (node (lf 3326247) (lf 846773497975144484) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 90119) (lf 3178801) (lf 96768029491236) (lf 90119)) (node (lf 22542605918217) (lf 1144046257687216240) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135754527527676485877768) (lf 7822320299542938452008) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 13282160193960348811304) (lf 846773496096096264) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 110511187370117) (lf 3228009) (lf 1044931877552980016) (lf 110511187370117)) (node (lf 130304007577765) (lf 9371810764144247308312) (lf 130304007577765) (lf 130304007577765)) (node (lf 6510223437) (lf 8265096207105371308084) (lf 6510223437) (lf 6510223437)) (node (lf 140203907735759) (lf 7010555458514021908492) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10403094675) (lf 107213658325020) (lf 129755123646526) (lf 10403094675)) (node (lf 1089970077883973778) (lf 622620) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 6510288921) (lf 9372026958916594040896) (lf 6510288921) (lf 6510288921)) (node (lf 16443547861) (lf 6567806583544469602324) (lf 16443547861) (lf 16443547861))) (node (node (lf 10671579275) (lf 878307492533633076) (lf 10671579275) (lf 10671579275)) (node (lf 8523341855) (lf 9297969747952281223198) (lf 8523341855) (lf 8523341855)) (node (lf 123709622460577) (lf 1004400585250062384) (lf 123709622460577) (lf 123709622460577)) (node (lf 1148555359906676926) (lf 1098971778305130538) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 7158066364012550996100) (lf 3178821) (lf 114360215797796) (lf 7158066364012550996100)) (node (lf 57727649128457) (lf 6346391613663047041048) (lf 57727649128457) (lf 57727649128457)) (node (lf 8560262142083443753096) (lf 11543347244) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7315742763) (lf 6493893502061884063756) (lf 7315742763) (lf 7315742763))) (node (node (lf 11476787339) (lf 3506545) (lf 114361021104176) (lf 11476787339)) (node (lf 16040468651) (lf 8855446045267516456984) (lf 16040468651) (lf 16040468651)) (node (lf 942163) (lf 113263120072776) (lf 942163) (lf 942163)) (node (lf 62129856913457) (lf 1098981672567603212) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 83418980840616371454885892) (lf 123156241842204) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 103915996995733) (lf 927851479636181020) (lf 103915996995733) (lf 103915996995733)) (node (lf 680011) (lf 1144027563506122828) (lf 680011) (lf 680011)) (node (lf 17114783975) (lf 97866467393556) (lf 17114783975) (lf 17114783975))) (node (node (lf 105014166282383) (lf 14228414548) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115691323553) (lf 9298023791147809767454) (lf 106115691323553) (lf 106115691323553)) (node (lf 1990887) (lf 1540179) (lf 1990887) (lf 1990887)) (node (lf 3293449) (lf 1044932980823097394) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10000375941) (lf 3359055) (lf 104464745218086) (lf 10000375941)) (node (lf 1044931881915941000) (lf 9371702677753190219800) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 100344827939109294114947084) (lf 8855364991469339918380) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68727060930637) (lf 747685508469276684) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 11543879818) (lf 3539325) (lf 8707908135768241799218) (lf 11543879818)) (node (lf 16040583311) (lf 1080950779503951900) (lf 16040583311) (lf 16040583311)) (node (lf 8117540287063797563540) (lf 139651802185806) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507191877809) (lf 792721504877281294) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 253975) (lf 864780749256523806) (lf 253975) (lf 253975)) (node (lf 3825623063) (lf 1135023662652096540) (lf 3825623063) (lf 3825623063)) (node (lf 1663131) (lf 9372026976508780085344) (lf 1663131) (lf 1663131)) (node (lf 17114816747) (lf 9003074038853966594068) (lf 17114816747) (lf 17114816747))) (node (node (lf 303139) (lf 105564055633984) (lf 303139) (lf 303139)) (node (lf 46734412128261) (lf 8265096195010743402526) (lf 46734412128261) (lf 46734412128261)) (node (lf 7315693605) (lf 6493893499862860808200) (lf 7315693605) (lf 7315693605)) (node (lf 3408153) (lf 1098982773421408318) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13355835527) (lf 3359067) (lf 1062952877561839658) (lf 13355835527)) (node (lf 26941055082509) (lf 9371756720948718764056) (lf 26941055082509) (lf 26941055082509)) (node (lf 8781650092016033906830) (lf 139650057355316) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1080994218402152620) (lf 6567779557548658819084) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 5435940877) (lf 864780748853870616) (lf 15838576696) (lf 5435940877)) (node (lf 11216124835161333661736) (lf 900814488306286620) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1777815) (lf 9371846814931498893376) (lf 1777815) (lf 1777815)) (node (lf 68727329415221) (lf 801728704534691860) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 88520954929301) (lf 11275624488) (lf 88520954929301) (lf 88520954929301)) (node (lf 35737953542169) (lf 94568603549726) (lf 35737953542169) (lf 35737953542169)) (node (lf 16980353237) (lf 129757338665068) (lf 16980353237) (lf 16980353237)) (node (lf 1139548161054703836) (lf 765703206855852070) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 99517145063557) (lf 1144024267454660680) (lf 99517145063557) (lf 99517145063557)) (node (lf 5302181895) (lf 11274911784) (lf 5302181895) (lf 5302181895)) (node (lf 6912794663) (lf 1044923083607834632) (lf 6912794663) (lf 6912794663)) (node (lf 3522847) (lf 7674593222366639472676) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1204357) (lf 3195187) (lf 97867541135396) (lf 1204357)) (node (lf 57727649128487) (lf 756688302966538264) (lf 57727649128487) (lf 57727649128487)) (node (lf 114912455614601) (lf 1134999473396219944) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257865) (lf 7010564463514253410312) (lf 15638257865) (lf 15638257865))) (node (node (lf 900812293645844612) (lf 3195245) (lf 11811618864) (lf 900812293645844612)) (node (lf 103915460010125) (lf 9371846792941266337816) (lf 103915460010125) (lf 103915460010125)) (node (lf 7583965257) (lf 9371954894725486215220) (lf 7583965257) (lf 7583965257)) (node (lf 17114718443) (lf 801717703244398604) (lf 17114718443) (lf 17114718443))) (node (node (lf 7748434236364146507923) (lf 286748) (lf 129755526299716) (lf 7748434236364146507923)) (node (lf 31339638579237) (lf 16107044892) (lf 31339638579237) (lf 31339638579237)) (node (lf 1777877) (lf 1080973869248512072) (lf 1777877) (lf 1777877)) (node (lf 139104664330421) (lf 93468420816916) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1279072873654468628) (lf 1144021519816441908) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 17114325151) (lf 10603823134) (lf 17114325151) (lf 17114325151)) (node (lf 1013431976714698912) (lf 14966718512) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3187075) (lf 103365905481776) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483101701) (lf 3293509) (lf 134151425392676) (lf 2483101701)) (node (lf 128104447402149) (lf 711652309108768792) (lf 128104447402149) (lf 128104447402149)) (node (lf 5302214667) (lf 131952938975276) (lf 5302214667) (lf 5302214667)) (node (lf 16846266603) (lf 720657313635139596) (lf 16846266603) (lf 16846266603))) (node (node (lf 1946263563) (lf 3277173) (lf 8781713125362212110384) (lf 1946263563)) (node (lf 12819243151) (lf 9372026936926361485336) (lf 12819243151) (lf 12819243151)) (node (lf 1728659) (lf 138551887888456) (lf 1728659) (lf 1728659)) (node (lf 62129722499121) (lf 7674728317161321299980) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 117108257235077) (lf 138549404860444) (lf 117108257235077) (lf 117108257235077)) (node (lf 134702322573461) (lf 1144024264971190300) (lf 134702322573461) (lf 134702322573461)) (node (lf 614427) (lf 1144046255204073548) (lf 614427) (lf 614427)) (node (lf 16510779608) (lf 1098959680723943444) (lf 16510779608) (lf 16510779608))) (node (node (lf 8191210140627843072142) (lf 16107462768) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115624304800) (lf 8855337962174994251806) (lf 106115624304800) (lf 106115624304800)) (node (lf 1925315) (lf 950373883335802942) (lf 1925315) (lf 1925315)) (node (lf 3211535) (lf 12617777208) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13221666949) (lf 3539279) (lf 792726996664057898) (lf 13221666949)) (node (lf 10994736873683535806474) (lf 7600833261072361553944) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 61028331806735) (lf 9371900847131911159852) (lf 61028331806735) (lf 61028331806735)) (node (lf 68726792233005) (lf 87970325921804) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5301723147) (lf 3441023) (lf 129754318340146) (lf 5301723147)) (node (lf 1071961176731336846) (lf 11274616860) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 729159) (lf 139652204838996) (lf 729159) (lf 729159)) (node (lf 132506789224625) (lf 6567833601843698991118) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10268893319) (lf 107212987531294) (lf 10268893319) (lf 10268893319)) (node (lf 7986421799) (lf 1144037459110920220) (lf 7986421799) (lf 7986421799)) (node (lf 6510321749) (lf 14161084424) (lf 6510321749) (lf 6510321749)) (node (lf 1711436586065756268) (lf 765702107344224292) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1351843) (lf 954868685058244672) (lf 1351843) (lf 1351843)) (node (lf 125908377215173) (lf 8855446048566051340318) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443580645) (lf 666607515399782408) (lf 16443580645) (lf 16443580645)) (node (lf 3522841) (lf 13154648132) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1677795335) (lf 3408225) (lf 129753781469226) (lf 1677795335)) (node (lf 97318390292645) (lf 113259898847256) (lf 97318390292645) (lf 97318390292645)) (node (lf 62127843434573) (lf 8265006135112823734324) (lf 62127843434573) (lf 62127843434573)) (node (lf 1957999) (lf 9002749775282748817420) (lf 1957999) (lf 1957999))) (node (node (lf 3288440841) (lf 107212584878104) (lf 1062953978281427006) (lf 3288440841)) (node (lf 12953460905) (lf 1080958476085461020) (lf 12953460905) (lf 12953460905)) (node (lf 1827015) (lf 7822347334334842257472) (lf 1827015) (lf 1827015)) (node (lf 68727329169461) (lf 1044923084413141012) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 119307817394313) (lf 11544059948) (lf 119307817394313) (lf 119307817394313)) (node (lf 139101174472885) (lf 7822194193255813709854) (lf 139101174472885) (lf 139101174472885)) (node (lf 778271) (lf 950357388916310052) (lf 778271) (lf 778271)) (node (lf 9335178535360133824700) (lf 103365234393126) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 6641602578041397330052) (lf 131954482479180) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13490512007) (lf 131952670539816) (lf 13490512007) (lf 13490512007)) (node (lf 15638257831) (lf 6125057697579801018376) (lf 15638257831) (lf 15638257831)) (node (lf 3260709) (lf 6567806592340562624548) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 1062939679261130788) (lf 1204359)) (node (lf 31339370061861) (lf 864774695634042904) (lf 31339370061861) (lf 31339370061861)) (node (lf 128107668906181) (lf 98967589650476) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638241449) (lf 936852085713534984) (lf 15638241449) (lf 15638241449))) (node (node (lf 1006739467) (lf 3162479) (lf 1062952877964492848) (lf 1006739467)) (node (lf 8707709976289488486564) (lf 1134990677303197720) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 132506252353743) (lf 12885524544) (lf 132506252353743) (lf 132506252353743)) (node (lf 16040911055) (lf 103363488710668) (lf 16040911055) (lf 16040911055))) (node (node (lf 29139004497941) (lf 105564055535644) (lf 8781713142954398154832) (lf 29139004497941)) (node (lf 64324987412517) (lf 105558217064476) (lf 64324987412517) (lf 64324987412517)) (node (lf 15101272217) (lf 9371873840927309676616) (lf 15101272217) (lf 15101272217)) (node (lf 8523800691) (lf 8560081965106489327636) (lf 8523800691) (lf 8523800691))) (node (node (lf 1302559) (lf 13087801408) (lf 1302559) (lf 1302559)) (node (lf 1441187619047669808) (lf 138549069316126) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 942183) (lf 1099000916571226162) (lf 942183) (lf 942183)) (node (lf 3285391) (lf 1062946279820984368) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630618117) (lf 3375433) (lf 7674638259462424887334) (lf 4630618117)) (node (lf 97318121808009) (lf 9297870665461944008728) (lf 97318121808009) (lf 97318121808009)) (node (lf 44535388921869) (lf 7822320301741961707564) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040943819) (lf 6567707499954620760076) (lf 16040943819) (lf 16040943819))) (node (node (lf 5167620109) (lf 3187075) (lf 103366038847538) (lf 5167620109)) (node (lf 11476983951) (lf 810734797835190300) (lf 11476983951) (lf 11476983951)) (node (lf 102762974726248130400632900) (lf 15033172044) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13577312605488510795824) (lf 127552744914956) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 954846693886673028) (lf 878296495940796446) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 134702322458773) (lf 131948912148508) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810643) (lf 9372026966613175435342) (lf 1810643) (lf 1810643)) (node (lf 2056315) (lf 1044938477575929876) (lf 2056315) (lf 2056315))) (node (node (lf 123708011454623) (lf 16912449603) (lf 123708011454623) (lf 123708011454623)) (node (lf 565315) (lf 1008893184392658974) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 720652915320127496) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440913) (lf 129753110380600) (lf 3440913) (lf 3440913)))) (node (node (node (lf 2617319431) (lf 3473749) (lf 801734195918815274) (lf 2617319431)) (node (lf 1053936882281627786) (lf 9297933715856727310360) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 100949364644900102929432590) (lf 105565196386356) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507057873069) (lf 936836692819181580) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 113810124955787) (lf 89620398440472) (lf 1540152) (lf 113810124955787)) (node (lf 62125695672361) (lf 927833887449874460) (lf 62125695672361) (lf 62125695672361)) (node (lf 778263) (lf 138554572243056) (lf 778263) (lf 778263)) (node (lf 1085497268139327664) (lf 936852086116188174) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1253401) (lf 1008895937332641822) (lf 1253401) (lf 1253401)) (node (lf 11437512784544570589206) (lf 6641584558137745408030) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 6241820749) (lf 1004392886252634124) (lf 6241820749) (lf 6241820749)) (node (lf 1711436585663037532) (lf 103365100175396) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 29140078370853) (lf 1135012670153392192) (lf 29140078370853) (lf 29140078370853)) (node (lf 1026930679425286276) (lf 9372026940224896368670) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906676933) (lf 81372987424776) (lf 15906676933) (lf 15906676933)) (node (lf 3473693) (lf 15570567272) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4899151881) (lf 3514795) (lf 8560090987698906873904) (lf 4899151881)) (node (lf 103915460059301) (lf 138548666662936) (lf 103915460059301) (lf 103915460059301)) (node (lf 5436465225) (lf 900818886621462580) (lf 5436465225) (lf 5436465225)) (node (lf 69826438291535) (lf 6567806579146423091212) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1225005487863463944) (lf 1008913529116033048) (lf 13960183888) (lf 1225005487863463944)) (node (lf 132503030833321) (lf 864790088797028380) (lf 132503030833321) (lf 132503030833321)) (node (lf 1630359) (lf 8265096213702441074752) (lf 1630359) (lf 1630359)) (node (lf 13724936101521842143284) (lf 6493992585651732906004) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 972861642219094152) (lf 954870334929666092) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 138551351550132) (lf 98966650126366) (lf 138551351550132) (lf 138551351550132)) (node (lf 1826975) (lf 116011094540324) (lf 1826975) (lf 1826975)) (node (lf 14093884496544902398014) (lf 11141382182) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 8412526040113556504708) (lf 1008922877850550356) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1646665) (lf 864783492532666408) (lf 1646665) (lf 1646665)) (node (lf 15503777959) (lf 90169080578056) (lf 15503777959) (lf 15503777959)) (node (lf 3211559) (lf 93469494558756) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1335435) (lf 3473729) (lf 936852087592583204) (lf 1335435)) (node (lf 57728185999397) (lf 1080947480969052184) (lf 57728185999397) (lf 57728185999397)) (node (lf 7969930299079227113608) (lf 9297969755648862617644) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638012073) (lf 7674728314962298044424) (lf 15638012073) (lf 15638012073))) (node (node (lf 10403029131) (lf 3375473) (lf 107763951239216) (lf 10403029131)) (node (lf 8707709976289488437388) (lf 8265096191712208519192) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 131956429430990) (lf 131954281152576) (lf 131956429430990) (lf 131956429430990)) (node (lf 62129856946281) (lf 855787292689154060) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 46732801187861) (lf 10939367452) (lf 129757942218856) (lf 46732801187861)) (node (lf 64325255864341) (lf 1080969471201902620) (lf 64325255864341) (lf 64325255864341)) (node (lf 761939) (lf 9372081006510169096264) (lf 761939) (lf 761939)) (node (lf 2023667) (lf 801722101290909716) (lf 2023667) (lf 2023667))) (node (node (lf 10551960982613777367054) (lf 1335372) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1441187619047669808) (lf 7600923336363444011038) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1990885) (lf 134154579509304) (lf 1990885) (lf 1990885)) (node (lf 3350935) (lf 97867272749106) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9463472261) (lf 3375437) (lf 1044926379994841126) (lf 9463472261)) (node (lf 792726454291169416) (lf 7084306412609045069848) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 59928551661581) (lf 1080958476085723180) (lf 59928551661581) (lf 59928551661581)) (node (lf 9224444023324234301610) (lf 8707529812508821061644) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 81000834017453136196747268) (lf 3416479) (lf 855787295239290930) (lf 81000834017453136196747268)) (node (lf 16040419471) (lf 86866519113756) (lf 16040419471) (lf 16040419471)) (node (lf 121510330671253) (lf 116562057658446) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507192107217) (lf 134149814779916) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1237015) (lf 10603487262) (lf 1237015) (lf 1237015)) (node (lf 1098977826827436180) (lf 1008919572671741980) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 2056415) (lf 9371954912317672259668) (lf 2056415) (lf 2056415)) (node (lf 17114833147) (lf 114359142055956) (lf 17114833147) (lf 17114833147))) (node (node (lf 1008911880453079192) (lf 17046683715) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1663171) (lf 7822347315643144585246) (lf 1663171) (lf 1663171)) (node (lf 7047258181) (lf 7674476113383164837896) (lf 7047258181) (lf 7047258181)) (node (lf 3178773) (lf 114361827065936) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9597689991) (lf 3408215) (lf 1062942977796014122) (lf 9597689991)) (node (lf 59926672416811) (lf 810731500911099928) (lf 59926672416811) (lf 59926672416811)) (node (lf 8781650092566125297862) (lf 116560312827956) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104396091565) (lf 1098966279404814348) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 13892837519) (lf 878294296514854936) (lf 1071984262045827128) (lf 13892837519)) (node (lf 4362477609) (lf 1134999473395925020) (lf 4362477609) (lf 4362477609)) (node (lf 103367511432038938879508502) (lf 7600959383852160712768) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16577880243) (lf 738678309751390228) (lf 16577880243) (lf 16577880243))) (node (node (lf 10330573028832560988180) (lf 1134996726899245086) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362543145) (lf 8855193846986918133790) (lf 4362543145) (lf 4362543145)) (node (lf 6241755165) (lf 122606553661476) (lf 6241755165) (lf 6241755165)) (node (lf 139104664527069) (lf 1062939682751217700) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 88255274414894044026257412) (lf 954873085252239432) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5302198343) (lf 8264952085320225423400) (lf 5302198343) (lf 5302198343)) (node (lf 15369543845) (lf 792721504474628104) (lf 15369543845) (lf 15369543845)) (node (lf 3408159) (lf 15973220462) (lf 3408159) (lf 3408159)))) (node (node (node (lf 92919001325703) (lf 3228003) (lf 97868346441776) (lf 92919001325703)) (node (lf 130304812884139) (lf 7600923333064909127704) (lf 130304812884139) (lf 130304812884139)) (node (lf 53331750395977) (lf 1080962874132234292) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192090831) (lf 93467883945996) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1225023082331209736) (lf 1144021517937393688) (lf 15973449838) (lf 1225023082331209736)) (node (lf 11289920812058490978322) (lf 1008905279020367900) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 6510288981) (lf 8855446067257749012544) (lf 6510288981) (lf 6510288981)) (node (lf 139104664576213) (lf 90169885884436) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 2080612379) (lf 1144008874291871788) (lf 2080612379) (lf 2080612379)) (node (lf 1564735) (lf 7600869293167915466782) (lf 1564735) (lf 1564735)) (node (lf 1585320401457348696) (lf 1099000915631702052) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 140204578889967) (lf 103365502828586) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 1035920284480454790) (lf 1135030264486920288) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 44535120437257) (lf 8855301938875533361192) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282160193960349040712) (lf 7010510420318724866056) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3162411) (lf 7674638258362913259556) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3211569) (lf 801730897383931940) (lf 77978150488493595035746308)) (node (lf 57727112241189) (lf 1144046259834699888) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135754527527676485861384) (lf 9371846801737359360040) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 13282160193960214593576) (lf 8560081958509419560968) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 110512261243017) (lf 3309929) (lf 1062946276330897456) (lf 110512261243017)) (node (lf 103915728511117) (lf 7822320290746845429784) (lf 103915728511117) (lf 103915728511117)) (node (lf 7583965261) (lf 8855392017465150701620) (lf 7583965261) (lf 7583965261)) (node (lf 17114734831) (lf 7674638245168773726220) (lf 17114734831) (lf 17114734831))) (node (node (lf 12013707411) (lf 107213926793244) (lf 130854635290686) (lf 12013707411)) (node (lf 1089970077883973778) (lf 13825064988) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 5973286937) (lf 9372081002112122585152) (lf 5973286937) (lf 5973286937)) (node (lf 16443547829) (lf 765693304271880212) (lf 16443547829) (lf 16443547829))) (node (node (lf 86871821664394) (lf 98966985867316) (lf 86871821664394) (lf 86871821664394)) (node (lf 12953575583) (lf 9371756724247253647390) (lf 12953575583) (lf 12953575583)) (node (lf 1013431976714764496) (lf 122607358115888) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 1148553160883421374) (lf 11409817642) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 1089541) (lf 3195205) (lf 127554355527716) (lf 1089541)) (node (lf 57728185999369) (lf 6641539518842936737816) (lf 57728185999369) (lf 57728185999369)) (node (lf 1663051) (lf 113261241024556) (lf 1663051) (lf 1663051)) (node (lf 7449960491) (lf 846754804666581004) (lf 7449960491) (lf 7449960491))) (node (node (lf 11476885643) (lf 3359091) (lf 8707908134668730171440) (lf 11476885643)) (node (lf 12819243175) (lf 9298167903037351002136) (lf 12819243175) (lf 12819243175)) (node (lf 1745107) (lf 116561655005256) (lf 1745107) (lf 1745107)) (node (lf 62129856716849) (lf 12617613324) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 99516071190675) (lf 123158389325852) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702859460787) (lf 954873077803057180) (lf 134702859460787) (lf 134702859460787)) (node (lf 1007699) (lf 1080987063388209228) (lf 1007699) (lf 1007699)) (node (lf 16577896681) (lf 103364025581588) (lf 16577896681) (lf 16577896681))) (node (node (lf 8191075032088930599054) (lf 14228676692) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115557105825) (lf 9371810767442782191646) (lf 106115557105825) (lf 106115557105825)) (node (lf 1892547) (lf 1728700) (lf 1892547) (lf 1892547)) (node (lf 3326217) (lf 1062947379332612146) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074117765) (lf 3408207) (lf 114360350015526) (lf 11074117765)) (node (lf 1342096881098178570) (lf 6641602569237720039448) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 100344827939107644646129676) (lf 9371873825534146887724) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 68727060930605) (lf 765699906978791436) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 94567463469188) (lf 3359103) (lf 8781695112063214223410) (lf 94567463469188)) (node (lf 1071961176731369638) (lf 1134993975837704220) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 9003002018649834406036) (lf 123159530176596) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507057856721) (lf 103364831592462) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 188423) (lf 878307491057238046) (lf 188423) (lf 188423)) (node (lf 4228325415) (lf 1144030862041055260) (lf 4228325415) (lf 4228325415)) (node (lf 2056347) (lf 9372081019704308629600) (lf 2056347) (lf 2056347)) (node (lf 1144052860663513322) (lf 129752305074196) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 319523) (lf 105558217089088) (lf 319523) (lf 319523)) (node (lf 97926681079912863791333380) (lf 8855392005370522796062) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564549) (lf 846754804398145544) (lf 7852564549) (lf 7852564549)) (node (lf 3424537) (lf 12751994942) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13356032135) (lf 3391835) (lf 12617859114) (lf 13356032135)) (node (lf 59926672416805) (lf 105563317338136) (lf 59926672416805) (lf 59926672416805)) (node (lf 1712209) (lf 7379562419573154644020) (lf 1712209) (lf 1712209)) (node (lf 1135039063399415980) (lf 738667308461096972) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 3288457225) (lf 878307490654584856) (lf 15972810808) (lf 3288457225)) (node (lf 11879686313) (lf 94563100622876) (lf 11879686313) (lf 11879686313)) (node (lf 1728711) (lf 927847081589702720) (lf 1728711) (lf 1728711)) (node (lf 64329148440629) (lf 87970862792724) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 88520954929289) (lf 13087604776) (lf 88520954929289) (lf 88520954929289)) (node (lf 31339638497305) (lf 7379472335485979164702) (lf 31339638497305) (lf 31339638497305)) (node (lf 794719) (lf 1826976) (lf 794719) (lf 794719)) (node (lf 1139548161054703804) (lf 792724804620124198) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 125906229469349) (lf 1144024269602144328) (lf 125906229469349) (lf 125906229469349)) (node (lf 98531217785703672605851654) (lf 113260972589096) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040927463) (lf 1062937482117349384) (lf 16040927463) (lf 16040927463)) (node (lf 3178789) (lf 8560036937906308562980) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335429) (lf 3424565) (lf 103365099323428) (lf 1335429)) (node (lf 31338833174537) (lf 774702701744455704) (lf 31338833174537) (lf 31338833174537)) (node (lf 128106595147913) (lf 8265096200508301541416) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257833) (lf 103363220275208) (lf 15638257833) (lf 15638257833))) (node (node (lf 900812294652502150) (lf 3244397) (lf 855787295105073200) (lf 900812294652502150)) (node (lf 130304812884133) (lf 954846689524023320) (lf 130304812884133) (lf 130304812884133)) (node (lf 7584096337) (lf 9372026952319524274228) (lf 7584096337) (lf 7584096337)) (node (lf 16040943823) (lf 8707664920497642422284) (lf 16040943823) (lf 16040943823))) (node (node (lf 1220629) (lf 1335324) (lf 8707908152260916215888) (lf 1220629)) (node (lf 31339638579221) (lf 16912449564) (lf 31339638579221) (lf 31339638579221)) (node (lf 14564368537) (lf 1135017065582264392) (lf 14564368537) (lf 14564368537)) (node (lf 134705544077493) (lf 6567833605142233874452) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1279072873654468620) (lf 12885426211) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 139650863194270) (lf 116558836432926) (lf 139650863194270) (lf 139650863194270)) (node (lf 1013431976446263456) (lf 116010422566962) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3195139) (lf 882802294725836848) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630585349) (lf 3342661) (lf 792724797640802342) (lf 4630585349)) (node (lf 97318121824393) (lf 7822131139562495524888) (lf 97318121824393) (lf 97318121824393)) (node (lf 15772278987) (lf 138550008840236) (lf 15772278987) (lf 15772278987)) (node (lf 15906726091) (lf 6051198665889813790732) (lf 15906726091) (lf 15906726091))) (node (node (lf 5167489035) (lf 3309941) (lf 129754184122416) (lf 5167489035)) (node (lf 16040583345) (lf 9372080980121890029592) (lf 16040583345) (lf 16040583345)) (node (lf 1744981) (lf 139651399532616) (lf 1744981) (lf 1744981)) (node (lf 62129454063665) (lf 107761535320076) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 117110136316053) (lf 138551552344092) (lf 117110136316053) (lf 117110136316053)) (node (lf 103915996881045) (lf 113254932774940) (lf 103915996881045) (lf 103915996881045)) (node (lf 1007643) (lf 1144052852273938508) (lf 1007643) (lf 1007643)) (node (lf 135256306680024) (lf 9932570644) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 8191210140077751713934) (lf 16107724912) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 869299194305052832) (lf 9298059819944828796958) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1925283) (lf 14966833214) (lf 1925283) (lf 1925283)) (node (lf 3244303) (lf 104464342564920) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13221798021) (lf 3375445) (lf 846773498377797674) (lf 13221798021)) (node (lf 11611234443) (lf 7822194189957278826520) (lf 11611234443) (lf 11611234443)) (node (lf 100949364644900102929465414) (lf 9371954890327439704108) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 110016382146554406048989228) (lf 103364831576076) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 5301854223) (lf 3473791) (lf 134152364916786) (lf 5301854223)) (node (lf 1450033) (lf 864783491727163420) (lf 1450033) (lf 1450033)) (node (lf 974937) (lf 131956428636256) (lf 974937) (lf 974937)) (node (lf 1085498367919587504) (lf 846773496498749454) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10671546515) (lf 927831144039825438) (lf 10671546515) (lf 10671546515)) (node (lf 4228276263) (lf 1135039055815114780) (lf 4228276263) (lf 4228276263)) (node (lf 6510321741) (lf 116009215295500) (lf 6510321741) (lf 6510321741)) (node (lf 1711436586065756252) (lf 792723705108496420) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 1368227) (lf 954870336271843392) (lf 1368227) (lf 1368227)) (node (lf 117111478853765) (lf 9298167906335885885470) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241477) (lf 846758102933078024) (lf 15638241477) (lf 15638241477)) (node (lf 3375389) (lf 1062977066146562152) (lf 3375389) (lf 3375389)))) (node (node (node (lf 40133852209159) (lf 3440993) (lf 801737494453698608) (lf 40133852209159)) (node (lf 103915728511147) (lf 116558433779736) (lf 103915728511147) (lf 103915728511147)) (node (lf 5436465229) (lf 8855301945472603127860) (lf 5436465229) (lf 5436465229)) (node (lf 69826572574823) (lf 90169349013516) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 5435924489) (lf 927831143637172248) (lf 12752224318) (lf 5435924489)) (node (lf 16174686377) (lf 1135001672419213340) (lf 16174686377) (lf 16174686377)) (node (lf 2023647) (lf 8265069192104676802624) (lf 2023647) (lf 2023647)) (node (lf 13724936101522781798452) (lf 1062937482922655764) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 720660063086346376) (lf 13087637548) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 139101174472877) (lf 8855211861385427648542) (lf 139101174472877) (lf 139101174472877)) (node (lf 1843423) (lf 1004400584444756004) (lf 1843423) (lf 1843423)) (node (lf 1139544861982818492) (lf 1044926383753330726) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 8412526040113757855906) (lf 138551552344140) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15503843527) (lf 138549740404776) (lf 15503843527) (lf 15503843527)) (node (lf 16577847527) (lf 6493992579054663139336) (lf 16577847527) (lf 16577847527)) (node (lf 3309861) (lf 765702100364902436) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335431) (lf 3375425) (lf 1098968476816965668) (lf 1335431)) (node (lf 26940786647049) (lf 900803493189877784) (lf 26940786647049) (lf 26940786647049)) (node (lf 128106595131529) (lf 810742496027377708) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175145161) (lf 1044938476770623496) (lf 16175145161) (lf 16175145161))) (node (node (lf 2885787659) (lf 3244399) (lf 1098981674983522352) (lf 2885787659)) (node (lf 8707655931444491223180) (lf 1143997876692156440) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 132506252353737) (lf 113262583201856) (lf 132506252353737) (lf 132506252353737)) (node (lf 17114718415) (lf 1062926485121597452) (lf 17114718415) (lf 17114718415))) (node (node (lf 46731190542357) (lf 107215269134364) (lf 129756331606096) (lf 46731190542357)) (node (lf 64324987412501) (lf 927847081589604380) (lf 64324987412501) (lf 64324987412501)) (node (lf 1777865) (lf 8855392028460266979400) (lf 1777865) (lf 1777865)) (node (lf 974963) (lf 8707655917696434176020) (lf 974963) (lf 974963))) (node (node (lf 10551960965571011592206) (lf 13422362659) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1441187619047669808) (lf 139648580960286) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 106994141370981130044981282) (lf 14161428530) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293443) (lf 1071953479075741744) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483200005) (lf 3408201) (lf 8560081975002093977638) (lf 2483200005)) (node (lf 128104984289445) (lf 9371657641756916432920) (lf 128104984289445) (lf 128104984289445)) (node (lf 59928820162629) (lf 9371846803936382615596) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943787) (lf 666609714423037964) (lf 16040943787) (lf 16040943787))) (node (node (lf 5167751181) (lf 3219847) (lf 1062947375842525234) (lf 5167751181)) (node (lf 16040419495) (lf 10603446300) (lf 16040419495) (lf 16040419495)) (node (lf 102762089264516544363790356) (lf 16107044940) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13577312605488242360368) (lf 8781713105571002810380) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 954862087250813074) (lf 810734797835231262) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 846776247694688404) (lf 138546787221532) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1810635) (lf 9372081009808703979598) (lf 1810635) (lf 1810635)) (node (lf 8523849851) (lf 1062952876085444628) (lf 8523849851) (lf 8523849851))) (node (node (lf 123708011454617) (lf 16913031292) (lf 123708011454617) (lf 123708011454617)) (node (lf 581699) (lf 1080950779504328734) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 6493884492663606050824) (lf 1876069) (lf 1876069)) (node (lf 3457297) (lf 134151156957240) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2617368583) (lf 3490133) (lf 8707664936990316838954) (lf 2617368583)) (node (lf 1417261) (lf 9371720692151699734552) (lf 1417261) (lf 1417261)) (node (lf 100949364644899552838074382) (lf 109963242962996) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104127639725) (lf 1044923083876270092) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13892706443) (lf 107212584484888) (lf 12751192120) (lf 13892706443)) (node (lf 4362477613) (lf 954855485616750620) (lf 4362477613) (lf 4362477613)) (node (lf 974919) (lf 139654083887216) (lf 974919) (lf 974919)) (node (lf 7852679219) (lf 12617629710) (lf 7852679219) (lf 7852679219))) (node (node (lf 31337759285257) (lf 1008913529518686238) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362543157) (lf 92369580261406) (lf 4362543157) (lf 4362543157)) (node (lf 8389369941) (lf 116011094343692) (lf 8389369941) (lf 8389369941)) (node (lf 139105067245805) (lf 855774099891798052) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 88255274414894044227608610) (lf 1135014321366990912) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8412670170696942895236) (lf 9372080983420424912926) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676901) (lf 738678308946083848) (lf 15906676901) (lf 15906676901)) (node (lf 3490077) (lf 1071986464424575084) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4899282953) (lf 3539297) (lf 8707664940288851722288) (lf 4899282953)) (node (lf 95119232770189) (lf 139648178307096) (lf 95119232770189) (lf 95119232770189)) (node (lf 62128917192783) (lf 9371846808334429126708) (lf 62128917192783) (lf 62128917192783)) (node (lf 13503521126143666995278) (lf 765688906225369100) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 1225023080049508360) (lf 1080971123154092056) (lf 15570796648) (lf 1225023080049508360)) (node (lf 132504104607917) (lf 900818886352863260) (lf 132504104607917) (lf 132504104607917)) (node (lf 2023575) (lf 8855392024062220468288) (lf 2023575) (lf 2023575)) (node (lf 16980549875) (lf 6567779561946705330196) (lf 16980549875) (lf 16980549875))) (node (node (lf 972865490711134344) (lf 1080958479508570156) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 138551351550124) (lf 7084360459103108497438) (lf 138551351550124) (lf 138551351550124)) (node (lf 1843297) (lf 1062965521542905892) (lf 1843297) (lf 1843297)) (node (lf 14093884496544365527102) (lf 792727003643379754) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10847144904496058220550) (lf 1080980471888609364) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 57729259987013) (lf 7600923341861002149928) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870068535266164902) (lf 6494001586253917896712) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227943) (lf 6567833613938326896676) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1597579) (lf 3506497) (lf 1062952877159186468) (lf 1597579)) (node (lf 57727112224777) (lf 1134990677302804504) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560226109437932765320) (lf 9371756731943835041836) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 8855486620552901755048) (lf 107761266884616) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 11476770955) (lf 3408241) (lf 8560226095687728234544) (lf 11476770955)) (node (lf 11879669927) (lf 8855392002071987912728) (lf 11879669927) (lf 11879669927)) (node (lf 1080987069898670280) (lf 138551351017536) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129856946257) (lf 882808890453426188) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 83417800140907063963435012) (lf 13086851100) (lf 130857453863016) (lf 83417800140907063963435012)) (node (lf 64324987297813) (lf 1135012667535654940) (lf 64324987297813) (lf 64324987297813)) (node (lf 761931) (lf 1008919572671742028) (lf 761931) (lf 761931)) (node (lf 2089207) (lf 7010564470111323176980) (lf 2089207) (lf 2089207))) (node (node (lf 86441664369572064459407374) (lf 1597516) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 175926222979120) (lf 7822284265248361283614) (lf 175926222979120) (lf 175926222979120)) (node (lf 1876163) (lf 1728568) (lf 1876163) (lf 1876163)) (node (lf 3547567) (lf 103366039699506) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000343173) (lf 3391821) (lf 11140530214) (lf 10000343173)) (node (lf 1044931881915957412) (lf 7379454317788934766616) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 100344827939109294114947140) (lf 1135001672419475500) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941613) (lf 9002677717688710758412) (lf 1941613) (lf 1941613))) (node (node (lf 94567463469188) (lf 3441021) (lf 12617924658) (lf 94567463469188)) (node (lf 12819161231) (lf 927828389891653660) (lf 12819161231) (lf 12819161231)) (node (lf 134705007206549) (lf 123159127523406) (lf 134705007206549) (lf 134705007206549)) (node (lf 132507192107185) (lf 738678309348737038) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 2080579607) (lf 10940039198) (lf 2080579607) (lf 2080579607)) (node (lf 1098981675319459988) (lf 1135020364117164060) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 2056403) (lf 9298239993616737894484) (lf 2056403) (lf 2056403)) (node (lf 16980599027) (lf 8707908119275567382548) (lf 16980599027) (lf 16980599027))) (node (node (lf 123158188531870) (lf 17047249022) (lf 123158188531870) (lf 123158188531870)) (node (lf 1613893) (lf 8855364983772758523934) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 8707493781512778776584) (lf 7047258149) (lf 7047258149)) (node (lf 3277077) (lf 129754989854828) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208302727) (lf 3424599) (lf 1098971775351849002) (lf 11208302727)) (node (lf 24741897609229) (lf 7822230218754297856024) (lf 24741897609229) (lf 24741897609229)) (node (lf 8191291231262545068174) (lf 123157382692916) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104127590573) (lf 10738565132) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 927828394254614662) (lf 810737553325326360) (lf 15570108472) (lf 927828394254614662)) (node (lf 62126769446953) (lf 1144006672784883740) (lf 62126769446953) (lf 62126769446953)) (node (lf 1777875) (lf 7822320312737077985344) (lf 1777875) (lf 1777875)) (node (lf 16846315699) (lf 747685509006147604) (lf 16846315699) (lf 16846315699))) (node (node (lf 84628054252196339615170568) (lf 1135014319085289502) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 4362543129) (lf 9297915704756752678942) (lf 4362543129) (lf 4362543129)) (node (lf 8389369885) (lf 122607358967856) (lf 8389369885) (lf 8389369885)) (node (lf 139104664527037) (lf 1071946882005975076) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 99517413531813) (lf 1080973872671359048) (lf 99517413531813) (lf 99517413531813)) (node (lf 6912811079) (lf 9371756729744811786280) (lf 6912811079) (lf 6912811079)) (node (lf 7449944167) (lf 87970057486344) (lf 7449944167) (lf 7449944167)) (node (lf 3440927) (lf 16375873652) (lf 3440927) (lf 3440927)))) (node (node (node (lf 110511187370119) (lf 3309923) (lf 103365904629808) (lf 110511187370119)) (node (lf 130303739125901) (lf 7822284261949826400280) (lf 130303739125901) (lf 130303739125901)) (node (lf 62127843418185) (lf 1135006070465986612) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194347) (lf 6567833600744187363340) (lf 16175194347) (lf 16175194347))) (node (node (lf 1543675923) (lf 89620801110044) (lf 16376103028) (lf 1543675923)) (node (lf 133602810945683) (lf 1144013269854748700) (lf 133602810945683) (lf 133602810945683)) (node (lf 5973385289) (lf 9298167925027583557696) (lf 5973385289) (lf 5973385289)) (node (lf 16980549861) (lf 747678905762365460) (lf 16980549861) (lf 16980549861))) (node (node (lf 1946378259) (lf 1144021519279570988) (lf 1946378259) (lf 1946378259)) (node (lf 4362592287) (lf 7822230222052832739358) (lf 4362592287) (lf 4362592287)) (node (lf 1585320401457348688) (lf 14161313828) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 140204578824383) (lf 882798996190953514) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1384489) (lf 1144037463741677664) (lf 1384489) (lf 1384489)) (node (lf 57729259970569) (lf 9298023796645367906344) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282160193960349040680) (lf 8560036922513145774088) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3195179) (lf 8560081973902582349860) (lf 3195179) (lf 3195179)))))))
set_option maxRecDepth 524288 in
private def p36500 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a0a94ac573071606a42a38782a4ab49543ed52938e8a1d0c2da47c1894e1f02948c8c90fb644fa947c4a7098d4a362a88567102e21ac45c839b0afe1ab43a8528b8b96198a944c4a709854a1e43a8872a39b18ac35d91cca50b041c18052838a0a493c2be52818282057293fc18d24fb47b43e2527b82fa04fc8ec8198a297452c0ae52798ae60e343438786812305441f684f8811f023c0048090a4ef15cc1c68782a4eb158c3b451f78c2247da939c7db119249c640b839aa4df031405a8ea6a4db13442be526ba17e408418690d4a4d317e439852678df21c14932c68d0d2616d2931c6fb0e0e16d2930c6870f01497638f85730dee1bfc39e925ca4bf045c8ffc4a323fd49763c0925b8cf61a042da52598ace44dc43588c90fb644d292bc51b02e548162b59204a4ab232443552058afa21ac46487db118e4812916c56b2459494e2af922aa40f157c90352358ade48d2905c5010946482a928d137249f0e64926c87310ea207a91dc54d2475492e28b86170e61492643592479192231a922c6170da9490e39b913710d623244639238a48303840c5523f8e6e48f62b5871907021dd291dc119242148e62b58719070a1dd2903c383240d48de282857ca46b14342b0858aa4671dd4918c8c71192205c1cc522f870615b4916c55123ba483c45d84cf117a21b42be522b8e320e0490752018ade4802914c3e90845489e45e88baa44b22fc42984b8a44721b489b522190ae21d4461874ea43f02d403a8db4a43b02d43228e58a437101c428c851243322f441b52178e9e457c89b51fd8a3647f2429c8b310a548562ac921189464842909c3770e060dca908c4fd0972181c89b520f8ad61cdc8ee8775241b22ec45e88caa41712e40ae920990a222f43e252078ad61cdc8ee88bb117a1f7446592058332136c3ba520390a222f43ee52018a2647aa8ffc4b910a622cc3e9818ca3fb06c40a58172a3f7179c3c051f98e9e15f48afd15f117547de38f85730c1216d43a2867b0f0147d625387050c6a16d28f9c6e10e9d47c637b86ff0b691f8e43a87e2a3df45840c651ed917a1f428f5c5630b1547a627b872ca3cf0dfc89f91e58732478e3ed91e19192205a8efc5730e3e1e0a8eec7370e9d476e0be913f23b306348ebc7db11921f3a335c56f0cd5475638f91d38e1217d6286872c83b300ec0ec45f38bea17cc27c4067839e17d403351d1808a031a3e5c8750f95473e04f80bea39b172c33251cb8c62027c13f8254a3931d7c2e986688193174c3b440c5818a002c06451c78dba13e28e2c4f702e90cb60e9832ca387189c125458589c2138c2c2432d820e0cb4183424b8132092a3f6c7bf11321fb28e0c561098d46fe28b861d0e5d46f61da843d079546ee8c987e6905b21a441651b98fe61f9a8dbc107008a04ca328c6250ca146d61f68024a3070ed425983c8a2db1fa48c182e4a253074c89448b18b9a187a204c4090c3d019e03381fc8e6701348b6472b8e56138c3994885916222128d9c8010f2646023c5c78b000d1e3e3c780069157177c35285fe8f231e4445586f0a36322ac45b8882a35f0ed42e384b3079546b60e6804b065e07d2405c8b510151f360b0879f8f3e1f323b7c799115d1d9e3b385390edd46ae03284f887b30ee41ec51a980ce13e28d3c5e70c3d469641588ad913222b28d1c6d70f2b20ac3ca88ad0de146860e68047051a07b23c6c62503921e323fec7fd116a20928c1c8b7100d1e3604b843d0f19224e0e691828f1b193c445878d0ffa092a3cec79d11251fce45a87f2a33f073402785dd03e51fde445864e8f271e4c3fb519d8cc2466e316862f0a91466617287f3116a20128c3c1cd230d465e3fa87ff916e1ffa8cac3b9009e17741ea47c18a1a13223ccc7990f81464e45a87fc901b22dc40651918f5620a64588828a31f073402785dd03e1223e44787eb91621faa8c6c5c5006e07728c5c63b015209528c4c107060f1b6c18351878bb61b6c183800d03e921f63c9887d0b2d46163fe88b51115460e1808303001a16740fa466b8ac214242c446678cce166c33551818392015c0fb517f8f6245f646487daa2f713743ef88b310bd45e68bc917b1a1a11bc689517b890e11ec6845179891a120423a8d20a2ef01542f081f68b0b15bc2c287810a86117241dc8a3107537ce10682011be545d62b785130b1545ce2b89152882b027c13880be8813105420484f8a2e318d434c516fa28606bc212c1850049107e21284e1083d45b61dc84c10bb20f6231ac6350c6615228b5c51902e945a628c81768c0f21b4302c8bd10a1164630385910c09459e2ac84b70316459642988b30fa5458e2a9818b0af645863e8915f917a21b28aec429088110c62188464a2b707340e78240a2b306dc55c5157825e05d226ac4db09aa1dd28aac56f0922454e1f48462a2a30fa42b7849108bd453e2b08563179145366fb8e030422381a8a5c7db11921f0a8a4c77502f31f8c43a88d082df05e4272816ea28f029c12a51458bbe189c33b5143829e060c0d7514185c6121c05a80f8a27f15b40be9138a27b195c32f85b4a27713cc2718087084144e61bf9134a26f159c27e854d0af944d60a28198a267153c2428440a263159c24785050b0144be2a78567090a44b62828578a25702740508548a253041c1825127838a0762892c0450181) (ReplayFast.packedGroup 6 0x15cc3c047858ae61e12184c1d306110c160e983048603074c180430383a60c0a0d6c5750359069e2ba81a6835315d40d441ab8aea06aa3c1c5730f051e1e2b98786a74b1cf48ef51cb83a2472a8c5c1d12315450e2ba9142a74717e439553a18e5a1cac98e871d25814e7e3a287430d0247dc931872a835f15d40d7539d87d613e29cdc645222d4e660cb852d08a14e5e3228fdaa72b0504896c5050ace0584953912c8f9b141489b87cd10ed4e4e28b93918c2e1ca298bc4a70e164c5a8fdc72523f54e3e2b883e909f14bee1b081412415489637692248fb71f6c46492faa71b15bc28b84970b1d4e2e08b93198ace0d8498c52138dda484a9c4c17d253d4e1e461884390ea210a912c4a30abe48929c2c84511854e0e370872aa4330f748ae8403243220fa9c0c17d03194dfe2e8861ea6e71cdc2af874ea3f3159c8fc52258e9e047491252b58e3e1cb439886fb23ed48de2b39236a427157c99f457d8ace15f245dd27f02b121ce45e88bb0e9d1f1e43987c70a2630aa8bfc56d027e06624bbc1cd25691f1e3e3873d23be15cc38f8781055e30845ec921312ee0b7c84c4977a2fe1f1c4bb897925631cf42b9871f0f021a3434991f10e594786381872c8f8f30845ec91e126e630848f08bd922fe30b452482df06d20e7c40d88b30f8e4ac40398158a6f7043c94751e1984245fc4398bd9185a30c461582df26c62d9417d8383071e426a1cbd1e1072d21ce6108bd906ba21ca9bcc7410e7e16d2439cc2122fe2f642a98567185a0b7c1cf881f10ea21cc2bf848318491db629d85470ed945fe6108bd922fe146c9b9c50d0a26145c9b98c2a907322cc41c5333a6661caa9b9d37306d229229b9c5671492308c6148079022e48dc9538158a2ff4dbc8bf5213a4261cb2985c395264a058232cc65926f145fe8bf8c2117b2185c9b38373182a0d8c86a517fa2fe2f645248c2300f24dea958c10f022e4ac4614517f97b230849858c3118564dcc2b5856f0ac6161c0be8383092a309c8bf8c24a617154c2b38c230a0615f44398875103e208e1ae930a8fb3208c3ec537d8ac64b7a9bdc08f018a4dc461253798ca616d29bbc17d2269454e3449152918f23242b588c70ee94dd62b791eaa6e730ac9b18b64a4c315cc9305371816a37029b7c73d26db15cc38f9260a6d718ac33253698a361cb2902d20509a2133c8a453678e061caa263c50f098d4d962ba853b071a06a241ac1631069454e2ba80dd22a512de25184b6a6c715d42b185150366162a261c4c3079a199298ad3150f8d4d862b781b90b154d7e2ac935d822e482a9adc07701f94d661bf9291252d4bd62b692f4a6af47b440c47b5907222cc3da517f85ba033c0cd917f26454d562ac9308a6a70f74202535191921f6c89a52ff8aba4bfa9a7c10f269b1434958534b86fe4cea8ffc55923fd4d261ae82df07394d1e0e68338a68b1cc42f584f8a6871c7c3965341823a0632995c33926560cea99fc11d23fd1e5e00388690f2d4cf61ae839ca677154c0be92ad8ada4ab2263c70d098d4ce62e585b4a66f0e0c1cc5335a52221aa999c6bb0ecd4cc605a8c40a26b15b41c29134a65f089c6fa532d8946043c25c4e55816a121472a47d190da22f43e8818ea657012c0f8531fa3da1eca98ac8b32629215e2ae931e908b21d442b47bb90461eea0b1c8c9108905660b184d102b14c862b99320a65314bc290818ca64f0574992d2a510354ac625392b0a64702d423780f8a6431a1c3c248a19146228298fc0b5032547a627291e8a63b1c843048728a63713e4394861707e54c660a092a8a62f0f34261531590360e7a989c70326231d9c988872ca5631c0495852d38a024b4a263c4a70aca131a8a6d037044e4532988c6590ca64a82987c6710d6d4c364398875103e0e7a985c2dd073d4c2608b818ca3cb15b48f25307894e131a982d22710314c0e2af8115257e49f40ae51498ad64522919c56b24654c062b2876ca5ff02d40c552fd85e20eaa924c5670aa21cdc92452fb8f9e063a97cc7d710ea230a8a4d14903314bde2878172a5eb0664979d1e307394bc68f0839aa5df043c0c652ed917a1f440c652eb89460f0425a52e9807a030a408c8c910214b9e3468722a5cb0f7442dc8c910b61372391c7230e4a16d2971c52f24794b862979238a5bf15bc24b85110b0d20864118820a5bb233c425c8a310954b6e899852d031d4b6603a8160a5af1c342b28768a5ab0b8c1cf52d3822e0572968c0c5259f02d472f529f8ada0e1494f52cd816a3962965c36d076549263ba92490af9131e09784c68af3140c2448578a593122c03a8e20a58f44ac01252c58e7e1da2961c73724714b0630892b70b694afe08a818ca57b05040ad52bb89b2056a95cc07502b54ade32987410ec94ad62e881eea53f1cdc94f9134a567140c245857aa563159426352af9192231c91e52378aa648da936c817103e232443a87db10e649b40cc51c1894e4702956d237027e21dc0cc87e590461f92955c5470ed1204e4598812a553154c282923702ba4a9e43792a591661f1a951c6ed24154a86390871d0b694a7e0bc9238a53b1cdc9184d4b816a141c03a83dd1a96058494dc4dd0f86232442d5299902e207c46488750fb621cc0cc85230af947968f28198a4630e04918923ca3c347844635297902e0e5a941c56b0aa6)) (q (ReplayFast.packedGroup 6 0x4c8e99186a1088952a62ec83d0a94f186c24b8422a94b4a1c2be54a3829a0232a50c3e908b9527e9bc8764a93b508c436549b90da4f8e8f6922727c552662958444a92f4a1c2bf549580fa0534a394531885214c2a49c04907a5524627b8172a91f18649b3548d8a364e82a45c3dd2775522628d94878c321cc29f5c54d09fa11f41e093eaa7df4fbc25c548581a6036401247f78b2e1fdaa41c73710e5520638f873080d307e4034547fa4aa15eaa3ec73d28f71c7c3c05479816a3ab2a3bc71927cd468e33891a2a8eb18542da54738a3605d2a38c5dd07b151be27b8176a8db212c438546b829605daa34c4d908a1519e1df93b4a8cb14b40cb546387d21272a30c3bf096d517e1be8782a8bb491c0b187370ce21dcc26b8454a8b71a4c34691f0a8b302d41e09218a8af017c11f5455a3da062aa29c4f308c9508e05a9422a8a3212c4678778a4370f042aa921b096d513e0a0835b02bd513602483d4a897113c96e8772a893497c122544789ee06a2a05c6190e5510161ee80cf080a502a9e1d3c3097151161be8774880b20e4202544382324f0ca2052bb880e101425992baa883155c08c86ed097150fe3809288a87b142c38283cd251150ee222943990821f52a1bc61d0c2a0f52a1ac05d011550ce062942d8c8a50b2a18c08b285f0054099542d816a3ae2a15c84b0fc14cb6370932ca8531cdc3b95427a2860092a12c4f30e61508e2ae91ed102a062ca10c52d0881507e9048158a83b14ac3b9541b8a5e1dd2970d17d248e4b8489a54198b6a505e217867d08b9217e31185b90c02193c42f8882a82b00fc0455413803604caa08c79f11a5503e203885190a212d2a06c83328171f7c4249176a7f70e149fd9238a6f71b849bd5409a63a4de43b4540782820d6c0b0540587ba1142430c8611105500e02183d2a803174c39753ff8ac61632063c09b018d4ff62b193f8a7f723443f1819ca7f3144c2c353f7827e05f40cb53f58d1211829f9c75b0a914fc62a9857d02fa21ac8be8196a7df1814436857ca7db0f0425b843f10ab210442a53eb896e1814436857aa7d3053c01253e78e6e1dd29f2c54508c94f8e994874ea7c3191435a53df871a4e92775c3c11dd54ed628b861d276a10829eec8bf0e9d4f6e035815aa7b317e439753d78bb20f5295ec50525794f56289858ea7a710a422853d18a5a11429e7c5bf224d181e2bd8607097104360a7810ca79b0df40d753cb8c7e1d9a99fc55d022e4b4c1e0933ea7931e5c43153c78b9e0f529e2c50b251d4f0e904815a8d63191435847bd8f161ef29dfd3bf02c14f0602785dd03e94efe952886f0b014ef639e8780a77710a422753b9a3da226a9dbc55327514ed6279872ea76714343959289251e18549cc53b1a5124a3c09883d4a75f187439553ad887e14ac3a85399809a0f529cac7cf03194cfe90484b6a57b4ea443792a525794b06296818ca57f173c1e852b386fa4e92954c3e9083547d628691f4a5330d849ca527b808649b62ea83d4a4bf00fc02184c480c3018427c5217877e1c249445211821e13228fac5610b0d46f602584c8a3471c643b9518d8c124b028c4c6f923e945de2b493988987129c261516f8a364ad28b3c559267d458e2a89216a2b3159c95451578ace4a626f9c56d24f523262ac925e917b159c93648b78622468a45ac57522dd22ce2519166914f159c8b148a38a9a484244dc55f257d1e36131878c9133159c95941d98b920762048c5750121092e0e3824a912b170c8de488d841637ca444c325231121fe109917690f707148c648798a1e455a43ac1b322b1066e2b6819a8b03159c2c042fd83960bf20fbc1c703ed091e0e48246849b07241264249839209221e3c3b5078d0f261da83c887970ed41e541d7838a075a0eec1c503b911462b484508973128c25c44b5894612d22bfc5670afd1dd62b58774833f15b40cf41978ada065a0cec56d03391dde2b587768ee715ac3b9477b8ad61dea22bc56908ad11562b48454889f15a422744538ad2114a0edc1c503b51ee643a87b88faf21d43eb4861916e21823c7c8b70f1d209e45b88268fd322dc3f4485f916e2232420c8a310811ede45187b6906722cc419480f9166203a41fc8bd10bd205645e883e8db3232436c4531919214c23cdc8150f3521a640a889a90cf2054444482f902a20ba3d2c8690f491efe44c87be8b2f22d42cb478b916a1e2a432c8b511291b6645386d88b2f21e42cb486390fe165a430c87b0b2d14c6432853090bf219c29844dd90c2137242ec86309b920ce42f84dc9063217426e43e790620f9a3cdc83307cd001e3cd80068af3159c2bc53ab828a06662b68198a75314142bdc5670af54e9e0a581a88ef315ac3bc51398ada44e298bc565262d47ee2b991faa2a7124c8a9528583a64a128f5c57323d546be01c91aea38707248e1430783a60c1a8c3c32b230d10c62b8843083eb07340fa41f3839a07ca1e8c3b907a10f5e1dc83d6a28f07448a3410d895a04320f7c1cd03dd07c60e681f083db07340f641fd839e07f22c6c56f0b19162e2b7858a8b1315bc2c445878ade161a265c4a70995131625384c48993129c26443d387720f4a1eac3b907a9117e2b8845e8b1f15bc2c743f387760fca12ac1d104a911862b8846088bb15c422e44638ae2118a232c57108c91e262b987888f03) (q (ReplayFast.packedGroup 6 0x563e024958d8136030296dc86d102a47b42a992daab17027c06055898daa116c3675587818a3a9aac2c04b0995560e025804f09890d4ea79857c8397071c0e58352983b30743238645182d307663f864918395486a90886c8fbf0df49d545258fc2212c3ef856d019e0f74419852508a151563ee80b50aba5152ac0c52b089d55fe9c48a26aaf34a24abc928eaafb44f43b5557ba51e4a240839579809a04caabbc7e326ed55d6231846109ea15140d75573808a01242624425aac606b40d5815108491c8e3918786a9bb011ca6e5571a5264b9e3c192e70f0944b6245912caadf14142be556da14a03b4759556b8c0255a643387f0aacf139427a8420aacb1c6492455638306053c0d455618dda228a9f7c54d27dd557e84e83c6821b060c086555d827e2dc29e5c4fd0ab2121405a857b114e21b429688150c0a11149e584b8aa2b02c4a8a555b8f4a221aaacc14116e1555e22d849caaab00f406055538852114aaa8c65d0ed5553e2a18784a7d305449f4514b822e14040be914aa88f511c2c584e309ca4a52a23c53b0a720e2ca23954d87161e0aaa5c1151de555261c381ac92ff18fc4bf55478ad24b9226ec83b09b9551608b8ef2a6bb15640a0935caa8702d42ae818ea417046490555418b561992a9fc3890f0d488691084b8aa7b095415e87450f1154ee3268750aa7313942c55533aa6654eca9c904eaa7709641328e78aa73097c74155339ff654cc7f8553784b2099c832553584c24252a99c25b1cd154c60818152aa5f012ca96c5db03e954ae32e8294a29704fc8a5917eaa531264369512d80ea44b2a93c5210af954962f585e909f1548ea91845e951313f428084ff1511548e162845caa43205422255118b9a5442a8fc1c904b20762a8ed0ff217e0c5481054f78cba030aa6ec5d7052207d2a53c3c1096d482e2ab920aa93f02641235459892a16329c0c2f305394d46288858aa607123c2bf52a38aa64e0293cc37f028a455c1cc48b3916630a28acc08f1b8136e61ad930298a71f6c9bb4b71822a45625b5c79d0c9d293e38f927882bb04540ae48b39166292249ac0b507823aba499c49527f122ce6108a4f036a2b8c4598c2d126a24ca4bfc66d0d9d25f695292d2926b4df42b18501036a15649fc8467092a24d45b38b6916d601d4a2c4935a866158c0da851327f253dc92086e1263a1cac9a186110d8e25f44bf949e92673084499856b0a02045c2ac84a30a2624d437084b9109e2dc40a0871925f64f0c42d8bd900d601d41ed94a716cd2dc608b85590a0212e4a87884e926b03149a88b69016a1cac30c861717b2023c1b080731b7124ce2898b712a3a1b849208b73126624d495a4b71822e15646298b7124162d8a629c1170ab204fca6e92a318a5547628085130e564d0c30c861718822dcc5ec8c37027e0d8499f5255a4aa539209dd1ed244504de09d800d026d546e08b9158aa1f45f49bb550d80e622eaa7bcb73126624d4a7b55078a2e185c20d520b82821bb4905539f8e3e1e0c9cf8786aa0347dc39552a3aa1e4a8c60f54cf8ab2540489b48b3916630a2a16c00b011522ce610950711662b8a920c13f02fa140408b8559278612e4427885922fa1f649208196916750b44598a48a7971b849e553ed89fe4fb2459c1b50d3622cc5b29433822e15641c28df2916706d44598933126a2dcc2b19432916704fc0be8501022e158c2ac93f9299e4cc4620818b11660f043e78c3722fa12446238196a99f4e94a86837d0dc2066490184b8a867144ca67542da85a295434d86672866292aa8cc6e110e5537628081170ab25372a16c1b52a324d445b8869b0cce0314a168b68a6a3045c2ac817d2a36062c9a887ceaa3705f405a929f187d546661885130a02045c2ac81b529bb1c7ca6e84b92a2f1b849a154dd909e45f45b2817d027e065c06794dcaa2b02d405683c7105e001aa89c047017d54462e58766aa1f0d6c60f550da74a0e8c39587670b961d9c39e871f26d61e02a85c38b2749542606e8464aa0f30a4527ca4f1491541622d849ea8c31cdc912486190c2180a527ca4f15c651846155503a3d206baa30c559022e48dc436860509721b8443792a502824c648ac815b17b201d4a308c22aa0321b48f69380a9ff125434486d2a4170d6c90554fd8a6e161aa7dd4f10ecd53e624294c0a9ef1cf492e871f274a1e041d1933282bb0d6c0ae54f5a26e53ce970886aa9e31b2439554ef80860f62a76c3bd0a9153ae17c83aaa9d31a1c3c354e786fa0eaaa72c54d0af5538e342845ca99f1cf438f93a50f020e8c9a187310ed61bfc37b85e7299d538630a872aa9bf17e435b54dd984e536e1c486970f0d53662f39292a9af1e0c3c393430e621d143a194d58bce17342da54d3808e07d2a68c5d3299f18ac2da54cd87121e0aa32c0cf28ca114aa65c61d0e615046a088160a993033c07b4c47819e311aa63c0cf032d5186035815728c24ed2a62c2ed0755530e3228ae694a3085c8464a4f94a2293c2828c4894a3140427e8a50a98301cc94c509d905e1fc2348d09d09663c6a345c6910d1616d2a5fd28f25121d94096926ca97b0f0408e88b2a977009406ac18501aa069aa5cc17d033152de1f984f8a96b0f0488654b3823a3ce2a58c0cf280952be2aa915d10aa12d2a56c18501a6069aa55c7cf22fa058ca34d469032d) (ReplayFast.packedGroup 6 0x24862518555107d21464908923004910064288400ad571a24a5056a98ce21de496e9552ad4f0cfc19b86db06115a964ae895f004954e60d581ad0a7654e22c4c51109221622b3fc67108da1ad2a53c555294d588e2d481cf03a216bc34c82c6abef154c1a955d3ab82574aa9ec0a52a79510e280944282bb05040ae53fb828a4fea90dc4ff24355746318967eab9f0e04b114d1384b657da684cd091a2554d601f95d08f370dacae746078a9a181a36cc2592a69129625286d8876f0edc3cd43e7876e0f9a903c17d240d5a662b99698ad470db44bd43d78bb20f5aae5c14b2b95577e04f95dea173010485c56a18a264d0aa20c501288107660e281d8912b00d444a488983a62222b35c5092cd5571628a95c4a88f06d4a23552f866a54ba98bc50b262d560633895810eed533e08e94cea40b1cdc1c19204ad3f06dc91a4879810e21e2b4ed2130a5e4892b4dc7190ee95a6625483bb0a361c7c27c569787124e924bdc7030ecd25e64bc897b13de192450152218dda48824bcd6970c8a19344bc569793da191c4b85483a906232ab4ac5090ac24a22b49c36b07655a2638f9600a2230ef42d685b10952008c00f81870e8f1d1c2a4510f8e6e26da796d10f213e1a848884efb9dee3cb41868efa9bdb08d40f8488d9bda5a244468fe7042e37faab3c3b9077614642105063aace45a280ed01d20c55a463ba84db03315a3e17c83b29c7702d471d55218a9e11ac214952129c95a364208870ad173a0474b825d1ced538e1de83bb29c55a266f68e071ffe081481b550787720eeca8347d18a9a1f44a725687846e5942b42c50d09895a0e08c81151245495692a8198ad0302ec0c4567f84e61992b3ec1df05e60912b3dc11d0ab2476ab3cc7032cef146c9a1567593920f044e7567393e2279c1e089f8ace3077c19c566fabe219843168780acdb47b491393290ea54f8624393e0a553124c954566b8ac21312b34c0b3016a2da21ebc4c107ad54c6a988103001204caa3ac60f28e9232628088c88c67179c31985b4accf144cb32c71f29ad1d5616d96628e9b1d342908754acc7191c35a566198624a7c617565f810e187412254f3a9e615fa956c5210a5e4ab2b2ec37d2ac9596e02485d507b15966341867f0b69595e11b81f090ff071c43f5655aad217fab29c1d104aa16b401256518ba2359602381f09abf35746b282671abd58366c382691b35359e6b383912c19593e36b82fcac9b0ccc396564b8ba208e4b24c04103e158de1199636ac8f168c33256458d920beab21c4290e6e51b2b20c419011958fe2f681fcac4b017c02e82c89b5f36ac1b596251b5d58f65cf83c1173158962b985752c4a58eeb118ca09b5f0dac6d756398fd621ea3c6c5c30f1958de2f6963580be07f2b19c625049958c601981dcac5f188c327562d889a4512b15c03f011958a60bc877aa37346e4b0b562783a607e4aec85b1004958961c085730aea0dfc5cb4daf9b5e15cc2ba838eac470e145c4562180aa584ab0fc09904995876313824cac371a94b0cc5df0c01585e02b9612ac2b015c0fb56138bc607dab08c0570bc207dab07c7310e5a182493154e589fa5392b06c56f0aea06fab05c71909fa4922b04cbfb17ee11ac5fa56078c02581643387faa37746ec12656038a2a162ab00c51b0e6157fe0169126911f223c327556b8bbe16fcab595fd8066449aafdd19507aa010c12255f988264652afbc097049911c61ee847108a1563601e958c9a27344c68684711a4157d618c830f1fed57ceaf98319061e4022af9d015062642da684c48308ee12246844d1388d611f468955f18c561982af7cf3d204a0c6486c543f8a1a1594a1f55ed882e173c02183d6a99311bca6455eb8b965002051c10501460092af4c5030b0151b623b86712bd21dcc26784d70af651b422755e9919e23444259287089e13342bd55e79d063fec1359094abcb185439755e38e5e05d4af0c0430b9e105c1ea4fd78c62175c13c86649fa33f5c7cb86ab1fa1577e13b9512abbb22844384df7801e007405f4def8baa17643b34ded9bde086410682251bd937be6f7821f040e37daad1d5dd213137bead18deeabbb40841328ea6ab8f571c810501da03a097c75055db867e57660838308ab7f5764adf8e7904c239a2adfc2632b7d5766751901f04be4192aebc00b003604d2aeac009002a04d2ae9cae3016a3092ae8c1690111573e17983aa8c0f13f430355cd8f7621daae5c1b10351495627e9254ab9302d407e55c79d4e097c83355c5836e4dd2ae1c5db03dd570605980b7160956fe1358ff0ab7b011c0f655bba1360d0483e55b9a0fa4234188830f061a42cc78d952f200956de3e291ed031156d63e8857aab6707340e88ff4a05347bc2be4e6d9cda40a41349002ab6340147378269205556be7ed82631f0d56b61868f62ab57462c31b95a9a28e1522ad3c34f207d5696041807d0049568e1098fe0ab433ebc1868f56a17308d40f64fed9fda42e483b8259201142e612e82611fed402e00d81389fdb415c82582671fd93c8e8959573017d3bde85c8f2320160c7477b4f2386360c6479150b9a1723c7418f9006ab3f175c0f7559d808a04e2acdc55d017606420c9c0b3185506260c4852303255666242848f1525565e28f857a8e4b1c9494955958a9e15eaac9c54f090615eaac8c0c51cbd)))) (q (q (ReplayFast.packedGroup 6 0x5bdabc2c0cf2f0a114aa32c0cf08f25fc42bf837d10d61e248be81630cda5192bfcc2e717bd5fde1ab8398aed75dac43b57f5891e53ca26ac19b033a14bc26a57f3891657a2bf8c4790afe5f4c43557ef86ae5ad234ac69508c95fb608c8606ab2f14a442d55278f86501a8bbc479019e140c44c83dd10d6565c0b1917690e721cc40c48c7918e205a946d2472519455e1c18817103e455c92392872a4e1352bf5c7372fd30d5c91857e785325bec1494e6984d239a2bf2c7210e6148862a884fd2441301603a8c04afc7012c0fa57e18c1a1cc2befd2a702b53b4639b87509c5338a40768ed0afbb1b848ee45978b2e1bbabedc77909ae560293cc50506be49e29dac06b27695f5e1b08bfca98301ccbeb517f891e53023f1d2870fc655bc291917eafb3141409f83850e320d4c956852322914a6638c9148883f185c20f407980f24a62bebc36102c1218e37186e910c55f56308872aafa7058c8be80cf27a306740cd84d927a15f4609f819ca9db12a4a7657cf891e1602b8ed71d10d55f362a891dcad8b074cb62407f80fe45aa8afd15f0ea15f2e3df882a896b153425a57c9895a12ac18457c78c8e1d42be2c64721f55f0e043916aaf7701ac0ba53bf891601d49df5465af765192be0c8271105519623c9464af7f033cbded4652f77136422a55978fc245f4425886b2b2e1142bdcc42928d3033ca3452c789d6053496354518ce251449dd417982f2067aa37c4e328dd5ede0a4812702e15ed63388b16af67045c25c57b1822e4a8abd7c00f004204cab86c3712e195eb6419886eaf574a3c265850b23295ea61c28ca0af4f00342ce83048a4f0f74293885caf4b48ccbcad79507315e8e025813887af01341eb57a185b20e6abcfc26b1f295e76244886b2bd15e6e43487faa94b529440f579987062c423f6c04b03d907763f681dcaf2f05141bf819ca5df4bbc9475795903247b499457938e1a4702bc8c11b27915e3e1059620a4ff1564969811724fd2bfe57f8119168d4c063869300af1b14e43c1578b90da47b4951578987ba11a420157878baa174c9445785909a1f940cb57838cda522abc0c53924c150e6bc0977128725262bc0c55f0c9a5dc4bbfd2f90ea15df637084c8a28f18c48a3577b8c7e5a2c131826920995ca62ab9728aef321cc465577787364d5c0c751ff82fa47fabbacb4516560f0459b5737995a5cdc65c5773810604ac0b752f586fe22a60a292f48b2f165c45457718aba5dc28a8c53722a15dc605d818eaedf167c012576d8b7e0772628c64518a15dae410839aad7f5afc35c576985ae0e6abb3c0b3031d5d96ab980c0aec710fcb96d72d0e9501461e7925f2ae6560c0285273a4e606622c2c5850d0a125429b853908ba13cc3c057618c8a157c05a8487031e5ace3ea87d910822314b59548b88d2522a220c42928721102982d3050e9d5d7e2a8857caebb21a43f8575b87220dd47e057598d2e126a9d6c55b27595d5e34486cea957033c21494ab031d0b7e16f839ea87702d4a1d9542aeab0b741ce575387ba5d02ba8c55509693b4e7458e0901c23b4aba0c0cf08525d02ba7c277239d5d362ea83d0ae97156ca9d57498c923082979d2f303355d1e28884910b0d5d160769742ae830674a159740ae8711bc8ae574188de1142223d72d088d52c624084292961470628491c0ae7f14441f48491083946d61dd91b4ae7b489c3a6573b8a1255cc9eb5739816e3ae2b9bc3c119955cd640d839cae67190c9e45731890e02dc3248444a8b30b9c61045858d0a1254a2c85850b0d5ade2b696b6ae5f496c3c056b78852033c23796b7032e134c41f87dcae5b0efc3709694ae570efc21f572982324882b93c25920415c9639b8ca0901b1fd440682fca16b011cb70500fa01e42d41898f26ae4717cc0fe47478b6216b41de8746ae4301dc520571f85e60ecab8ed2470ef15c6e0398ddcae33013ca3857178d7a1e02b8ac0751bd55c4e02581f2ae23012cb71570f821e5c360ef833eabb7576c19c570b8b4216bc33253d78a1247049eb966aae13104c92f83d4ae0f1924b82c2db016e3a22aa0c59d2a815c0e3188254889307340e882928887110c28f8448ae030e1466956ff83be0a4a9c0c1df27014f1e20893c6adfb17748d656fb8bae07cab7cc6310cc131463268c50adef033c22856f580ba0222b79caa307822a32b77d6ef1f695bc62ed82831ac95bbe77781571bcd43861428666a1b7421c86d86a521c15bb61868f20a1cf423487386a521bd5bae2e985d509955ba617483a8adcf0bc41d956e588d65652b71c5d703e95b862ed81f2adbf01d465456dd8e7a1daa4bfc2f112fd5b6e2969132adb30bdc1d556d78caa16d2a2bd67d03be515c04556d5871253a2b69c2f1075d5b4632680b708895aae24996aaa8c71084a31841ead9f065c0658464ad9b118423283e909415b2e17483aaad9319343a656c7890a5652b62c1cd066d130e28584c2ad87497c0b856c18d6e5afe450881cad7b0e045cb5305a60a0e6ab5dc511092248a2b5cc2dd05ae2f62b5bc429019e065ca158450ad6b0e0c8f2852f24655ace3a894998a425262b58c6490c9a3352623cc4716e55abe12a859b03e952461dd84a909f1425e26f84eb02e10fb6271949080d30fb40344e2f9c7a38bc1338e32a123424484b84b31e255ab602e803d0119) (q (ReplayFast.packedGroup 6 0x1d041ea92df0cc963569279236b1a748dc43798d1a54a0572c67c0e102b54d669ac8b64b19b043c8e0409d813a0302c65c30d2195632631298a5012e46eac63cb7907822dfac62c23b02dd067e292819eaa6f5ae461082d305b62ff28c8d191017901860a68060a7874f0c7a74feb84c63faa9e1cf7704be3922963c1cf03a20b228f2c149258d407e1c1817d0e6e48cc7fdc4db23c93fc61ee85690a0e128c08b85592786056c37087c30f92216c41d871327b24d4a28ec14102ba04543e187c510b647b4294851d03191b667f895370db2413a7f8cffb203e09747f858c38a1a15942f458c1a6ee02cc3ed58bfa1aa40841019042b17b06140d358bb801a0c22c5cc23712ed503e24083c1281d19f633e94a0b16f58042e69676b16b0d5c8f353418ab24d02c59c47b2ffd46e60d991b8b163146ca6558af8aa6476ac56c6c1306162ae01585bb07fe12cc1e498a9af82180ac53c281217162962e2826b2bf921362b1884ca7c319c423d873727c222749ddc163248e4eec26bc4d70ee55f1e2af97c6b1470d8486a56d3870e5b4ac50c445313f4e1c3a9587f8a26158c1b696a30e0661fc2f45841b08206b23dec55f0f79627617483b2b137435c1d0908ca627146c98958998cba25eac4bd4a507356256923923eb1271b849b9589183be51d411f588987060e6c9708816909b62249fe44578ada212442688330fca115a9b2d3652c05623e39b9886b11b0d9408a988b8e320e04bd258898e7a1c7cb8b925d0ec960c68fb874328f5516e38f945b2779506ec18886aa51b4a34a3b5157902e455c45e9247099e506a2f4c7690e561cb42f49378b10f0d7c9185885a1f640841309066a52305f4bb892910f9d620e282815c91530d5c4545881856206ba92fc56124be4f5ac3fc7072b2b172c395453188d65654298886ab0fb070c0d4587b85ca20243c99616a36746cc12557218e3e1e1ab75d6eb09964a3c285944c8deb171c37a4c05b0061e22543ca8700e63012543d721150d587e312961eb0f310dc1fe83c6b0ef10441e851b98a2a163a8d2c2570cc91bd62599183234a1bd23cac4b30f2a460a0edd1b903b521ee130887ab0eb38b40918e4ab0e7119424d564585125912c38c0bf013a069ac37c01300160232c36cf9b1d92038c72f586b8d4258bac34c69f2c5d619e3fd880330cb07dc002824cb0c7563cac6841cb0c33f047e383a11f35617e2a381aea5030d7c94052d98a0e4b62c2ec183034d616e02e962aaf7306dcb01541fa83e529ab54c16322fa05f4bdc44418aba4704b4a810f077e11040c454a382e6528c0b7476f88da5aa2379c28d2ca1194613086508247040425986d702461dbc37957cb82465f2c1e54f259e4a0c6418990ba9e4b3cbc1868f24823f040408f58599de6615e1898faab0ab613ca3184a0b0a7408479c8313217d614670c83ff21e5613e28b8513094161362178464a2431a943559120a8a311b4a28584b820a061ac24c6713061611e0be9258b08b47b4436857e83e7467c0f985d10841610ebc29827ab9a03e28f9d1f323813d6ec138f5aa52b06c40a5871f2529610628d983f82ee05cc02e803f01455dbe0e6976f03e560f6020983b8ba207cac1cc4ad094e04e2c1bc38707614fce3b193f2aa93052c0d89548ad87143c09696c2b06b1b6c1815713866a5c4ac19c5bd10fe0f1c41387f4abcf11e4bde4e69abce39a2983c50f260d014628580509ac706dc45946398c7209526b0cd611ac6152292ac46724a9231e39b838302fa49cc1cd84db118d60c60b1924708a55f56390871d0b6a47c4bea582f8d0a51f2c16d6850e2160ae1918275303a0c1400d96aeb0530864afe50139ff2404c1068fe29eb73d3c7a982231eb53be677c8317202d579ec1495e704ca3a8ac14c26b04ce3a0a734d01f1cd2579ac13d827043208547d958279f2608747c545f38be652dac12c73d24e90d5638c8354b0470bacc10d6590d9d1ef608a8df282431ef4090497b86e225eaa34c16322fa51a2bc2c54f090a15fa298c5690a9e14c2b79d6f3152d3d267a490e9063240b2a0ec10502654b7625384ab0e21136630e80872d75114e22a845309ae507222bc529033d06760ce819b09b2136c296852f08ae4b743bd5323885211bc067855d016a05f40cb97850fba1f8440a87b72645607e0a581b303596076006800b04ea09542d58304b03700a42dc843d07fe0f1ac0cc2792dc54bc61c092f1247d605e1bf8145302b05f493958138e3e5222c08c2e3261a4c0a912c4ff2449603e1be9258b01b154c2be580b818a4b3226ac38309a9602639e869728f55b3e09e84f52d9d601e38f94dab00b0d5c1ca58038c26183494944d5a48e45f426a5801994219c464e57ff82c645f4bdf57bd8aa215faa15c0cf22fa058cbe9837d0f0e19b4bde408188f25f4c435942a80d3020403456bd86fe5af2990c389264112d627e84b4a94f13fca53531ba63a4c6a95dc50725753c8e2538f22a97f1594a5f566d8abe59b2902c5512409589e0839626ab730c2cadc452588ea14926dcc1411b71503e27f940ea67f140499f54bd89fe52f29e1c501278548662349218affb1c7cb6a5453a8a61e1abfdc60d0e515fc633f9262adef18742104be380e62f8a8afc55122bd50962709424a533051494c542b819e11e4bf885810a46147c266819b2856) (ReplayFast.packedGroup 6 0x46bc1ff864d1f0217440fa8f7b06160c8c0ab81231ef1225631f99270f423d3412b964b1f0216e4020863f217231ec11a85db0bba3e147bf8ec30f22391c191832f11293b0ec3780be9bdb178402b98d8915f178402a98d88f470404b27405380f6014c0638ec28f4309847c3479984ae570ca9785db2a5a534c0ff8027009e01043d199230f3262e411488af1f063bbc7e58f972dde3dc40e48097076a015403d87a10f1604048c38fa6915f098c7708f7f1f023dec7b283ff3036055c02a882f0f4e01ea3d1c1ff04ae38b4c908e591ca636d4c5c82290b86395c7228e4d07fe178402a815700f61e8c3d387bf904e219c1e386490c011e463df8e4e8de312cc7e645b789663f2a092c5e131b100a63c8802907b2095c37887bf0f32010411a90b918f664948c7830b065e0c8c2db812504c63e147bf88959dc23de47bd84b3116e2252092cfcb1fb23bbc7d38fb5006a04923cccde704c6376a378c02907b2095c2eb8c7b1bd5049625986d7020222dc37883cb115e02ec3cc812498f701046f6402980521e467c3825f1ec500a61ec825700521efc2eb879100963db23c8c02900d63ba47d6816f2df900a63c88c7b2e320f6412b8a8f005251c439586c9317208dcb22836d0ccd51c62eb875f066219a4598c5ab0e2100a61319719005201ac12b8fcb16620cc4c5c95c32dde3f3c7cb81ff045216f47b885e100aa180caad807a9663098c77797191f962cc47ec4a8f84ae2a3a3c8cc7b2e320f6412b8f7d0f222a3e8d6832f0b6e175ca3847919ef63df463d97191efe00a403583d904ae3b840b781572b0a1e445478f84ab0b5c647bf8f832b0a170c19898b92b8607fc11493c49edb5c440f8832904523e7c7d683431ed95f06b028602adfb055cad7c0b701662862547c4b3016e2a3aac2c06b02de3e0c7708f851ef63dfc0ab843d09662a3aa38c257317200a402581ed03fe08a49e282631f9e3f2c7cb8f710bc2180c4418827016e0f1a9e2cf831f023dfc7b2981b07fe1784c544c7b98f6176c1ec82570e121c040f783790f7e0bbc3334c7b87b2095c63d87bf0a1a4f14264918f009e50dea1b872aa78b175c02581f1046e1caa7cbcfcf07fe3f2a63dc2570a1a31ec2b283d904ae56bca78866698f75eacb7e92888f7f3efc1318f7c8f23175c198875f2b86199c33481ff0d3616ac3888619095e4f147c045bb8b76391c12c8e428b77099412d8f4c87b364a472f803104b63e1a018d929324e095c7bb8e4904be3e347a785d7235a3b8c01883d90ec6199c334869b0c563e5cac28f990f7e46548c7804f28e20fd430d81ff2dc612bc7c9830b064616ec2ef8f890c021b5c3c888828f7f095c7c6825f1e9e175c8d68ee300621d8c33386692b0a3e642d58f8f09665f0405980b7235e20ac3df992b03ea31ec0068317060a3e22c95c30b064604940808f88af83097c7a78f8d04ae175c8d687c0ab0b16ac34d83312b86649438881ff009e010430c84af1f1e37747c993c58b7a0ffc1e484bbaf8216421ecce4904be3d3c2eb8f8d04ae0f643af84bb0b5619a21ecc2570bae46b477195852dc60c8c7c48f8b32560f649e29194b2573e64771992b1f1d56167cc9585009e3e3c598c4b3016602dc59844bba35a0cc4c928711305a12ecac1592b8966171c45b80b7235d64a612b80c4b24f095cc9180c532416496198952cb247648c13482631eed648e7c1825b1f2964867248e5904ba391a8c2c2dd267919462e291850ca1647e1cc881b323b4a949405773a90a22d2a5dc14b2ee645a40bb8173093601f409394ba96e30d945b8591ba31e1322c8cc50d251d114e3f288d30fc2212c067867108a55286288849129fa52829e8c8470fba4f42c8bc5c90792427684e81d8ab0b013cac2514b86fe0d7c8a559158a3605da0cfc1450e320e140cf591388525b42a0dd41b29c954ee2af953ab223154c05982d731cd12de08b84b6b21f0e0c99d571dae3a48dac86c5610a121c24b4a98df27614e1e9c38750888f1f543ec8841118a1d443a6852b088d642ebb8852f2e955ece2ac97b2a7bb214c29793dcb2134c940ac554f8a5e063aa29d54f28a5641e05a96a90f625322b74c36b2dd164160458e20b20700f404580130181508e1df9422b203156408b818ab1ff187421158fd8a2606d42c758fb8e3e46fac7cc1b526e963c623a9404a40b157405a9742a3b305f4902419b8abe0e0c0be88c7203e481cc7880e3063a47640cd549daf0a1214a4e58f78a2a158c2c38701287e4d3409698f5a78e1caac79d17d297125ee89e897ab1e305f41c1818f0f9e45f492394b909b64f9ac77c16f07da1064b00521b8e564da42fc921ab1db1c8438e913ca6b70b4c9ad58eb810605d2983c709260d63a608792feb1cf609c2bf58e5af7603ea9b2c14b03664d92a55c17d016a11bca5558e3ad521f3aa6bc3890a36535ac70c3c12f115cd695297348f731ee440f58df8b9e1ca2c6ec517271d108e28b8422ae27176cb8958db89f2103c0bb578d8e3e5e348ba58658bc6189cc3246b38c8a1aca125c7f3232646042c9824a89db13b427084f509ce549411d840f0c3d63660fb96050bfd635e1c680dd0f12150c2a3846509ea06ba8b4c08722d15e4e0a4812724ad486e1f6946f021e01ac90d55a9a31618c4ad443d586da1c342b297932d2a1d9c3b481310baa))) (q (ReplayFast.packedGroup 6 0x11cc928fd31f6600bc03583bf1dda05bc0ab831d0966048c7d283230975048e25985c3024504062ca802f1f82170c029826304ba18fc12b85d1235a1e64c908e4d1c5a62e40ab830b06620c8c72e8e4b096661d408087948f33095c2e891ad005e170c023965129a6649411b830b06463e2c7718f991f12055c25981238202048c3cac64d2f951656013805304c6097412b85950f2a37746da96871bc91e5612b964b3252395a0e4c8650ced009e7e0805304c609743d08257004e0ffc0e48dc30f2a03147244795865e629c0628db48393009c1ff83f51f82014c12e87a103923b746e58ee71dc608d402098a7011a0c8c02f8ee50de70d0c76f41c98f42014c0e4802704ae098c72183ff1bae0fd42fc803d017e004c045860387da58020e4c63f03921e649d144bb8f82297a0e4c02707fe0fd47e0805304c6097412b833103923e646f484bb1cb9072601383ff07ea014c131825d04ae07246ef8f8b1c9a12ee11a80411d8507262598fc106460c2c01c802707fe0fd42e1805304c620bcc948db51c9608d445b808f079605543269874804f3f04029826304ba1e8412b802703923d3c724804723426494185832f1f321bcc77141c9804e3f0402986250392095c2ca87bf008e4684b7881f106160cbc1918599097658d43ca86031f520d0c7db46038b860ed43798ee51dce1b5c2f0821110c112ee2ca8fc1004e1efc8d08323065e0c2cb7886031bbe12ec6f446038b2a3f0401387bf23420cbc18596f10f46180c3ca47a3804e16543df96f11f82468419182a70f463f147d483411f6d1e8e01385950f7e5bc47e091a106160cbc19187f50b8612ec3d38f9d104a202c3d147f59de212ec77347bf80a63f0401385950b86098c31f82570f7e1e640f698a703de3974004804b1b6a166471687a7104a1fcc43f81fd1c891efe185832f066238b43798e5c89771bcc6e58ee50dae12ea3cacedf0de63dca377c82d0ddd180e10987948b2b1e8402982633252390a013c5c300a6098c3d0825703fe1654013802f0f7e1fd42f087fb1c86031c3018ebe8ff71efc3fa85e103fe170c13182350c0622523dfc1ff0b86098c12e8f4f1bba08ac4568f670bc2180ebe091808b2b3f04029826304ba1e8412b86030b2a17843df8f4f1c923d9c023822b324a3e2c6ee8f9909760c2c18e831129a63b8c3fd8f888f7f180c2f085951f82014c13187a104ae1fd43df82291ed6391402399251ee612ec185831d0622534c76f8f690ff7167489447bf8f42180c2f085df0ff5180e0ff8fc10b86014c131825d0f42095c3df882b1e9e39244568047112a64947cc98ab0c063b8c441832f147d20ae3df8a5b00a6098c12b8a8f045239144158ec0951f1e843df8a5b1d7e0aa47a547bf83fe1efc02982630f42095c8c0882f151e08a46e1c0c51c852a3e0628e448ff73d2c1558f5e8feb1fd46ec82291bad1fd611782351e951efe2e187f50f7e1fea52dc1ff0f2a014c131825d0f42095c44a88ad046a390c75f8a39807a031a456c2571e9e39247628041018d225612b8dd71b6a370c415c047018d1e562f083ff005e170cc19887f0c92581a379c0390b861e9c37a8795105a191c2ca86ef910e17f225dc5c3005e089c25d83c70c9a192437791b10b2112ee415882d115a221c37786470b21014e7bd80531efe170c25d83f50f423d3431f8257112a296c7c28f7d0de607b40f7804b008217447708ddb20c63e0418e822702ae28e252dc2570f32176c37981f1008e1e4244acf7d03fe014c7bf85c309760fd43d08f4d0c7e095c379882f0f3262e4c5382291f0a3e046ed8f650bc24f1430198ab1c8e220c7708047147d20be31f99268f4f00e48c146f38de60cbc01c8ee080a71e847a682570bba013c8c781f51ef6014c6ed822b0f4e3d92029cf7b0f423d3402782570bba463c0ff84bb07ea18fc4178f65045208b4c918f771f0264843558f7d0b2246b44438ee10f4a00ac0ab8052905f1e847a6804f04ae17740fa87a786863de41918f7c89771e847a6882f09761e847a687a7046e3e041148f650bc222542dc81ff0c7e3df46ed83ff005e0efc12b86f30f323e1452d804b151e180c7238883147f209c77446f3865e0cc47708f850de6460a3d3c4bb0f423d3431f8257231e3dfc2e187a71f021744c5c965103e21e44723804b066210f47708f850de646ba3d3c7a11e9a095c3d3804b03da0cbc7be47a7912a376c3d08f4d04ae463c7bf83ff005e170c25d863f1dc21e9c3c88e47087a606c51f800d0de6570c0f78f850b3a31d418b83051ef1296e7708ddb1ef605bc0ab831d14b51bce19886f2947f463c7bf81ed324a1bce7c284b30de51e9e8c78f7f0b86011cb7881ed1f0a12cc8c18f7d0de70c8c7bc88b71ef512ee44a8ddb0f423d3431f825732463ddcc9080471efa12ec379918f03da3e047bf832f07fe08947708f7b02de055c51f44bb84ae1e847a6863f324664840238f771efa64947c285c1112a376c0ff87a7235a0cbc2e885dd1f023dfc1ff86ab09763ba601783ff079212bc09c801b23a11e9e3d08f4d112a376c77087a7105f46547bf47a7805607fc12b87a11e9a18fcc919921008e3df4c928f850b8212cc774882f0f4e3dec0ab88b700a63de41ff83231f021744a694ee98056095c3d08f4d0c7e648cc9080471efa64947c285c12306) (q (ReplayFast.packedGroup 6 0x149e90081b3149248040da8c2103660d7c293859517b2023c3f0c0731c25165638085632765149e90081b518420d7c3f0908d24024ff40da8c2106be05043f088250b2a25d44b98c3505c6141c96c8c4b0f861e7c4268495248e3134621856b0e32149c91e4595828248040da8c2106be045c96987c523da165407681888b2b48040da8c2106be050496987c523da1f0c923811727fa0b8c9ef8595186630dc97192fe8b2b119c289933f1fe21652412cae515d6141c03a92d90f9220ec84682e315da125457398e115d11f860a09201036a308416787e115ca37741be8381274a2bc23f0d201036a0b3c0a08c2106be03143f08ddd06fa0e049d28c308fc330cc05a8e9a87ab30bc81a87e12b8a0f541c8812311651f864159035185e30840dc814506fe1f8417198150a2a158c2c3846705c60dfc4128ae924e24b84c048af0904b0b8c1bf8a552fa62bc440b9679073a0d5c57047e18a2a158c2c3846718420dfc4128b6f26fa125460c97d3102e46143f08bd89833308457487c7316a523c60c4b6f98420dfc0a2981515d9209628a85630b0e20942ca8b6f092a1f6c5764b6f8fb62ba2412d6b90a2a158c2c3844b0fc24df441247e18896126c3f08ae50ff630ca3f0c0cf2f2e1f8442594b115ce62d4a478c1696cf158c81d4aefa64a4b62415d035185e2d9c4158c2115661f1c5778b6f018a59a4a478b6306ae3a6a577c1b915661f1c61083f50d3663dc5778b6d06ae2da4062966916c60f049b38eaf0c2a0f42577cab315de30825b3d035185e2d9c831882b0371420e1718381187e4a5a831d5c515661f1c30e98b10e661caa81dc51326c140d69008c2ea0234cc45784f81871e5af47e343d583720f547c04a8f80ea2a3a7fec2032109165ebd984b70b8e165a7f2c35f31a93f4e38484c89f970efc9024fc5b1b61cba7afcf5f2f093ed61ab98109f4b02d4bc2916103113e8609784c89f3b4cd42bf4e5b8a26521a52ac47b14a9394638491c0987f491c0b1867108f65f6a61dc46f320d2bbe5b782e326b116262c4851526ea3e740628c25271a397c3338fdb016a2bb43228aee94bf56847d04a5587060672229c46d0c8a1cdc7688671277622e20cec67108a6033c0ce45899f3a297c61085111f4a30ec5258a0f14aa158c8f5858914ae2934062867105c602d47248e5b055e394252aca4b0d36199c52a8645187d3e9ec4a88b8987f283cc058a4a98774d447d28a5f0ac63e9c61d92d1187d30ee6108fa70d36158c33385611fb63f04322837b1876045c1718ef31f360ccc7d9d3af05f53e9e34d85630cce2bbc9cb8ae69f4b3e949c68aec9ca30e047284fa5a71a3eca52fcf9d14be3e9c7d28fb3a5a230f27d2cfa725a23e94a238c4131fa124461c86711fba0e1ca9c8fa985620ec27d3cfa715cd297e1c88a5e9f4f14449ba83911f4d3e967d28fa915cd3e9e5778a5f1f4d3ea6288937515de4e347d3c667272e2bb27d2cfa525a2292a7d2cfa71f4a031428892351cbe02d46208c3b2a2e49027d3c7710a224dd47d2817d2cc13e9606296691cbd3e7657292d118653e5e24a858e9f1f03147294ead9b7a500c756419f819e067a7c3cf650e552a3e1b28a8e9f0b05f4c7192fe9f0306e41c888b29ee7144c96f84970c2e492c2b0872b09e63dca7bfc719028a20ca7bec50725713deeac1952c880b141c03a84049ef3073c0e6823e8fb7157405a817d0fb644e27bbc017003a037c9634f738836108c2ec94ee9ee313cc38e94188be746a42f9440189fe0f0423483dd08013dbe3958131278d3db61af935c9ed706dc7b4c3892f193d9e1be87bc9ecb47d48e09695009a4f1a0ccc17d2546475c0cc4f5fa2c2550a7a6c17d1b874ddc6e187dc9e9710642504653a912186417797d50ca619fc3674eef8a7218f2776c7210c121cc2774c3312b853b7e390871d1dbd3b867709083207608048084ee19dc23ff41048fe49dc3080c10a90348e6713dc89d80870e6645aa76fc6d529a21b4a762d27d02b53b0e178983682471594253943f0e024d3439585f50772173c02697af09de1c8438e941d0b6a4de40914ec1abb20c2419f800d2cad3afe38194fa9c8f1c0c7234e5d807e50c272bc09b2249392e2b2850d0e024e82723d4fb0765391600c802302a652426f4c50d0e6137960a08ddd86be5cd496c4ddb8e3e145cc0187309bb340f410c902e9baf1c7cb9094d90f05372e38f94d69b8747b4aa14db587824862622c04d07a51ee6ae487b907292a3e08c941e94bf4e3496f85611165296e2828a3f8282530245bd43f0e0215946f79408915b06b40d584f70a8e553244ac01f0046061ca7648618aaa503a417d59f2b861d9a415c1b516c9057e904815e904b2bb461e8c450ff71574a5547f580ea3fc23dfc1b924691e9e1ca924d29c91e8e24b91f48f431be492d4799a54e4a023cac50707ba14722cacc3d092a30e225dc1452e81048e8cd876480a7172c35d86628063173ca2640278f423d8c013805304c6097409180311f1e394c12b8047324a5a1c39540318246014c12e8031009e095c2ee81f50646463c1318229018a393472583431c89048e31f8257018a1e42015c157005601ea080c5e10c0258148c040278f423d8c2ca80271f82014c131825d04ae04047c98e571f66048c8d6832f0b3a46841148f6f22520d0c7d2412384ae) (ReplayFast.packedGroup 6 0x22c47e89e91a96277247ec14106be1c642b484a30a024b4c3e1885b07ba266a238c7c1036625f44d1847111fa06cc61d88e288e346c438f913b1226238c4d3813d05c60d7c238839e91fb46c449889f911fa0b8c4c68501203b0d7c98a92808f8325f490087c1203a45dc504869b002216b400f859f12620304330921d13e145de1c6978ca03b1f04008801f018226fc4d7899f23024b44a6888e29db3244c05a899e8f8348044d189b7122648fc2af88cb23da205491387c1133d30ee1af908293df4b4496c497d920e2654008801f036a03044cf92cf122525c6008801f0181114e2ad8452920f10744d5447192fa206a22ac5032916058ca18441d9346107422a890708e2257c4f7854f295624ba238c4711286267c23c80812f7a21acb54897106fe245a4b8d7fd137d11c6238873727f6250a4a6c84111825d2a483c4550032007c06f857713460ee41dd8ed90932145c30b842100d611c43a48479120e25349c0854f09fa24042bd80b510ee1eec07b4907877250fc3a4847918765394483886b10ee247cbff87bb0cda03dc07d80b3059e532c4b84c3ba51630ec4f44907987611e4a72886b10ee5ffc3dd866d299203ec05b82cf2996241a76cc3b9287e11e4a83901d019e3b644cf89a70782266a80ec7490772004400f894d2702252c1e080c128f22402238c0cf128511562bb849d0032007c06f89a308f253044a1441d883a293cab389b7083a0ee4a1f89a7133e153c4d1847908aa238c9d4886d23da11c44ca901d1306046442b891288e3267c2a789a308f2115447193a910de4a94ab389b7077250fc4d384fd22ee4a0222ac9bf083a15d42bb89a30a36052ca488713278a2654a9f838110d621dc92388210ef2461433689670c3250241779528883b268c23c8577077200441dd8019093a26bc22a8471133621c428b841d083622842fc861d0112259c8c082e1261e26faab3c9a30aa2267ca9f886d23da205491389130f830ee405a92052a860624297810f0e9e1b8425987c1134d556e2a79642aa2f043cbdd54f78c324e0a8bbc117122511c61dc94e5134e50fcbde89b688ab15dc4d789a307ea127cab388e308aa21acbf9445587ba11e40b194f708aa11c433895170a3e26fc4ca91772ab553de92381630196033c4a191812a9226fca7b8994aacf0fd423c80110032055403a9904a2ef54fc43580cf22ee135409e9699137d54fe23c83b92bce54faaadd181128554fea7289b7287e269aa8bc66d0ce2506c4df54fb86fa52e2a7bc3812b014d4e2fd9352a9df0d7ca8d4efb8a0a1e624c6c1151df62632a76d3b910d953661719816a613154c984520da41a1d42386c56507720044011870d0989535e1c595caa9a3004400c808b0772008c00f9235026a534448d8851078201d46f154d1a9a2487c4ee54d1822e02d471654cb8cba1b3a386d2890e1a04ca491c3b923ea442c1e08922a983033c76d549ba0ce426412e90faa90f59aca979694a8ff15cc2b1873d26c62252a38c07528e2145c4e0547187720eec03580752dee2702a2ac517299540761dc80110b5a007c2cf943f2d461c0c1b6989929ee502c3958e4704aa07c4363901d11653bee1dc810f022e3f4c4fc4ef9a54a620a77bcefb1dee0c4418a8ef8a86321acb72541f87125b2aa0dc71f2a7d506629c947aa81f0ba41d85409810e1874ab353c583623b0a9d7d47f29714e061dc80110046007c00c8953287e5a92501ca03124e157c2ac9296940715445015359855e1e0a9a3c3872b954cae289856f26554cc609f96b6a6571c7c72253258e3e5e0297bc6ed2455441e33891069407154c2a6928a93ef0ee44fb943f1405496e38f925b22754b660088023003e0064428891f123605041af850125b201d41e087c910765e22968c4972a0d4a5e1dc9296a57364743e9529793fa50fc4fa528b87720044011801f00322144a1f892ea4fb1b84b50525ba74a068c90051b187720044011966b2d2a1c2409951a98a025ca28c1c11725013f4e2868fd2a303052cb4c51618e123e8280bc36b27013e862878fa09df73bdc77d830f0626405a89dc56f0a26524289cc239307942e608b8f38a0c713fc909503b82fa5154a5c50358a7e14f427c50118a6614d4a924ff1b04e15ea75dd583307539de1408ee89bbb15949444405827e1012626c6ed2fd9312e05b855b29ca1f44436852d102a5b42621c65b2dad30f62b18586987321a44014c35a3364a2a619c04b065e07b260cc5130e512dbe91b8115293509d613a83232d5d2bc615c83aa95d7189468946798c4e19e2570c0e31dad057e27f815f294d20d67408e6704b239da228c3dd078210a4bc4883508a113761ee84dd2f11294e09792f6916f22dc1dc943e949b5d7c26793e6916f143445b4a4b9d8225d69a3932a92e757cc795484d842a40e2415c6712775209623b86712835149e012948531790f56617852707a9165606e849a8a4f48049fe81b503663084293937d092216541af882515da2ba484193df15e1209690081b50366149c9be93fd09221654610835f018a209474d93df202120961af8381104a0e741718c2c904b05041af88171032206c92391ed102a4a9491e92d30a5e20948418c4b187a3f2ca1f4825988630e4c74934c8b2b03146108a0f14a6292c52682e3016a3a2c9ef8a57070219c475582af1d75))))) (q (q (q (ReplayFast.packedGroup 6 0x451c2f387110efe3e144d991889f0b0ee4b4c81652d091dfe3bf873d07620eb417483789df33f9439e8c9e8efb1df4a838fe50e7a045477c8c9f19a2536c39e8cc3288e2e5429c85130b0e119c7c28cb8aa2b166429f85392af24a2400a8103079a52da77cd5070d0e1a5c39e8cc319aa11dc9db8ef910dd541e39e8c62a813154c44c4fe58e7a50247f28c62a9c7376c24f52c1821e4b027f2c53928123f94a71874306061cf41c88375217e53e462f85512a0e0e348778c6106826042a83ca4f29c553e60d99602a9c75024a7c94e32a0e502439e839106ea2bcc3a18303217e05f42af91e7302e44fc1a187dd208647b415f8ae1031d541ea048b74a9c71cf41c8837521dd3f96a0494e30a721cd42a3950715e629647f28c5eaa0f0e441be837f15e62dd452c8c5f0abe0d7c0a0987d246e546c272814f10da3174a8c9578a9c71d0c181873d07220dd4a7190bf2a0e0e34b9090ef05c64264155834f2085541e29c9175072206e2a7cc37f16e9538e28985392812538c5278c60a9c70e449b054d5837a3f02a68c1332991532e38f85132d42173439854c9a17e43540d1c30f1e7104ce38f87430e8a14fc29c8573026e5ebc28681330bea1c142da87312a4a375c0d19530a9830d5c86a54bf8e0a4702099c02300220ee40999684a9675ebcc2954ab829606cc0d4548b869e42fa439c87325a951fe1619042a6f7157c39a853923da489c0c6937b0e9d51e63a18302a8af467c2ed982ca8a7012cc1d543b8e62580428981bca86354941f954098e7a0d5c1c8837521a94fbe09b94b2a7db06940df53e58b9e61da9e1c41328054ce60f8800b2e0512a60e884ab09524ce29dfc4a72e314ce63189338a77b0834b0853af895612a4a6a5381901222142ff531b8a7e13a43c05315894e12b4bd1530f8bb61cba97bc5bf040e178430052f58d82555a84ac6cd0b0d41762f196172f3619da718c25704ba39e48d68e30a09f42547418263209d3fcebbd968b04b6417273dd77b210d39ae735826504d2096c7f94e6b9cc239ac12c8e7a9cc309741338e609aef09941348d76a5d74654b899288a5b30c6cc6552d18916123c686522989fe4baa26ac4d510d5146628c80872451342e243848f1a154b3e29b845ca4bf497c757910b0876443292fd25f222e10e475c525f886e10f4759521f890238728cbc5632be1457e3139621232e0932826c10702693fbe8af8580906b20d48268ff904b63fba826c26504be41322ddc5bb27850f461e894a931bd387e03a8e1e81f30b6c07c51578d8a555a37ac38322ad00e601c86f49c07141c9df403b8076380a471c4fd11c5268e2ad89a2a43b157c76844018aaa10022a7c54f29f122b61c588aca3e700ecc8b44b78a0212da8e4c50924bd45362e19878a28f1c7cc5b513b84ca60a21e5c5c90795443e12e961e84eb0c8c13a4c198e3e3062029c62b00a519f628097b2885f10bc33e432386466072883c2832d0d40f613e9146a06f538c20e502f883a4c6a809c2f328ad3ffe1da95149ffb143ca5f474789521d1a7f3c55527d93f8e2b195509fc31584b9d4fd1865e012c09943cb80760f2a7e7c7210bda58026f4c5990b4a1c843078de90e213e4e7dc8f9b04423e4cb1b8dea9f273e6c7dc82091ee93b662a993ae9d631214c2148c18aba2304296852b2efe550a460c55d016a1114a1d88410a5e23043a84e43816a156c8f692272a860624297810f23e538fe0be97669c770b8c97a839d0a46207c71bd287260538d69a6810f1c2305140cc4e079dd2646a701c5c92abe07626ffc5c5224d37e613382691c851a4634890b29bb340541348e66844b3764112914d044608846ff42259bb237e48178225207937666ec8e03041608347084e039bb2380c10990849bb30824108820f1c0d352e6ec8d4b202608241088ffe9bb338d46ec8215043a40da71acfe31fc2088c7f34d4b8402081c7fe4b319c26081480c4a918c6247224fcc59b166127c6acc8aa5090e2a424f7c1ef03da166c005825493d338dc71f83111c6927762e295fe934711bcc89499b9fa2266c35086a51f9d266e7ca869d1f25263634b98d692fb0e3434b80dd28a524d634b814b071a0374c6b81af09e64f9208dc51b036251aa058c5590162046c0c5492183be08f2483c55316dd23f627193bc81f302cc07c419d88f60e140ce48f780ea3702478c0110032022c00f80c111ce272448b921f1381131694483350989238e08b93ee883b1074471894291db5a7c8d848e391da241c2b7841d13462654489817d11e226fc47b88e32362269c2ac8921112a1cd447e4921922623dc8d889a70ab2238c0be8563221e23f6998899e91ef244c0be85692b8a5a7c88789a7133e10a449087dd26ed23c648388ed132a10747b5932a91db0e44483841d134605141bf88ed071e23c4968899f2ea6266a478c9bf134616b42d389af0d32441a476c5130ade1c7c722947f122626dc0be913f0abe1f748f68ed9031d23ae2ab92f688e30e1438c962926ed107620e847113551f0605b8eb088e325f44d1801100461f040d991b1026a11c447588e3135e268c008801f25a2030496c8a4f077227c4b39898d1c7523ae0d991b10772004400f88fd11ae23dc47892d1018223b449a88ea91fb46c447e89ef125523f64d7814106be1c648d885690022007c00c92d10182) (ReplayFast.packedGroup 6 0x54c61b5941eaa5305f494f8bf1299b1c7c09994ccaa2b54545668beb02fa4a7c4b3896517c22fc489f917d24f221ac51d97bd22de54665f2848317d954565ed8acd316a2f820bcc45d08be19b406581790ef5543618198350dba4da2a81c4870c8a3f929c8c0b326b51ac624186b083cb079445a525da4ba4e42a76d5a502dd4f362a997672ed264440bd80cb2799538e07d839b01960df445a54d1a9a251ca42bc48529ca047443691ed10ad535e0ba94d182de50860a581bea0a321b4bc2500186e25c3a744ce6b2002414412f8e88908702d43eb88432842550a526d247250e2932a3cc55f090e02d43228fe52a8540b618683112059413609b904d0671515e1d193a4a877648cc90507ba2564742801d43b28ae41ec1869002a8af0c6c1888ff6a877422c7fc831520dd4e4628b871f272150be27486352541504ea0582f91dbe1cc29f1d4750e554ede2af93e2a7335a549cc91c0a74712549ea53878366052c92b5165a2ca529a9bdc51b23c14cae34e962ea613170c01a83c690bf1a7442f5073868e0d0c83952958b7e087c89352218b32591a8afc097040a097c8af5213804e39647c1825f1eb946b62e882370c3d1a6620e95710d3146262eb828f2359403e2a9984503113f96296852f270e111279ed58d1c311c3e387928e9e6b45e487a47238e861d1493287229e633e6c1d190989d77626c811830d218138de2f091b29be71f3c26898f2989b0024a174b6f822a0d9ca86497da0320c3c80647dfae26515a3bec1371e71176608e811514fd15e6005941282673f942bc89950e8626440998c9d23ee1c7c6268c550e7a0dd46ed96010e621cac6498a670a1a144c3708711022a326409b8c9b0bb23cd479883fb2fd915e6bfe81330efa31342bc87df199e25f45c9854729ae29cc08a988324161f149528cc923da21bca718189276e1b84b36843b196d25f64d689af12fa372c539497d8e3e05f44d689af0ae614143de921306fa3324a8397208fbf04ccbfe89ad135e15e4626877d0a72511cbdc8b9314e638dc3de46338a1a46222bcc1332ffa3182099cfe50e8614e438f813318aa26044c1857916ea0e2cb9086330a1a37ca319c1331fca31542bc8b75288e317c626929514b248dc43888a107165c84336871f0d36317409b88e3022e1b842478f3d0c660b845ed897d28aa127a319d3a30d6d15e67f2813318aa1c7c62685790a725ee452c813f18b24c8ca6d8c5a8af331340be8133130626043be855f18be18cc3ef933b275629648be968910d6600c2bc8c568fbf260c4c085390e3e14348c4874306fa4994b904633989a04cc62f817d1306260462e913710d621b48be91ed0fbe18cc9848a58826731343be8fe502662dbc75d8c99201e533c64d500fa442299c28d817d0e3e14e42c3846720c64d0464987cf092250ac64b4ebb9fca1df4626813316de4884533851b032a4cac29c91751fca26543a1874513221c7c28d91890b6a51e439e83750a7e15ccb50943b268a37a475d816517c20d64807532b82fa326c9bd886d2f7a120c64a522182fa1ef444d837d0fa6214ca208c990a1a26544c8871f0e8614e4b908df3a31249925b7cc4d026605f43be853916de5ee42898df30f7a4eac3ee91ed26824dec5374df38efa313438f81330a722dbcbdc85130b0e119c6f98195265638de1be96669be705f4470889b0f9e50aca6d89a096df3134099817d0efa157c5b789a9299e2694286937b10da4c0a5b7c71f16de536c20e4b6f8266313438f869b0e861d1429f857316de37cc71b96890a36451c3199479300651d430f8fb906fa3eac9a2830f027a066271bcdf3189a04cc3be94cf02fa1c7c34d855f0e861d142a1853f0a7215cc71b850d23124dec2da87dd10da376ca8393452d9e34242bf4e37826e552c5374df3989a04cc3be94cf02fa37cc71b97210e3e157c2b98ddb2a0e329c53794ed0af138de3a183a3060653426f9c7430e8a1cf429c96772d12146c8a3863328f21c44a3a8ebb074649aa5b7cdcb189a1df4099817d0abe29c408a8df311360df43e9972110a65104910413396de38dca8181331352511c49f55039356511c4a141339c6e2dbc0998b91252a29c41c597210efa482c910ccc724ce538a099ce3716de313429c97b922ea545408a835b02663c9e1d19666826704cc7934e3796de3f945c48c9b071a38da8c4c77f0e0a1ca271bcfe5132a2644b334b6f8efa31342af8fe50e6a2dbc247857f10da489c3a8864519292dbe5b79295189a1df439a85391c6e1b8437691892f5e64644d251898efa1cd462692951c6e1bb4370838b2e4215dc34d854729c604dc5378115091e462479e845b2a0538de2af874f1c6e230a5b7c943127e372c3be8c4d0abe1cd4514811516de488437094e3171d545653894471451313662695151426244c4878dca989b3134a8acfe51601538e38f85f4a3131074a718f3c989b1c7ca6d8389189a1074585890f2ccd31361c497210e3e536cbfe8af302aa1df44878b0d160e462423b8c4d161146262868693083a1c7c3a185470a7215cc93291892a2a4a3a944c11916311df639e877d161d3be6bc3877f0d9d18ce3a197212d12451c319477f8b9e1734944477d8efa506c77c477d8e7a1df43bf8a74aa0f151c29c850d0bea1cc42f391888eff3be43a1873d0a8e14e42b996772d12)) (q (ReplayFast.packedGroup 6 0x39ecad294571c1a02cc1b38b8f1722215c5c64367a6ee05f43ee91ed2682063c2a98cc682770d3c0d895c51cf656941b6945706ce04ec706cccd19a637f642b8cba82770dbca2b836d069e06c4ad283671bfa571473d8385171e2e4408e813b2be937f6618838516c90d9e632838516e90d3e73d95a506de0db41c888b3069e15ac38c83671dfe05046fe838518ba2dd425181170a0206d462f80b303121f3c3e991ed10b64a9443683db02b63df451f94e500d6315c5ed846731fd37f677f836706da39ec09b95a5074637f4794811718b937f677f836d1cf604dc1b7819311260e8c7318f0102ae3c146fe83431c193c16020964b2a5a1caa780cf1f06863c02731ceff06da0e8c73d81371cc6055c79d4e6386da0dbc0c98e630746386a77fc36706da29621b3d5a51cf60db41b78391116604dc77f8a6f023a02cc1b34eff86b63a2608a8f2e869f0db473d813706de56940c9889328ae0e8c6328e7314ee33341ad935d1e523c74370834f0e56579c77f4e7b86de0db40c993c1287d37762b293c11ef63772265c565099539ce08e81151545398e020822b03d938be134904a9b433684783905f062e41526d0cda11e160c3c82c4da1863a0c447824d9b9b36096c1318f169b3738cc12e8e3c8d233fcc73d436786de0314720419386de0db40c98c1503260db44c0836d03261a441b383a713060b6c630940b0ebe581a6c8c25904ba40aa6c6c25904ca39f26aad64f20091a461d38d8b1b2235543af876303260e9c1b68d8d200a414c12f8e8b20c25bacb2d869118b936466aa875b0ec60e9c1b796469b0f3a246c3826b1fd5361e73182611ce535566aa83a7200a414c13095669aab0dbc6aa836d2b320e9c1d195ba9af3045c52c4d5583260dbc1b68da11829229e4538d791aa925ce13395f32dda25ca4becf2512fa3bf26c2c2671d1e0c3474b4d799af2099c6c8830d1b3535e66c3830d1b09229eb0688a71af209a46b548a7861a09ac6c84193ab4a0d9c1d3945706da229c7878f11032638bc8ff95f523da21b4ac294092cbe32baafac0b303115616ac2893f1286392c9a6870117264a1416d9002ab0b5a2c95151ff914e3c8e1b681229c5f4d3c45341939e1e229c2b283a706de47fc08781151e4629c42878193251e1d7c0628e2e9e47043c7888f0f114e15941d3836f0ade47043ac875f01663c8cb1451ff9e223c3ca2b836f23fe57d4ae28a2914ee02ccac255f599a62e440c99585ad1606228ffc8a706da3fe60aa81229e23229c1b68f109e1f229c1b68f0f1e2306c40914f0f86de1d241ea8c2b16ca515c6188f0f2546043c1d183852c5d3c3e97087ce914f0dbc1c88749114e0f544598c2b1852533c0d88b64914f515c7fc88a7023a333453795c50362331cac28b8e914f0e9c1b3836d1e1e04dc0b48245036257141b786190c3a229c8ff95f5199e064c16d8f111cc557d6a678b9305b64012453ccc7171e329c0be80b30916140c45351ffac2232a45c895f509fe47fab08c8a32beb0c6c6d04ff9874e0db40aa81152be93c3e1d38ff886cf515c1b7836d06ce2b345ec8bdb17e23c3c51d835b1b4157d609b8ff99e363d2477e875f04ce3d1a787d5c503622facac28b5686cf0dbc1b68f0f06ce30545798ff92b8a06c462f8b752b0b154c859c17d31813fe61b3836d14b20dbc60a83611b410d9e1d3836f06da5614afa90b303aa3fe41b38a13024604dcb2b8a6eabeb56141b795f5042a080410b81d515c6292408a903f1c263cbc02f9534abeb0dbc16996171491561678783a306de06c4ac295f52c220b4cb43568baa1e1f3ab08c2152c215a1e5b28385204557d61b795d29e230dbc0624f0fa8ae0dbc1b68c6518620b4cac24ef59dea3c3c788831320dd3c3e18c830d1e1d3bd67fc95f51de95a1600d800d017d56161d3836f21660e9c0ea83591ff142ce5ec90052b724234ac2832d2165595e08e8ef4ac9f414c12f8e8aac8f362c6c695a8ac8b42bcb02c26b1d153c8e79185090a1e06ea805c00b201541ee04f91d09adb0c446b64ff59cde401412d8ff4a0c31d6c1b7907a9b430e9c1b78d9f203242346d082592c0a4184b21c7630eb656a2859c31b042a42cab17d0d71e760c648114e2f9c5e58a6ad883192c0a3a0280ac26920293d267a4962906360c7477e56299e5e0c7c80c561786ce4062ad2d5a5074e0dbc1b688930602566400d800d2a1a2bccb0b835b1425585e57180bf106956961d3836f06da2bcc571961706b60d645098acd2b8a06c45858ab72b4a502c58682db2b715696ad2870129ea2c22b0bc36f15c65704b08c0c51d35581e37b86ff0c326082b02d0e504ce4062b01c5db29a557c6adc906104b2097412d901921ca537474d55e7845a25daad2d4571621568602081ecaadb55b4710559986060c042d5801b04a9561678d95b906320c7480291872165560616780f301ce38a2ab8c2cf2b62099c1328eb8aacf3f6c1d390aeaabf5ba43fb48fd91fa4dd2aa8c17302925a9aa41c55f29051f5e46187d703113e8e7ac8fb1061a3e8aaa5c96717dd54feae595298a7653e23fbc71f02661e0a03fc14d00fd17062e087f6aa2b06c40a59841274d259e5ab9515159a05f45f5896712ca4a7c5f8871f2a5247545f4953f17da603c9cf553f89fa05f494f8bf1301a4964436837d244e1e0c39a97c717b2) (q (ReplayFast.packedGroup 6 0x2982a77c14129dd57ae38196a0ab170d7cc8f555b90de4a94435917d227e460c51440dba9f214eca5540d581aa036c012530b82820d7c1c0930a9bcb0e046f2553f8e321dbaa9dcdc3196554e62909766a8f30d7c8f35357a5aa4d5ca3c54a58abe4eaa03cc07916114cce28d87032d464d9cb62933326221b1c7a74d17890611f468b52eb83be405c959d58b052945665e2965b1a7534c646889a5a50e5e1203ccd31134a4f1403c4d319966157403c92b32b8a2e3c66384852d2e3334ae294f3198d26964d28d3100f1417e1c3953e934b332403c92b32b8a2694659855d171e331c4d3c48329e5269603c89a5134e372c6664dd588d611b469c407980f22c22543ca8722b1163e248858e80f3417c03c8dd49c9306d41c380dd2a7101e603c8563036a4d4465980b51cbe0314c81836f1bd65c7c5434dd580f2417c6598a6f171e37549be8ca7090201d43fd80b525d632f26ead05f14de2e3c09f89a7134a01e42b18cb3294a32f4ba38ca7016a01d4c3f813718ba392472099031ba952969918cc8a5d7125475999031c41417e03c92b3036a417c9c68a6f194e32cc05a80751cbe640c6f5505f80f24acc66598fd08ce32cc82f8cc8a567332c9598cb3171e4bac94f98071999512638f93bbabd659ba975cb8f0ff632f2959c17d171d3ac605a8eb098535b3424e48c18c8a121c4604be9a44e47b4c854079961229bc6638cb3246e21bc95280792a164acc666923710da205443592472d460db431f80b5090a153c38c949917d21dd41be94c480f329bc663923710de4a94665944900f23334a858cb314de48dc43692270e6e54ec614881510d6491c282855d0e3255943b9837d0cda529466484830c8a556c65e80b501ba111421396cc80f3332c537923710da489c4d389a51966157438f92eb07165534b4c8ddb1992329c24193bb00f22fa2a24ca6f198e48dc43691ed19662e3ca24933b02fa0df4bb88c2906d65b2ab54c38707555a9629b85430ed15a661c5939eaa17620c62e52b3aa164acc5c7558383763f0235cd5830d715a2e395871d0e215a1e55093891545596e9c48d3cacaf02cc72f45a98a26599c38f94cb002e16a40e7800f039a1cc430f808b04794c7e0c4931f01f9593e84c83a521dd591e2af97c725f25d9a0d1d0d51e72068c18e830721fd58be078857eac53558ca4281acac43154c981561781660b5cbbb561182664c827c5c0ed1f15170633a86230b81583606588b4abe7122c03c54e3829608fc12281f900d6020ca7155e985c65dac98155bb82760ec26a5c13328f534c64d389a5069d21364268d4a8a3334c430e8518ab4b25444a9916eab3b2f2c5bf97eb1791525ea4b881ea61f17449874c87b16a321aac2c4650839560e2fc967caa8b3b7c39554b385a642329c8c48b272152961b596d8a8af094414c544982fa332c2828c5d113647b4436980ca82713dc27286190e5d4eee38f879b0f0630a439a97c6a19f1c7cb9087830d261a343a190cea7575d9c29797c6a5b30e041af850525b14a261af9288901b1ce4105880d2c414a261c0850507324a24c4352b3a46e21ac8be937726764acc66652eba5d64c361c587f6a5d71fdc1be8ccb16122e3c53787bd18b94b661cb839d25131484a52520d818a47fe0598ea6a1d34a9c52d50cfa4c64f8a860c6192825268e171930c872f48f41af8396929b25344d1505f8c8a2302262c4c520bd42ee14e82932f0e5be2262d19509894276ac19448a0e3156c837c64520cb1cdc9069238a0c319c439b855b0c8a10a49dd883d11725d8a82fd58325d65b84bd541718a2a06cc0a58170879742741e55059808e60ea2ecc5d92512285282ac47d2bd1414e70c9021043e43da827cea721f6098c833504ba3e21d9a816d1f1274140261ab835b14793fdeb42959c9cdb39b4732826725b139b618683111cd93fce7f990bb201a0c6c8674e659cca3fdc1349008a00f21345ec41a3834642fa7f9d02d20320c548744febadc654b43b34f0ba13229467859066858f3c4c163484d9fd62944b1b884d211a080481f484d840621327f5d019200a08841048df52c6e3fa27c1cbd91ec3294480c9005044237d2528ca511c2608547044a51843629427aed0672e4e42627a7c3bb077a117420e4f2983263052792c09f04a93c8e3368bab08aa2ef278fc55524513c7678986ce8dfb159439f86fd0ed125ae0e994b312d53c4e344841d2cb13c460078021026a5b12787d07f1e260c3c8384f0b84b63a9a73cd04f1cf23c2c12d8ea29e17419473cc26904ba39e2783c31d1ec13c06007802102713bfe28d8eed23e25f549b44e7b802a002409c4e6b84b2027c6c34e63a0de401c13390b69c93047408a8a6e884b52142124e0d8a1e37726fcd00b309511fe23f83c10885357e6af854884b3009c6fc82591f2937e60138f8284b309647ae4d879b0e37e47ae82651cb1361e7a7979f1c91224e01e8a3930e10d9e7358d86868b037420e419386da064c5ba898313020d1452c834f870e54521a2c36d027605545798f2318ba066609b954483270db4579817d03261f748f6977118b1064e0be937727564acc632413b86de0db4a2b95a51cf60d3c0d8813b182a319462e8b750ab242ca09dc13b069e06c4ae295a506de0db40c9889307460d9c86b90c1068a0c3c615819916c90d9e1a781b12b8a) (ReplayFast.packedGroup 6 0x257e4af871f26d20e4428d98132c02492c0ca92610a8626248b7800f0ab2476c08789eb837e528a4c4c3bb0022107481b8685037e1b1c36694e908ca528c15c8333066a0a5436c900692bf604cb3c871f2496293cab0895f127e45ba4afc391003200444a581bf011a01dc1ae8dde91bb03040468367052e3e0a1f5c06507d6144c38f8391149e5e049b044358d8e1aeca0c93f887d701942b683eb0e3e01949308743229623744af898911b205140be871f29d210d41be9255206d26261c881c31f71257e38f924b072249842a181c30c321cc4270868729d20bbc3698fc1066208fc24c82bf08c92376257940b12be237447a837f130f0d74928456d82664db221ac71f24962a243709241032a0e4493087350e0606f40be856d0ab2128ca74837d130e23640a28ed929721f748be91ed107e21ac0c784352ebe2a524c3c71f29d20df437d870307223eb41bb833105d649444798a4323ee3d6a4afc8312a010fae1f5806492bb005c007808b22b524de1af835d147523661ae8a429063074c0078021039a04d419e43eb949e2e44a7788d90e3e293c49f92610e8a1a1cc1883eb09c21cac49f86e124c617dc0fd855914522d5c08b92fa87d7293c49f92b480cb4d7c03283eb106224dc38f81330f021a5cb3d8c830ff631f249bd365172520c6418817d227e1f748f69543196d21ce4f5839e90634d944ad89590e3e146c39885f92d421bec37094cb24ca51ec3a28ddb28ea2eb45ae807710c22eda1f5d35f00ca0fac43993650ae604cc2b188950fee1c7c3c082c505820abc34b8833127e05f40e982e30fee0df4b5086e11062262406792f31d960d0c766487387d60e441ba82e30fee1c7c0998781055e4262418c17d106120cea2d96a090634d046f9916687d70b8cb5086fb2cf24d942ac981705c65a84370871f0a361cc4a65857307d625744af839f28f614e429f87452526376c8ba94752a4a2ebc5af816706ba01dc70943eb8e3e24fc1cf878728f60df439a9304873f1a5c20e926480cb4d7c1f58065073e5b0235bd29328f50e7e1cf93df19aa13f4b4e8c60873f24d48c0814b09fa159c28d871f0ab2128c2be886b10ee208435b839b073e0d2c1a4835d135a33045f6885b25820f74349868d1956498c8df46b7859e0b7416b838d2302146c38f89ad17da32fc616406587d64d7c0328831072206fc17186b7274a51f41578f9a8d6f04cc38f85590d6e1e241be95e88d6f123c17184fd0ab215f443888a10a361c7c33686970d6a1adc2fc85b909fa15642be886d244e18148f6886b22fa21bc2b384a3227e6044af4834b06920d5c3978833170a24dc5be86e10e9e0f741f288a3096a14bc0898fff031d20c62ac851b09fa15f4435917d10da47b49138877104221c44509679227e123c171871f2bd20b7c1be893f172a2d5c4a18873294a1e246028b6480cb0fac9af80650266052c27e85590afa21c445088770f76146c38f8573126a0e343c4866d0d260b8c24786b70bf21cbc37088a3021e0474c728175019601ac8a181af2b9215040c284f900c20fcc4c38085236901969af83eb05c60e3449a9181029613f42ac857d10e2228443b87bb1042146c38f93d9091e50c443987890a8e40d40d78065019620c407d86e100d6228c0879472a8630b7c4b253d985c646040a584fd0ab215f443888a110ee208443691ed10d6159c28d84a3258219b424793cd10e61adc0e781cd0bf208fc173896ca5830e3438f8789206a0f6c1cf839b211f0d2c1a4885a87d70fac6674cbf997e1e24602c7450e86301265fc9350296146c38f85730d261a349318c05237e12ac2f984f9124201f41f943eb87d632fc1c687f697bb0d745ee5031a0fe423c1a3903097bb0d5c5ee43eba6be0fac65fc2e329bd32a6035947290631c7c3c490350a7e15cc4184c05a8ea0b9cb3748738e3e19b4349868d0d6e498c9ec43eb871a24d4b3c91810296146c38f855925821e2439a85470e8a1d0c81a81af00ca0fac38f8789206a1cd429f8573135233445f5835d10e61b84418c72f180a50c21f5c55905c60fac4d494750e5e1b841cd8819244e1d3c66843eb87b6156425189a919a232fca3a85690e5e1b84931874f10e60fac913834b069232a427f8830acdf624439781fb24c54b0649a91810a361c7c2ac866d0d261a3496089a9197e2fac171926308f60b7cb37872ea5831a34349866d126a46040a5871f0ae6146c4d48cbf05c6498c23d872f237e17e4a3a8ca90d6e12ac1ee889d113e13e40b191ed07e6113c9609494ad8313f42ac857d10d645f4b5bd13f1725537ec0b8b90a5f3537c397474da5f21d32608c967182155864b38b5eaab70474ab0535faab64d7c53996b7072206e48ba853928f65e3415782e31f355ade9af838d0e3e263420e88e12ccd59be2fc96c0a6bf05041af927d26bd556eb3796b72ab5301638f8517180a1cbaaadc5592d9613f4aad857cad9728c4a6c8aa4ad6f59bc5398a7107224f7c38f898d038613f42ac857d10ee2084436922723da21bc2b384a314ea29b4b4e94a505c66044af482df14b229241a08349069628ec41982e707ba3e347c48a69064e63ea9cad8b327295a661af8fb8a573045c28092b8acdf4074a778cceacb753bc668501d822e1404171901c88e734246678d09195234242398cbe85bf0d7416f4a61b16a)))) (q (q (ReplayFast.packedGroup 6 0x1942e38a771ee61dec53a893725391dee3bd885c940b120403b95c88b8f01941e28f6d0dc2171a1e2c117078a32ea47dc737244921767b988fb10ba2a2c53180b5135f04744afd16503112176a7b885c91f72a544758a5c90371cdc979477b8a26156430c940b0dc21c1c3988eed12ba206c42e88fb151602d427f83c1090252bc3bd8a9890bb1564915481ba4562a523bdc4951ee11b5e5228a97016a15642578a8d2de6023c27f848100ee486454d84951c41171e03e940b311e460c1af8381000e4a94606881b2ea90f1605a8a04876f01f403292c1135e49941db913710da47b4435924714d6482491e8a590a5e6264bb88a48876f26bc53841cb8c2e145c95440078a02045c2b5855909463db40a0918306be1c641c091f712be1f0c3e2879f10ba0ed42e383c51022491c8f6835106aa072c0c693290dae016c2f2818102fe1dec00393c90ce60eda502d2b903111946aad8c648a4f0d94aac42df86be0d7452242898196123c07c426f821e495a056c01b018101f603e8289015a01942ac82df26c6149c1378bd52cf6323a293d36307221c0c1c796bd0a4e1d24877837107aa0b5c9574527a6f61c7439093630e92281c5028bd512f63b641ea42df815a019466b838120b229ca144c0ad00fa01941448cd70e06333c89b886b10da21dc92391ed10420e0491e91852ed24ca45f6900118590a2666b826fa4123182056c07d0e92019432882df26c6149c1718391071e5af465f909b21de095c1438281051209bc7559023220a02b48344cbf85c615649e94aa5b02e2e1a16fc06505be456c9b2855919a660441ab8c6485bf01942ac82df1d9632fc5524ecb8ab2334c65fd6bd2bd10b7e328807d00ca0b7c171855907023b2c552c2e307020e6c40b8819248e47b491e852f2a8632d216fcaa50e06452c0a5855919a644dc43b882106e20b8caf482df06fa2fc44df89bb05ce4504b869031020e07e4bb94aa58296334c89b848f10da21dc8f68821279a30c2328c07d00ca2a9480e8cbf1e1902b605a80ad0ca258ca786ca772412296265fc4af026e0b8c08b8f1b072232fc79c8373050e0a04144825704de390477e8f4731923c3280ec2e30ab2407453b8703255f158c3a493d307020dc41cd8769102e1cd4957515b98be4824669515585960b341279626a29704ac8a55083a4122e02552c07d00ca2a94841514b86e207a419f5083a10629c28a0c3712ce1420e89b8877104221b48f6886b248e0b7c53b8381241248f4bd08a59149228ec994870320012a9603289af82820d7c82c951b0702334a2cbd8c716f501f603e8cd500fa019455289af0b2d2f061ae915a936b13fc29249af99ae26bc4d6855911d648fc9c48c6111962e4c9c391ed029606cc087812b024e26c60c6948502f6069a2cbc07d00ca335cc478a7280fb0194552807d0b2e33641718381302e0e6c5ca881710324e1c92391ed021e452a2cbc06514ea33644d889b50b2d01f699f8aa500ca01f4293c2e3302e2e5a03ecbc1036601f40d98bf106ba3ee203ec14b322a45a4041807d195e149c27f97932d3a3192293c9bf1376149a5e0d01d14ed1ed6a9481a68593026c1644407890e13fc03b85fb078257243da84068ef31c641c082e316be4c149a49083102e20745e092470f6e1de43368bb9090e4504ae480cb00ee45545d753ddac2e0f528a8d1512e8d4cb69968336a7b30b9cb7f48c98ab223222cbc56b09460504280871923061f0c42d838106be20441aa85e51eda0d4436b87c50c0a491c2ac92090b2e48f29e9c38107aa0e6cb0b933d902e14bc9575039a5421cba65fc36900e6642496a47d781661f5cbe348c991924f7433e4aa5954a019465f8cd500ca33449b28cd8997f32fc667913710d6491c91f8cd6997f0e449e9913710d6491c65f8375247e4cf265fd13710d6491c91f913710ee1eec410886d0ab257a42479811197e5af4171839105be0d041a38bf1137e26ec61881df05ce4264a71903920fa58dc19294d0a7a74cfc66953658ab20e04af4535f8546419a99ec559267a556c89b886d05c6604465f909906ba5fe460f533da982323295dc48b257540d60e18fc0954b40d4032933d154a4cfe91f838111a62084171839aa67b0e440e1969914ed4c161ae8b5ea5f7482463152f386ba48c2963d38914514b0696092c7206b596c53a4aa58e6e2a941c09034a58f623c85a8a70a583019493248b18e5a22c4398526599a653bc53b517b8e3215ac9bb814522f549565c29209823a46d28c1c501230547de0a0835f267d1ceec478a268b2f1cec2cb51b586ae622a8adc7192f49452e994923ca16b0e04b055059822e1404ac5503589fa5594928835f15592a966a298871549401e370922a9fff0f74234816327a53e0e1ae91e69eb70b4499e4ed986fe05f4b0b4ecd890a02d43e84393a1de0e4c86a4ecb89fa625a6f9c12b31d532fe8f692272949320e37088e292bf15649699209096d23761c688dd2ac6107421248dd871a263406e84f703590fae3c3878509ee617a032c06507d6257c9b288dd0ad931f601e986f018123762c2841d30261c7c8b78f732c02005c00e800f039a074421a80df11ba51ec29c92c70d9a4fe246ec6c311b9257e03283eb12be15b2602c1d1039a1f1c5d6cdf706cd2d7614a90590531005600a8149296d262614a90b50531) (q (ReplayFast.packedGroup 6 0x154c6608cd51f6a318a660c71f02963b6449a8a4f1caa3184660835708f2343272ac71f02963b642a998111be60d5c62c4d0d893a434a4c3ca4f0722070c1c695630aa634341ba83011f763e7c1a09811130e29ca686c71f131a0e34527839103861434384849d1df64a3c26485390a761e24c3e81ab027a563c72a8553133a343277dc10f0262164447088dc9d97293c7654ed98a1a1c2409795e322c13b36af0872e996b37cc65a4ecb99a2157c65a8df3199d208e0038ccd000e208c5278dfc9c37493cbc24dfd996602d42a9978510da47b40c78ccb2a06332240ec0b50aba1434bc28fa510da043c8f68815244e550c296852f22660efc26486e10e121d3c6488115155d04b640e9804825304a409694849a1b555c1c881c30e3e14344c688dd056210749338d0d152627c41718f909a1b0d7c70185913022343408783cf099137ce05a95032ec132fe38498cc901b131c5384111a46e21bc952886b248e2044282871907020d7c0a092d90b220d5491e971d06a20584088880c996314ec0bd92ee99474d34a1f804d0e0250da63cc381099f0d7c2674c75b11e3342267d79524660e6426d84cf264d2a2e54597f6980b0e041af988f250634ea5f2c4a72f0e467254cc50525012a2e2359496940f02e4b9949b58a1a1c049a149b1a46e21bc952988318c5261e91b886f254a620c63048c788be107242ed3c12379210e24186451fde4eb499483bf24210f361e684c89047001c66345978e824d34380850d094e55e4bd7810326f24a84a9287288b233bec91b4451a336198a213c0b52979075e27f846908a103d6a8b80f4815b1cdc8d4407d821e476a032d32d0671001e03e80ad000e208c0eb80650b2259ec2c8842727fa12549be817d0ab21c6489f81450fba47b40c780b518ea26d463c44278b2215642cb4179884e12540bc459782fa44fc3ee87e523da234c0c7923f016a31fa2c8c5910b2e4df408e8b8d0dae2e2a2cbc591023a23ac5dc80b512be3dcc5d74591895e24ec49c8b7b016a16449be93fd0ac62de42cb8467092a13fc5be94af0dc252322c8c559170a48ac40d86e128162d52032c1d71046001c056807d00ca16440be838324b21644b3d8c5e8b235af42c88843130e2e42421d255108648245aa4843895e0e44a44940b0dc206fc1f6810f1e0248544ab86528b2342d484141d780ca01f405680071046075c1c885c70b223dcc1c78843118e3d3442e48c78706481c463901f0dc20884104872b1c3658dc822484380ca01f405680071046075c1c885c70b2205f442189b11b8630324d8c3910b8e3dcca0586e10ab232b465c913f240648a2421c82300ca01f4056800703ae0e442e393890b21171e28d8eed0e0662649b3948f108516461c8838f2d7a16442ac85c71729236e72d940b0e261b8490745c78b8e2d5a0ebc0ad00fa01941c896bd03ae281c46d89b131321f1c0be913f0fba45f48f688172ee23d6c5f249b1ad7a26c2503c1d7015a0194b5e807d11b6523c4d8c17d24b2334246dd3891045075e05680652d7a0e441c7807d03ae2e54a478b570b230d7486b41d7815a208c3a488db07221d240568065071e5af40df8fbb06ee095c411830b00fa1a6c0ff861903be3f0c7ab85bf03ae1fc443385910e3213fc9248b9091b7206cab0485da27e051438c84a31a1e13fc8bd852507b6348c24a8689259e4fe2421d3fd0ac6125436386cd256e1074602902c904701940568b97103f1f6c65d4819a542583a3fac7210e3a310a3d3d13f23c63d6a3bdd88f179d171ea7b922a815b019403e80070b8e02b236bc0b512bd194630c87328b8f19449b185590b8e1b5c3bd84fd24120e045ed82dd312d1dee36b838117ba317c08e8beb05ba0e5440c91ed031202d465a46d799a637f463246518ab219441c8948f31321f1cb5c80b3076d1946a47865106ba2fc2328d3670c2e0e44a4798990f8e02cc9b196b919a619443d3848b195d19469b3861126f61c74c4c87030a363bb40a5837d137e26ec77f918d0cb24de478985370a7618f406281af05463a022e3c6192912502c1778f7909e61c7437f8653078b3c4c1de950908390cf61358e4e815b001c03e80ad03665d6c0a581b329f214ec0d3938d0a364e1ca35805d2c56502c1998fc0815b0194056833d078a4bec66c43c589fa5d7c4359247247e194219eccd119a623ac62f40ad878a001c03e80ad067a44dc43b882110da20544359247000e01f42578381247a4614bb4852b17de30bc30c82ef03be09140439737197202d4899433da16a02b6668814b0a3615644d589a9245648fc94e92f10dc2232c1ae82cf05ae47b49138beb1856487430c8df303be18fc39782450e3a171c19e86d7015a0c222e3c14b021e049c0b489b0878b01941e285c719b11b5e175814b0a3618646f981df292a0a5c11f824f056a0acca1345c780ca171c27e975f10ee20844118bf08b8f001c03285c709fa5d7c43688150296043cbe18caf197602d476683c12db5171e7d28cba878b019466943b787025ddc99e839a800f01f403283b70b8e001c9be8a6b016a0f1452c811d12be29a21e2ca6b27fa125420e84670a26158c9be87490e066264a4783d50dae29a42ac83c11086207c1c08f5b11b64e82003c3b70b8e019403e83c5000e4ff424a84670a264df40a08ca30fea32c22e3c07d076e) (ReplayFast.packedGroup 6 0x66e65996790aa61c0cc7d93431a2e13ec2bd886b22fa44fcb4c8a2e81a7034c663819b28f220320cdc4c7269a043c5e88c791461034e8ea96791a722f1454e913f06be45f440b83912cf206f49d2837d072a0b6462483711f590086037800700421c6c0cd884301a5066e0698a8b0ada32440cd8b7081a7034c39d87950ada1dec5c28bd706ae0e0470d8bb88ef715b428d877b2fd62e5a3bdcb87130e2dea39dc56d154d1c6e003806f0042034c38d873b10860084037800701a61c6c550873b8e761dec5e985532bd26044171838106ae2a923bdc73b0aa6146c099877b06ae60441c881bf0f42386c5db47a18e3e0df43c48697093a2efc23c8fb08ef71c7c5c1893b127257a4981848f05c60df44388789114219b493392f88e772f345e7855f1be62ed2069c0d30a4e1cec530855302fa2a1c3fb877b06fa4cec45e97f711bd1dee28685730e3e352c9a18e450f411cee29380d30ef615b439d477b8a1a1dec4aa89570e3e352c9a187a199161e82293c81d16fe28bc2938bc490770dfc71d40d381a620ec421c55302fa44fc3ee91ed031e45f4435962f302d20ee53080d39722154c0698a331f6a289a069c55306be1644c088115170500860378391037e001c06980210f92210c3b889b9107645624dccbc9178a32cc49bcd31247d210e267883b108634f241dc17d1075210e4fa89f322dd133ead28bca8043008426788430aa64764c8794f3090a2a52421c771126d133e01087710ef631d4267850d311e1dc43bd89871459133e6028a2e8043133c40e88430aa600840be94791ebe2a5a010c7090a1a129c6b3871f1c8a322c98e8c5d002e00840a9902f0d0a51ec29c807d251d210e8ea87db1a5120760be881d10773d7c659481da8f22a72267cb8f099e475440e8bba899f1c24286877b12aa255c38f8c8b263a3172069c06f072206fc00380d30f92133c3ed8cb28f93146c384812f22c205bc1f68ecc899f37f45e240d380de001c267883b01a605140be837f267649cc1718aaa81a720ec4de80d310761c24286871f0e5e1f2430e8a6e8f934d2c4dc8a7281a751e406944cf80de001c26788430f91133e2678cb311822f1a653c55f23b53246c5a8c8c9917143438286110e51321e2349404950f2a1c530473b990e31d4bf5873a990f28dc2938b86990b1c24286944d0991208e384882298eb4a2451a48d986be236249bc93702fa479c1af929f15513176949926097a72e0c5ea97eb17a530661c796bd21dd2ef65dd97eb16f52dc69c48c8c954f2e045e797eb17a12a86c5a8c5e951762d46454a8795162a1cc87813f16e23242545d1d924f262d4532477b94621dec5e84a87b16a298a530d47914c129be7c18966937b476493c8a76937344fc8be979d14d1210e5ca8a290e121434282923710d621b48be91ed102a489c5c688432d6d24dea3c8aa69077479c1af8a70904747a468647c980de2e423caccb30aa62dfcace8d4b0fee1a141be8a8b17791c6e5c798b518b91c5e2018c868c972f14c5a8c848c87498ca0544cf979234ec6598d3f0aa6100e2418f9c82231a5c20e40d3996628bc54e8a9f1542120c99a97bc80df001c088806f01a64ff49a6943f009a1c04c7a40d3a6c64f7c26793fd092a158c96f8ccd01a615ac5378c5d194e100c65e40d3996602d42b192df3132523c06944cfa7be4d8c66684cf14de623462e44cf8e06133a1cbc381072d133e5378cc9310e0b8c29092ae81a70314543406f8222001c03781b3246a034a190ccb1034d034e0d9814b22ea32cc29d80b5034e034c72f9125270d01be088832100de133c66c8a75311a31e465f8c6280df04441908513099e190c28e856127f2119c0378a7714da29ac92980b50ad31b84220406fb11e15849fc846725be26e44de8cbb195e331405a856908820f74037870918c9190e267864314ee4cfc5394643899e623c66b835f26ae32ea267c38d0fee1c247b28c188643001c665800702220c84267451d892a0374a7e93f48643293c1908ccc899f001c659855f1be63322201c7190f290c86c478cb30aba0e0440d88db148104b63db812c81731b848f9832080df141c8fa8467022a15846dc92810a3a06040bf87c50f921c4c38d871723da20ec3198189273202e4370966d0c96190c21e93c900de100a088c007104631d42678111126e131c9a6810f070246d44c0943f0772154caf48e4b18c124de2678cb32f0a21ac92392e31ebd04462678111126e4d3408791b50b22296249bd34d021e16441c087190aa657a4bd28a73291e24da088c4cf19665e1443792a514de542c537830b0221133e2678cc7269a043c8da8c5e899f0e04663934d101a043c2674c759046001c63a8cc10a1a3b2c786838118c60d5c70d8cb89e1b261cbf58c589d9733047658cc10a1a4a2453a9289130e29aa63ac0071046330463a8cd12fd6317a63acc751d97052c6864c7598ea29c2660ccc719665e144359247247e332a4c3d7851caa3e9443683bf021e489cc4984c882c301cc1b481609047001c4118987136a3304a1f83bf1d9533064c389b519a5261e9ef8ccc9047208c4c38cc10aa6143466c8cbb1df75e147d28f5f1caa21b4087852f077e489cbbe874e9d9732ec72ac0b525b65e12686c709025e4584a3995e10e5533064118cd3130f3b2c4c3871f02963b64527839106ea))) (q (ReplayFast.packedGroup 6 0x1d3a2e0c737022a001c66d89c3138e339c28387190b82057247dc0071a0e23ec67d8a418a025a7247dc0071a0e001c08a814111f62896682855f1be633aa47dc561000e33ac96f8e4319ca1f147be45c18abe1f0c3e29247244e4edc72187730ea21b942e04321864223ec5388a4106420d1447dc8fb2b8a4d8c50248fb8a2627dcc7c8a2886430c846158321185e001c6108a252d3e5ee40db853b0b124d1c5b18b7311f62db2512c0071842295c5128a47036a48d42c488fb00f10c86190834514e229065c880a3a3fa4d1caa4811b01ba03644d4803f083a028a1a2c00719350c8619082e9068a06dc91a83b105a201e41be8387172e2dd45ca87370dda5de4a3b4345945206d4c1b432193ee28140d98a2f14620c841a2837d295614ec8ba4345800e315400394771196326491386ed26e50c8652081b30296158419096c306fa607c1a296289483001c4c84a31800e327a190c55f0366052c28a800728ee26544c888cb23da489c9b986e1238204a41904a2f800e3282502c007171128060038c9c93ef001c53349f5a7de01e24f9c0b517e926f60a7818330f926e60e8952a934f38140708ece930f01ac042960d01f503d605980f50311258651c809b2a2608f24adc1df047d256639b97c692ab0b0411f42d18ab20b423a6c6470e9a1dea4a8c0692ee524fe72e91c8927714242b09573018215e47f048db80ea01dc51d45e38bc619da46cc7072bc922f62dc932a91530984c64487384d2398242fcc331c0d210e351962c903f0ae4a9e43c587760f1213dc27b20f520760169294903710f4984427d84fa2a4225bc559096d2036017914c8fcb16fc89d468580f22c62340c049278d10be249842e8cf71a0433d8685083a16d23edcec106051f1e2428c4a888f156c22347b98e02630a3d3c55b2d651e863908f7089e313c48f24795aa821d9a23ac5df10bd101623a84048ef7157c71f47798ac2142414e82950e77027cbb24723ab2e1f0a38dc0e31b911c5e35590f68c974f04a4345c7871a01ba2c8c7dd108e5efa28cc429190d0f162cf85b1078904b6949878881a70eec1de958480fb0e0439b928c80df1c8c97340218e3e322c38486f90b21001e003806f0042034c03e812d1f0e1c0437088230a32171c90384cf070605f46e18c0d18fe0b7445445c78a321dc47c387010dc247d4233856125be208c2e384cf0702494c9828baf16be01dc16e87b88b8f2ef45dc45198a32208c2b6881e899f522430c8f870e0a1be48fa8495083a158496f8823246a144c17795fb1ef2133cb3545918e3e04ccb974519a3ea1254233856125be208c28c856d17762ec45e18b61016a01dc16e8a05263e1ecc08788151f9659aa28cd1f5092a10742b092df104648d428998130c325224a0582ef12c2427438e870527ae133eb2c81690d9e09143fa8f7a876f4de47f1412d876e04b4201c17d2a7504b61db8cb30aba01f44a98951070204b45ad865311b62f22096c38100fa32cc1c8881b05ba453c5e492df0b8e2eac5bf812d14090ede03e8cb30fb62f2c267856c80fb0e4428993610a724db43df8b67076e01f4517988f17910ede1c8851326c214e49b687bf1999034e01080d300de001c1db840329b214644fb859102fa63dc6a48dc31a5516462b093070e3e26d409996a10f0228049334519a9b244fc3f288d30ac24c1c91f8519316a323a28cd4d9194e043c8e086f9297e1584983871f02661e043ed88728807158498384030a3263dc5e945198ac24c1c4ad89590e3e04ccb5092670f01100e201851931ee15849838bd7170a0e04bf483570a5e14849ee82e30ef20b9c846451988061584983855f1be62ef2201d6a10e3e158498381330f0245d47c2893f24cd0ede069802100de0e443df419b8e124704098969531ea47d2069c06f000e2e3cc0b82e3199101f6a3c9686804301bc01080d303360edc2a9807d269a043c3808403098e502c4da851906ae149cc4589608a4f50fc1dc8e4a8a3326d49a6810f170e2d541c08bc088070e440de839126de3e021dbd34d021e1c041db84c7281626d45ee8b9106fe149c9a6810f23b6157469443b797220e440de8ca326de2364b80838f1f5d066e01080d300de001c0cd4395861e3eaa0cdc19b198e0e549b798b51966154c644848529e50e566598b7f06ae0e545e583811c350e564a8895328fa60bc92e8f2285a31574659419b87226264a4787c7033632cc9b79291196602ec2a98b5b05a20edc5e5419b978a303c1bf87a681a701bc010800701a6066c1ca84030a3101f603e934c8a3326d49a6810f172e46d45ba4395936a4d3408785190729149e0be8ffb2f4914664da8c9106fe4d34087817d23b6148494c4395970246d45e8419b81a6066c325855319661c5c5e583810729066e06993a506fa066c1ca8cb30aa61c5a1caccb30aa62f1c5bf8483292e5fda0cdc0d30a4e146c3a4929713e64ac2069c0d303360e54201d34d021e62ba1cad34d021e131c2c88a288337066c069855319660e5428c8403199114665e38bcb16b6120c1c0949726910e56069819b1966154c5c7837f26760e542018d4129e6119c6ea85191a2d100e2a9840319650e5655189a7153d066e38f91d3072259e40de93a506fa034c2a98cb303360e540be8553267622f454f934914810e565e38b5b145e120c9a4924d2751) (q (ReplayFast.packedGroup 6 0xa340518b808f6305f46294569851a29c2268c345051b02e412b828d0ad25714268819314ba02ecac344d1ab8a13422b4c5690f611ece3248eb88efb1df4555864d15251ec612b80c52b5e0de4753477d8c8e192454a447f861a39fa146c183017211fc0be877d051a0b44c60428db1ee0a323d3c17d25c20f843e7953889b3191c832447f830602e412b800713ee1e9c3be920103662ddc5cf80b3023a06243ea884111421ec45d182db018a2e6c745864908fe59fc17d8b9909b22e723d8c00726fa2e6436b8b9a8f4f63dc3bec25706f6064612b920c830702e40c1819119a5111e28d87011bba54347f94191888e06442b4c1b70ad11d363268eb88ad3095c05995908a3f05f406780f90f621ecca3491ed0a3e5d9a0c8c44714ca064455784d189a2156609d92008323111c2b48a6502fa157c2ac80791ce61bb40c887d9118a5b2454b456981762a5a2acc51314ca095c2b085590dc25a54abd93c11fe515663be874d1559111e0be8007150a31cc2b4844731ee4ff467d84670ab2063c3ea87b70f4e341407c80cf19e6124467594bd19c91e9e9fe846713b627649be865319ca4d6c60044478ad2001c639817d1a0e157c2238cfb023a1bb40c887d9118a5b246754447800e111c6834569800e02ec6754447800e02cc3bd8ceb0c9a111a0c1c0b904ae001c0c18c8d14ca31cc5c395c5036e052c1bc811b112647fa0c1c0b9000e060c5e88aa9014634021a8d83f0359060e12b8a2f030601e408e83512b8a0de4a8690d51e7242fc188830d21fe54bc81043518a2628dc1a898f9155d0d462af8a3731fa119c54b80bb0c9a1e9c7f2959a830748d4b4f81b5146d02e605c81830ad21f841a8817d18364a7c1ea47e1800e308409f817d032a313c60f83d5022a290444d80790f9e1f4c2b0917d254a4fdc7be8c472e8e30da2b4c0b903061f8440788f702aa4e2447d85690246318a47dc36f18c523de05c818306a2203e63287e10172060c0aa880f11ee351c05c81830fc2203cb8087bc901f203c0aa8cd911ef0dbc268480f822a04fc0be8a41113601e43e787d30ac245f49528f7d298e32bcba38cc48fc302e40c18a2f000e4e243f0810f022a045c638934d18d50d4608a87e08307060c6158183017229c4669835121aa543485f8c5f061e1f821a8c0b903060d44669836f271233421a8c1830172001c1a88c6d19ea0474407435186a24d340878007101f34043f0c17d07c24b843e7932886a3001c67f93891a01065e18b831d06a1060e05c81830e920f540cb95c506de1344532817d1b862972268c12313e90f861c29298832f065c517428da40206540dc419782fa001c6e18c94830702e40c1828d07c206dc9ea923508ce01e40cb8c2f0b1213fca308c1724364b0c3709482832f05f40cb93891b8631fa1f0d38914e90a3663280b9030629dcb4f8079036e05f40cb8c2f20c616220cbd69f07c21f3c8be81b71f723f0403c817d2a1a3eac188830d22ce3d8c2688281051a065c065986c8efb47d424a8a970ff62a6a0c1c183000e31c49c48c728b2f1b5c67143e182fa550c9a08cb286434e2467441838306001c6838a2502fa001c7b98ceb19ca1fec6799063092a47d467d418382fa001c9c48dc319d102e619080b903061df41f08b8118360dbc2ba898b02aa15a42b2943f0e0237bc2cb876887c30c8405c81830efa0f84615477d8e920f541b78ff90ad305542b443e186de055408a83e08307060c391c00718a9060e05c818306411bae03a807317e51b960398c00897f1c0409b43e182461df20c1c11502aa001c0a0835b0306001c3e291ed0333062405a8c9483074b4c0918c9881730c8405c819918be0c8405c819919a20c8405c8199172230ac669818306b643520c1c18307bf0d6c7dc418385d21cdc8d48079022a0e8c1ef835b135214342ba81551e5e0f8466786e509ee1c8425f853b03065074abc8727213912fe84684a70aea06bc06e86eb0c3a1cac87384bf22e11bae72e849f1c2603cc86c46e59e5e0554a2a8e5d2dbe384a1f0c50d0c32502c3988705097e42744d5941d0fea50bc36743df82aa0d6c7978c4d2a6a1f845f5419983320f7c5c2855f07c22e0c6f98b7a87c32dec7b983e08ad301e409b90b887c305545bc807507c201e4220c1170dad0f7e0cc8b9503322e5c2b483df0e6e46a403c85612e8e157c5c98df308822eca2b4c737235201e42b092df07bf2e345c58941127a0f7a0ccc155036a48d40cc807887c32dec49f893b26e102e619080b906890f7e28381150e6e157c6dc815d0ad205fc0c087c507c20f7c8f69227276e06243a886e50dd6281a2b4c56b02821c6439140b98172001c638855f18d237cc637856918d6045c36b8f7318cd15a60038c69016a05542b092df18ce24fc49d88f6817302e4003856919f2140408a800702ba1f148f68189016a33a22b4c8fb0e6e46a4266c0071931110638c873708f619c48d189c7119a1334c6840b98ad20d6c0a084af022a001c67480b503121f4c3ea880f254a21047be815919c601ac0398bff0c3a5aec678846f240a02e422049c78e6e512c3b9852d2772232a4e1c46d20c11c8e0ae87231b7115a647d855f000e15a450085c19be632522b4c7370abe158408a8155000e1a6c9fc92df08ce125449f893b0b8202d40c48dc10fb201d44628cdd0ad2) (ReplayFast.packedGroup 6 0x526c31281c907ea179487b86d50b722f1ca8c822b2085179687a90fb2bc208e48799519086e1b4423c8689181107262bb810121ea2f2436a8aa10472122c6014101a13200f487d95f921e6170cba79067293617941fa8419039243dc76b86ab221e0404400919320862214402961b05ca43f416083928bcb43ec250849908962d5476b97570d3608e45e686c100be17925e6c03d2c812f2e21b803a9793121496841c9a1f643dc2dc90990d56011c04d80c304ee419c3128bc720860b0c87e86cf2c36177c24e8881089607225e3c5e10c02219cc334bc5af1e2bbe15a904295535e3c82180e7155128968108a251c31224634e96188c9f587c76b4205a042386410290f3144a01242e28e1913ba1fc43ce8485091e1054577864e840b40842e28e1907fa10dc406803b105a0814448904330d22f0e15590fc817b121405e4bc1a042386412f906705462efe0708ed6976b38645da8bbd81da42625dad02104d638641fa80570aee2ecc87a841121ee414c0708ed722ae43f434e956a976703bc70c4bafa0ce025c0718ed716e643f435285df2c3a200444285fc9757426475380f121e92d9e1fa8a8b0b86206c134882d01e20f1c071889121ea025c76b8b6720cd2e762eb828518f5025640d882d1122170c02b8577078e22f404a90fd22ae3b5a5c0cb8104c62e3e8338b8585462e0e0728ed69703206c41688910b860f1cc348097012a43f42c9906696ff1f9410c87f110ce038c5bcd61b1dae43f45b9c6bd2aad2dc65b88207150d2dc631391bb03b12db68ab82ab1dae410c103824b0fce07621e3c03523220f1a5b3c419057a43dc45e90fc96c751fc76b4b61857a43f21fbca9100ae15dc1fb90f7103a1f9c8c980e11dae455c15190fd2c3a419a1fbc6cb00ae15dc2e595d107ee419a512c21b21a90fde070849d1dae116c51241c7a042386421e826b0076081482180e102430aa476b40ff838e0ed428183f70782216c02c80ff0241080681081d90fca08025afcea72132015c2bb80f1094243d25add09900ae15dc24c8ae116ab010402e95890472023258cc5e704724dfa577c62520cd2aa615a8ed687ff1a6c70c80570aee03bc87a86cd0d8a43f41ff86ef889612621ffc62321ee177c70c83ff21e64654810905304d627740e487e687ff177c2dc83ff0dde606a548c097012a2a42553c57709422a9607790f48403080487b963720852a8eaf090f2954343d487d86d5086e2a822eac5d528992a8601890f2953f10ec21c90fb24f643ca54ec6c921ed2a6e33286311eb92a5e05b8b3495234d7c76b4a8b887610f487a841321e52a1e1549042944b0aa487e915f208523ee506807515a121ee0b490d51e720c6443d4593857a3b5a124d0fb20ce18940ff8257047608d411790f70536410cac685e123663b5a123cb2900ea2872002c7f32326527c12382491dae00142c9862703ee51fc87e48f781363b5a3d7c87f1c31179687e90430c46417202dc5e500b607da1f5c2090442410cb1a8e18833b03ac07390f51c32021c2504057833a015c5858fc1036a06cc1f5909911ee1ebc0d290ef149e03423d7c7af1dad23de1f59099092e1ffe47b90f48f5f039c07188fa87d70bac06295d31d4d015e0ce8b0b161a015c84c82e31f8206d45804057961a3f040da8057034a0ac41f547adaf6a2c821f5d0ef2e42034202bcfc1036a3b5c0ca83eb00ae43bc068cb0107022c4202bc2af05420a9c87e90672086026402b87ad01a219c458847ad8c4e1ebc3d687930ffe584c12681ff1317095c17d43eb871a43bc8a183eb05561a5c821841d144a1674184948a8b1f14442c748fb9c32640c75347b582961ed20cec19d11f62c2c4c58585083a144c9b6856d0a724d84c09916f039e0734c5f890294c329e403b8a3c93173064530898a928305041af8aef073123ee0ce8fc1161606dc55b82f12132284c582813f11ee43d424b849516062c1c1ee94e72e8123de07880eb01e623ea234cb39165a11a45a0419d91ee25040ce8b6729a929be55e8abb07822b02530c38f2f5243ba52ec1d92041262e5d3838f2b9e43ba0cec94111ee262c5858ab71426158c0ce97471622243c4898b0330fe4b8428380752a4e2bca0cec19d1621295e1e08b02945f2ce41e08b2c833b2c340ce8b06938f0aac8214941938e28bc4a08ab6948f5e645804a41816e2ce2517c8f71b561cf458598250ac62254b3c88330e0260d448481cd1e02614a512c90f00dd281e0678b16938f23dcae28b0a93175a5c47b494196025e641c790ee91ef23dc5858b05161a2c3c32290fb0e3e144c9dd493f8ab63b4249ec8db171523de47b8b0f160a156c5888ed111724b8455b48fb9dae3cf475348f7961a2c3c3228b049197232c5768b350c9a2d3a465c89b07aa192459b489b8c8e530a092c6ab0b720492407c6470c9a34b23f0c0070aba157c67444d7ac7a2e6a236c4290ce211b42b5883f108e232c26b844e8f4f3e3472782651ea90cf67df833d1ea902e605181910171028e05c825701461e9c0c983728147028c1ad80a302aa1f8409b8e888fc3028c0aa81230f4f02e412b83788ad339041348f1a89a3095c1b9428d84ca40520c1d5a103da012c0b740a38172028c3d38182814713442b4828d0172028c5c88257029606c408d950d11263c140598e931d360c3473740a389a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43dc01c803b008200ac2eb909900ae36946d484672bf243cc2de80a11d4e00d405783f501fe2bbc0f890fd03fe08ac35285df0c02410c86a888111061fcc413961300b60f2402c834d09fa5eb4a7240ff815e0fd401c803b2bf243cc01580a11d4e012487b85bd2132015c2bb825704f22eba057c0570aee126401c803b008200ac2eb820103e208ac82180a11d4e57e4879804921ee42646d38da51b5236ac0718fc11dae1164a1a815502da05a40b38f3909f21c4c0578a51016e0b5c5788b14815f00d45728ae72fe602bc07f886a8403015c2bb84a1005600ec0508ea704f2419c04b8257009243dc02b85770d361af487e961d100621a43779144809300ec01c802b2c960a445d5802b0072015c2bb8b78807742643ff9021213200e401580570aee00ec753804907ea106487b85bf16fd01268108057007200ac01d8ea72b4642642bb927b21e608045af87e90d361b1c35e880721ee43f407182191dae2f1483382b907260b9201cc02b1c3201240278ea7154a00ac02482130bae0a1436590e10cca18b401c971925ae4f0201cc04900561b2c10985d7050a015c2bb90e1244261543a48237235a62e40f8918f07ea0c2c381804b21e643fc01c8f388427386410990f5049203bc75342498092013c01542139c324084024802b009e3a9c5e083f6809f0a2c06240499c32426402780490056028614880c4812b2b4c2358ad48093386484c8049009f03b47534049a13238640158057018a095c02483f50ffe408484c8577085643dc54d881c8093426401580570ffe38642bb842b0baa43da015d0fb00923a9c01590f5087602840278095046a010402b848b01ca2e0476b90f32dea5c64411919e812b012487d8ea7005643d421d902104d62b9c14d8b850141013e0248ea700562ecc87a402b8142012475390fb00ae15dc0158aa121ee16e40279021046a0104afc90f3087a2b4c10983f510360254416825704c6221c63d90670bb60a7c3b39043166e178444d85fc8427023402f9043038f084486a404f80ae15dc050802b154243dc0248ea721f609ac02783f51516104c04a90f2809f15dc55090f709421a6c36290fd16aa177c2dc9655314900ae0248ea71c322efc70c80a1049243dc0158213150d00ae05080570aee455c87e824921ee43ec2dc83ff07ea071c70c80491d4e22444418887104e1e9440d90f30bba013c207825703ea07c4114904321aa015401583431e720ca485f440f87fe0fd487d824921ee16e405080570aee455c87e8891110221942ef869d0c46103c24e844b0ced103e050840f05de2f62207c2eb01410ffe05080491d4e43ec02b857707fe1282124c1c71c3202840248ea721f6015c11b86cd05522a9c821841121e610f45698205841e43520e3c0491d4e386405090fb00ae071c1ff8aa6838f02840248ea721f60fd45da81c721e5030e3608b18814342643ff80a11c3242640248ea721f6015c2bb80c3053a57e48798b6716b61282061c0a11c32012475390fb213209a402b857715ce038c21e8a8b1dae43cc25084992bc25622050c049177a3a9a024c04921f6015c2bb80c504e20a0c83390210392563401e8249018231f4050820521ea18a420790f7040e271c061440fa1ea015caf0840f21e6117c21b8479165d18a62428ad2840b2f3c47b41c9818a0a0c810827120ce095c2bb8e19040a43d451289dd0fce464c32780c504ae0a0c81089dd0fce464c3f9827120ce455c87e9865150d0126024803d213243ec02b8577018a030404f82950392178c3ff4049a1323864024804703ef030404d844c8093386487d90992042099c10b89dd0fe2219c3f7882d00ae15dc0628295013e030402490f3101a43d40fb90fd0c5243dc355985125ee039c5b14629a5ea11360738ed683ef3864133821713ba1f9c3f98aa8818716fc87a8ed721fa1a8c2268627228a225c4428b550bbe4174300904307ea08bcc3740018b7e178497b888111061fcc3f481f70002449a049d61d0006449a01dd021213200f431f80ab0aee119c5bc90f7043218a48e780c320ce3d740498bc521fa1af49b584a10cce37bc1fa803a8c5315dc5bc90f70432119c31f80ab04ae09fc8338bc521fa1af4aab84a11dae0fd42098099007743cca8f91f300761f9c2a694e5232621b412688150c5211125e2cb7921ee16fc10c8bc507ea104cb0d90f311061fa4a8f4bc596f243dc3528219093249ec22590f3228a5d74a8f4b798d8e3d2a5b9c0e71c312bbe35e936a953716fc10b87f110ce039c5bc45d5a04216fc70c9099042e128435e90fd0baa43ccc28961b1102220c3f987e903b2039c7ae8bc51dad10ae81090990b961b1c2158257153510ae34090f30b9215dc36384a107ea119c10b863f015657fc8f9803b0fce1534a7287f3232621b407388151dae11145b9842b21fa5874bc78aef20cd2f3e55090f716ab087486a48f7807a105483382610b8a189455090f711ee0fd420990f316da076487e87f110ce224247bcaa121ee00f420a906709421b1487e85df11ee5ab40468ed700be46cc82148f7807a1054833822f05ea410c06191b311ed2a863668f4a8bc707fc01e974f20ce178c87b85e5844643522f1c62508322f3425084992d5a017c34d86c108963b5c82190fd221e30e42f141c9a1f642642bb810121ea1ab401e974f20ce) (ReplayFast.packedGroup 6 0x1f9c14d87f3033a1a7401a90fc833b09ac22f403d80663a9c87d80011c3200f40158007033a419c13680b318410676015800704c6516201ec0331d4e00b487b802b000e43ec00081ff204209acc528c210fe20a6c3ce80e11dae0af487e80b5117900ce016802b000e43ec0008033046a00f420a902120ce0984a2c403389320902016d0fb005a426401986ad21ea1a8487e80010c3a18640ce82391c320494a828ed6824b039c84c4033805a4264000802b000e43ec0198ea704d2308414e823901da3862019d099208643ec0ff80c3024a3b5c11c90d51c32577c84c802b000e526c109803321f9067684c802b000e43ec000902104ce308414a82bd1dae3f040ce81c2824b43ec821909901863b5c015800703fe40841338c21052a3cf4133802b000e164c5b040c383fe030c810823916e5030e015800704ce171417288090fd657fc0ec8aa31c3100b6015800721f6000411b9021005a3a9c1359458805b0004821802d015f030c86a402d846e408411d8e19005a43ec2e281ff1dae049483382a504e243f405781da824b0984092425f84be10e2104c42b2125049612587e713b9025e72780e11d8d000604b90fb2086426410490f7041a04940008041082e2f6421d8ea70532038c76b82bd00b243f41fa8a8b08e910ee84c90f7041a2f6487d86ab024a00042dc810104ee43d483386290c4a0fd45e34417812e410c10490f7024a426487d800129360a0e13495df1d4d000684c820d21f61aac01580072042099c5ec829d00020b941fa88092d5a1e4c9de8ed6824b426470c820d00aa049487d4209812e410c21d909921f600ac003828304122f642ff8e19082e189c5fe862d1d4e0a64327caf115c118b65ec82770c02419a313c6ad0d4243d402b90fc8c034264003800585ca001440244178bfe386487d9099050608245ec9021053a105c87a841918f9105e141862907ea105c5e590f28bff10ec015909921f603cc87a8007050608242c990fd01ce555c76b45938d42084a21dd09921f61a6c21d90f70daa1b3c2f085b9041a37b42ff8ed711021fcc8c987af0c020af4080906715d63a9a21dd09921f600ac0038617050608245ec86271c3210ec36090f50c5a0a6407585928c5b43d484c8629ad5a03ac76b462784120a0c34d821321fa1b04311c0f321e9082610490d48c03426410690fb0056001c810826717b20a5415e8ed709db46649de443ba1f642641418bd90d3600ac00386d121fa1064c3d8ed700b25ab4020829c8507095c13482671d4e5944810420580825b820e3d19910fd025e04b82831d4e00ac0e382e90056001c4f941c781662f6204bc2832086071cc5f90fb1d4e081470c82cf21aa17f4108825704da43dc83385d122722a8404b84ed21ea10ec7e08601068e593a300cdab1b4e070c0b4816d104658cc79c87272bda200487f90f3105246ba0e3d043040a3864c5f90430c02071c87b460185d6592a2fecc7b2c9617be2ed872a8bbb39c474a820f1b75175638f935928f516f60038a1c894b052c0d74283894a0a0a17bccfd000e2d22141c2f721f6419c14182e901890a0e821802b01560b3c17d825705064084c5f800717fa2fec2a9848f31ce403c12580370fce37fa17bc2f7094b09c406242f785ee126614180c485ef126417b90fb20ce408413098bf17b11266175802b21f6419c810800704c23082244c5d1234d07162d883bd073e0712235c48d1a15117e2f085bf0bfe55a4afe4459a03643b41358e9c881f17442074439934e3a0a215c0e91d9d05b60b6816709f1103e34b841d03a20aec6eb43c98df217d2139c3c904e510362f385ef0e610ffeb2881ed03e21c1c39543fb9bd21caa1fbd3e9035d0f2607980ed1d4103fe07f8e1501d6371a1e3c6df06110ed64b38adc80c7037c03191aa87270b5c4e9434d83661ed2139cdbb01e2388212fc25f1b76038c6e3425f81ce03b47134061811a023c28d806080c7018c06f4249834a0702109d1992f1d08061fa849a838b0eecac241218b8a223c4ee40ff81e6039c76a40c985660eaa061c2ad014102f6b1b8e18815f027c86a831923a23ce2050c34721dd016e51c8ed680b3017404640578832030a024c62516d6619a01dc05f04662f3201cc2c10d3100d6b0a859280670d1c16290ee805700ac01c8035173a00d4015804f1d4e408401d90f50066097c5c74033806600ec87a8057090a2b9a019c03b21ea01241fa9021005600e401a804f1d4e00cc548805704ae09cc05e90670f561ea43f5886500b243ccaf090f70b7e57f41039043055643f4421812080b3172421c83c6809300ac01c8035009e3a9c02b927b153e43cc591848907f62a7459a403b806a00ac36590210076199c01c80570aee128420990f3009e3a9c024825f016e419cae885d3262e43fc6598fc109663ce401f81692099012601d803900ae15dc01a802b0d96128420990f3081a2a8487b849d08ce013c7538a91059e18fc5768ae7009219b435a89a51149012633390fd00921194c2685370a860324332404985462dc4833403b8072015c2bb803500561b2c250841321e60ed455090f70b7e127422583f508ce013c7538033038a2a4412b827320ce2db487e85df0c4e2dc476b91c31002200c3f5882910fa21a4bb683c90cf21b9ca7287390e2a228c4358313094900d684c87ff0092)) (q (ReplayFast.packedGroup 6 0x82623d97d283ef051438c80072d6a0d5c57941db88f661220ecc4870c921f02015c1b3005504962aa8db4815f4e1478f40938ab632ca02ac0eb01e236c2027c0ef1c4900ae28a946a800300bc049802b05f6015487e80930002013c15190671c320a2c1428ea72042457c543405581260ac4027ce1900aa024a015c093000200bc0158007009e3a9c0599458812700bc70c909901ce03cc76b90f51f8206fc06e849c805f024c01782a9024a024e049802f805e0bc4017869b2086386401580072132082c05790fd0426095c0769586815f3864017909900021af4311402f805e410c057802f024b386402aced70002013c0708ea6805f410c70c802b000e4264105812503b243f4bc780f30ff243d43d2802f21ee1a940ed8212805f42641058055005d076e12b80c500023c2c7eb95a283b3049470c90992aae188a03dd1cb1eb900be24e84a101ba0fd420890f3005e01ec0aa9582824b3b5c0928e18839352240e3c4f728e504862cc8120833b0014950924a8243168c33440398be2073c34b8038821347c49f1410182120c0207fc50d0df21ca2064c14f30b9030e1dd83bd118d02f6009942c813309e42e586192671025e6ba8d8904ca355a02fc6190c2e023202dce391d3e12cc752403d84e6381474180ef212500ee37b8794800b174caca4001800a00041598001000a00ec14f83ab007a09dc753829f21320ad4570403d8056001c87d829f21320a0c610403b807600f400280c9000100ee0028001056e00f487d909921fa1a8401d8a01005500ee87d803d213243f4350803b03fe4084133802b000e000436782331c3245b44ee403ba04243ec01e909904ce0014000805b17b20a7401d9099056e43f43508bec8077426415b803a80b7017c810403b8d9e1b4415a803b00b5017e04b9098807b001414f8000806b09ac7534005a1f600040028035007a426435686ab0d4243d487b90fd00ae0b0c02dc44d1c3100f601a800520ce43ec0008bc30d36189434e869f21ee43d42f682a9220e46b476b8ea707ea104404c826321e609343fe881a806b0014833802b000e43ec000902104c200d484c82950d4202f46104035800200d487d823121ee001434e8bc2806b419c87d902104c200d402d8001178600d483390fb204200f40004035a0ce43ec8108261000a00ac003800118420a6c01a8bfb17861a7434f90f721ea00ec0e440358056001c83390fb20420984610829b00022f0c87d800500021a7434f90f721ea00ec5124005800200d4002805f045208ac049ce190756049415f8ed680bf00140ff803521f6419c312802b000e000481082610b8a017c84c8093017b02f487e409385ca202440287eb2326024a05ec2c10755017e0ff802b045e0bcc70c926f0241001602f90672132526c0158007017a43dc00285e5213102f6000906700be4264a4d802b0bda18041f590d480bf43ec833803500be02f402d82e921aa463c87980c321ee089c2fe8e188187441c3c68ea6817b43ec833825704c63a9c050c04707fd017e87d906700024084130805f21320a545ec8097842e086404b405fa0ce408401a8001178643ec1308001007a016e1748bd8807b4354130821b054e0aa470c83ad1dae017ca9a91c31e72200418c9638806b000401a803d045208b4115949b1c32049476b82c321f643dc2dc909903fe00ac00390fd0bbe4e04172403d806a43ec833802b000e0004810826118420a6c14a822f05ea072467e4035a0ce00ac00390fb000200d401e90992936308414c805b05863b5c8879193100a0b9407380eb1c32178c87a405b806a00f401580072936308414c90d50056001c84c800100b62ff41118221012f02f487b405b808e426400086cf0da200ec0fb8e18807b0004155800105523b5c87e803520ce00ac87d803d1d4e098cb0f88030f3a02d407080e5117a386487a8aa121ed00f688396f10e5500d6015800720ce43ec810826118420a54015800721f60984610800105520bac76b8bfd21aa587c10d88011f8238643f5887b038500ce07f82091c0900b604b8de0800300040168033006a00f484c864f1d4d00f601e95df047d00f604f909921f600f435090fd057a3b5c84c80e72aaa3862024c25704a900f684c80c315e23b5a01ac033213200ac00390fb000207fc833949b0c4a00d47538d131152464c81080ed100a386417282390e2d00d6019949b213200ac003904321f600040ff803d21ee1aac01a84ed1c32563476b403d806600f414a90432132526c016802b000e43ec00081ff047238641d581250b263b5c16290fc807b00cca4d90990056001c82190fb000207fc01e90f70d5600d4276805b1c3100f6019949b2132410c87d8001007a1ab487a868121e601244b08ed68093526c83381ff024a092c70c87e70472297201ec02b000e07fc17280c310123b5c3f58a39013638644ee9513204100ce01682ed000100b68218033213200b475380e31dae43547e093ed014100b601690f721f600cc84c86ab208600040ff803d033a040436a90f505ee577c87d90990d5616e42f0906729361894024847d178d06760168033047e000201ec02d21ee43ec01990990d5616e4821800103fe22bc70c4035a1f64264355802b000e526c0e34033a1f600b487b90430bc200ac003800103fe00cc753803d046a408413598a51842) (q (ReplayFast.packedGroup 6 0x47d4b4a84110e5508ee08482fd016a045c003823b03121f6439588c50c3a0c9410b97d6864b0d845ff42fd82120abe0038c94845304243f080070a26066c7b9822914f223944738a7f14f60f0427f80b509020abc30c940b0dc21c1c39894af14fa12543d042af94f229ec2408a7f09fe0f040478a3d00ee486453e84951b7a524c70e422983361f840038513041232cc67c89cd19be1cdc05a848104522fe430c940b0dc21c1c37d8731055e1254676842905de3c4c367863f31410abe30c8007139a273c1778ede8453141c0a087190ad6001c51f87c30f8a47b428e954319da14a4972420984121b840ccc67d10b21f6408b80070331082608b819b0616001ca05808f0dd61cac95f8229064a0cbc00386eb041202d42154247800e165a104c1170fc2001c674841526ba382c6f886e30dd20822114cdcd1ba210541e0836117e5082645d815902fe1f1417e91ed101606243f380b32c6107de33388cb1fb506960578a10832f13fc092410996222c040848209032e284c9b181f7156d065e08482090e922c141b880d1018a0f5405b8eab071e4d8c509410986ca08240aa93fd160a04240cb81231611065e583849115e62a3c5814109841248040aa81b9032e158c3a48b050ade0dc411480d1018a0f5412380b705ae19246ac8e8b1d563ae417d81a1034a0abc91095412e16466c069810886cb2c14104819727fa112c24d822915e60d940688399102e30fc58642298e921c0c1b880c507aa02dc16b8fb31d15065e0cb8b1083930514bf74197845208249fe8495083a4df49008563160a144c0e48a15122a21d45898b1731ee10e4a58868515ea211c424860510263c7ca538719070a05140cb41c984122c141148a1331ee4d8c1cd93fd092a4df42b1851307d6114c58483c10b8201ac03b8381071e440462294a92e32072479d910920460c7c56545c183ae033c55b4453883a4d9c21c86cd0d823dda228c4ff00ee04921cdd3fd092a10749be8467142e2c949b18abb07065f4c40b891907360b743298ad088731c0c9d04229960208249fe8495160e08249be8b0504522c0c1b9865d06be03441cc862d102e186417a824d82c65e0c367422982aa4df43a48371291e03141ea808f0c5202dc6e04209962208241268439160a11442298229163a41c455c42298452113a229c3bd142a08a450e4451963e2d3c50f82e3077a622456343bd81ba0d32104c24d08720ef45908a2116a22d0433c820915910ef61268439160a170422983bd163a114458b8ab9042e62cc45c43bd88a62c1421c824d0b82113c2e283bc88a72c1421c824d0b82114c33cd1b909360dd4300d1b9005618049c344539436114c50e45c1963e2d3c50f8b3f0b82036c1a6837d019654fa206c6e10801093621c8b05081a2854590824d092a3dcc8fa8b130d0a12041e0910b09b752a495f872a849b2c7c58b824d092e2c4c33c8ab92962212c46792c2849b2c7c39b93d5049a21d2206cb05081a12548fa84db168e3dcc5968a2f0902442ca549719257e500ca0590252226388410f8ade89b7103458284cf092a3dcc55b83831606120434044cf8a261472206cb11160a133c2ad840d1ee61a6437384db200e3e1a26dc3830c86136c59d80af15f51b9ebf58ab4815f156c05746998d32066c55b838316062c1c2ad80cf2fa62c2440b883d0782075cba2839a8d3312042378b248d030e3c881464395ee23ac593440d960a10e4267840d092e156c1ba87370c4648ac918835d0dc2502c506440d8e6e107428991b911aa286c237894d141e0bac85282dd141a186436997eb081a19fc3218a10899f10e4582851316a6287c267849523ea161c29b96ab0d122cacbba845d090213cc1e8910a899f2cfc2378681158e0e0c06793d12fa6181440b839b05ba2b747b984cf28162cac5a297750dc213fcba84681a372125c33cc62306e910fe2ad989f087d19de38d8dc08c9f02dc3a64439962210e4580462d82aa023c709862982aa01cc47d46278e6e2c3a312cb39015a2be2311c34d270e00ac02e8333281658aa300c33308321caa2ffd3f7019645422fdcef30de23f7a2f8d38d092a2ec43fd8d148bcb199c4658eb889b70f74a5897411096136c46793e68bc733ac8dc834d0056125c24a80cb00d633940eb8cf284130dfc10445c1800e17042dc45df9196177a2f0c55b162637cc67045df8cce5ce22e2ca47089e0fac104c2e3041249c22e0cb3f14aa340c0038b4e8b732e940038ac68b331c7c295c5130e611016934840489db5af4b1d44998aee028a123cb1d16522d4412382d70a0e4c2a1ffc17d027e0ffa23ac5fb1ba511463d68b1c8127155c04942a98c8a046415440af8dda02bc8ee444f800e2c32226c52107c110ee0038b048873623c587442b8282109628081171d8a062220bc10f022e394467d441586c22fd21ffc50126aa045c76243eb800e2c1a1dec007157a114c55f43ad83a20d9a17bc561260d0b96003855f0b810b164e2800712390b065cf800715810afe0038ab6855702cc72c42a98ab6529c7f388530a5622fc3a842a780523962145c17d17110a0e9c48ba284e70f6c22742719bbe3e2c726426d986a5004228424d940e4fea125d5630849090609f817d24fd08ee0a08233822e56dc9694231afd62842117c007162108a67d382178c8a24fa109d227127d) (ReplayFast.packedGroup 6 0x24e104802b036e01742898b05012604fc11982fd01ee47d424a8b0681ef144c03c84db064201d424083c128862bec484890b092a430407b43218a26246c48c8b2515ee1254a2190c10c510bf609f855b0e6e15ac23780cf266214a4581850705a310141ee8713281908ce0498b05041200ac0db805d07220dac0cd80c5116601e405b8233160e1254581807509020f047564233816e19342ad873708de3f9499840f7811e3872049c109156d017604980f700ba2304049832500bb08cc9ea809300ba144c2bb80b9064229aa119c09301ee157c02e8f73021200ac0db82331be602d42af87b1146508ce01581b701ee1cdc049805d1ee604241c88577145a2a4c0be80b92c8e0dac0cd88b281ef024c02e8f73021203dc1198f4d021203dc049920100ba4f542898577146a0c840514233a46a0b449ea84670b1e48046958bb9152a348c0be98ef0ce2043c976859081ef017401581b7027629d2049c10901ee1cdc049823327aa163c23382fd042e22e4923882b25862afa190d8ef06661cac396841928dd08ce02e802b045306dc509409381ee01747b981090056286455e8b352d3e06dc03c809327aa163c2338b2f019e19c4a2e889d11721d548ee8ae70dda0dac57c40f780ba03dc0bcd201161d03de01581b70276287a02ec2330056017491a8079022e05e42ae8f73021202d40c487d9118a03dc10b87b1172503de1198577014600ac02e920102f208cc7b9836b018a199c11483d480bb00ac11981791ee6144c05a83652e8e4544a5083e909221584065832130c601e408b81890fa61f5442987b7096e0efcb9f841b00d6017430e80f72a6a10dc71e436582f208cc2ae83651be605e4015813b046604245ca87fb19850d960bc8233064b02d42ae87b102123dcc5c942ab855601e2119c23327aa119c2c7920102f22c3c39b82fd042e22e44158b0684673dcc119974729420c84248820902f20bf4243939a864300148cb4233841205e411982fd13862c1a17ecf73161908ce1048179005604ec0aa8f73072201e4119836b015a2bca119c0c50cce193c4594209805604ec58741798aee2c14051810900563dcc58281792402163c91a82d100f2045c11983f506d608242c442339a56348c5dc867102fa4e520bccb050aee05e411982ab8336028a119cb050aee028c0158079160a05547b9810907220dac4598209822e1cdc3eb9433176d05e6015813b197104260bc810914ee417c0154179805663f40bc8209064215dc05183f502f20c84015810905fa08cc28998f9036a0dac062866718a20aac2c4432182122c42119c1b522ea152c91a80790a2663e45a98141022e140405a86d7031208cc68e87d306c2214c60984b90c3a4e0a17ec109005606d428998f91a5e2ce491a8079241632041b580c52cae3102084c02b021263f40bc8208821304242bb80a3005606d41fa810906d60314b2b858884535ac49664109805608a4c7e81090413392424d4109805604240da92350a263e5c82f8229041215ac8ba853b00f2128cc7c82f705fa284450d8a170dda0f7438c84ff1e3e0e1c42781a9027a216a17ec501048e0464a2088590f3e2c0c03a944e848f14042b584a315ee2bec1e0824685ef15ac2518a1f2eea2cac59f8501048f050403a871909b908ee31488fb00ee285a114c22900560e1c0da940e845300ac0da938d07ea082428998f9018a177c2c442098a2600acc7c8b370e6e042457c81b5246a01e482f91a91431042601581b5246a01e428998f906d603140848b0509b605e40ccc667119652d4595864f15c905e601581b51d850426015836b0a2663e40da938d03ed00ae0848007194205e40159201037263dc104810902f206641578007048e08a408e8f4d16ed08a605a800703121b5c3e7950f17310826084802b02f20664157800706e2066c9b3838f2b9e031461092bf01663aa47a684d6833304242bb80a3021205e4015937d000e0dc49b3838f2b9e0314610861d016654dc17d8e8482f300ac084857702f2028c0038371033630849b180b30332001c64c800713ee045c4af8c928333001c53d8cb319b601d42154179821200ac24c85632e8e4df49b180070e060dc40cd8c2105a202cc1578c99000e27dc08b850103121f4c3ea92a510a6210425b83bf02f2050451f8425276a2fda0bcc00708525cc464e402b86ea0424003817919d600ac0038ba702fa550c3e7814522fa58eca5c402b8212001c0bc819b19f627644ed8513041206648dc834d036600ac9c386012976616a0ccc109000e05e4542841719d602d436b8189033233943e986e10282214c21284b700d6519c37242098212001c0bc8ceb033633ec2f18a85022e1b5c7b98ce482f304242bb80a30212082411481790fc20bf405a87b1000e2e946f98ba282f30bdc7b9824702f23d345024179894615ac3f0800719b633a45cd84ff0e6e1c649bb814502fa0e148bd87dd0a4a0f6c41f817919cd08a68dc834d0c02188c2ca4209821208a4104823a85fb001c1908b9a84131efc00381b9271a091c1048a2b1e9a29ea123c403058108a6114823b8212001c53381090fc2001c192823b048e0d94289856127621dfc395424782120c9411d811705fa02d4003824712be1782192c7e1000e1b84384819906c908ee08487e1000e08ec1928365996633e46f98cf6864b)))) (q (q (ReplayFast.packedGroup 6 0x5b5477c8f770e49042612b837681ef00ac2c2841d0127144c95a40378056024c01b94cc812700ac01b809327be15bc2b18133112a243c4194093806e0dd202ec6cd1eed00de01b9201012600dc582802b0a2651245879397161900e601591750b324f5429c86c128f500de01595eb012600ac07b8037036e0e9c1d185a902225c8201bc0f7012601740ca8b05061600ac0dc81550a2a1c7c2cc91d507a251249b486e10df60c9c198833306ee095c587803728f61a5c01c40378e8a04243228f47219a40ac8868037023e17240ee41098bf224a44958b43165251d4430807715b500e6a65849b0b0e14e4a3d868d0072042207bc0f701260dac06295d30bc903de288809300ba0654582802b03721c7c2cc98b1289218343099369064e0ccc03f80f72c7e04265868645219a43941a1904881ef00ac38f9369125a24bc931868d0d6d024e0158585083a01740ca86870a2616649b698310a7242547bb405d80ba03dc9ba84df00561cf41b8856f0ac623f4ad584e30b1a4d4406297590e920dc41ea802b0e7a158cb8b86c501261d9207bc513005601749ea85990e3e45d429c87810d825124336923527ca152c58280f7158e2b14322810914de4432084c64527aa119c2fc858f0832187455f8ab108520b84359889d113e058c40a9553088a03846f340f7a2ee00aa02ec02b00ba158c39e8371015b1664a3e8703239a1d9202ec02b015a017455c890111fe3c9a02ec02b0b321c7c2899447122e245495a805d0212161a02ec71f00ba263424d405d922a245c02e40ad956e00ac2cc8b05161e02b438f80f7021314e493b40f78366284c289858708ce0d7c2fc8b0d05c61914b5f92d4815b293c015409386620d9a02ec6130b8d00ae2bb80930146024c092802b246a01e402e80f707820fd405a823280bb024c2bb80a3024a00ac1b5858902f2024c02e93d5015a04242f886673016203c3248d4882f304949ea8467012601740848bbb1a223dcc2c78d2d0a3e3492092c0930aee028c092802b036e024c02e839106d6066c4598079016605e44af811714ed05e6092802b036e05e40494125805606dc049805d015a042407b81250332067c0be855d016a1fecaa187cf0fa61f543ec917d254a21044628209048e121c322844329320efc3a986e12d2a1cac03c86ed096231dc532861d147e2f7a123caad1a3617fc69a4209955e34742ff8d36833f15740db8a3717ae2f545c380b5090e191408a81890fa61f543ec885310822314a20844329325cb403c41998aba144c7b989e717622a344f28c7702fa1fec5b78d15180e1254860412581ee00ac1d381b700ba02b41c8836b0336031445981250cce5c1c66b41259ee632ba07bc05d1975024e588805d812615dc05180930332067c0be95430faa210407b8481016a049402e80ad00560e441b5819b00f20f042208233088606dc3be88b2833f03dc0cc8093016a01740158577033e48d403c83c101460824015419f833203dc09280930aee028c01583a7036e02b4084839106d6066c0628667116601e4b838441146506660498199015a4e2465c4199824a024c0568109005615dc5dc8bb701720dac33380c516d259a43238eb881ef024c0cf80f6824b024c0cc8f4d024908261b584db018a3aba0d2cfff107904960498199034a00ac104923500f211041e084ff274602d402e81090dae043c08e8233144e2df40b7806b024908ce91a802b06d6136c7c74209812606647a6802b036e0424514802b034a024c0cc857708820aaa0d2c1990126067e7a6805d02122e2a0ccc09301ee00ac0cc923500f213fc05681a502fa4e240cf41f7a3ae1dea0cfd3a3033e348a0d2c1091719066607b8093005615dc155802b036e024c0bcca6b021201d41ff8b8c81ef024c02e80ad02122ea49c48d0e815b1564015409380ba0424015809327aa48d48ba846700f2152c05680f7160a05e40cc81f7034a486c3708f1f10a622fc10b8b0c83ef2aec8378b2883332c140cc80f7815a00ac049923500f24f54233805d02124e8c07b81f7041208cc509921b0dc23c7c427816329622c1a119c05d1605082639b93a3246a01e49ea846714162aec55f8a6f0852486c3708f1f080210fc42785f90c7e0bc412641f7a746128c900856b16562b1c59f84ff07ba52c47bf884881ef4e8c5918abd165e13fc06783dd0e3205141c2819f08ae14b4a0240ad8056024c91a807927aa119c02e810901ee07dc0bc8209046604fc056807528862bca056c0ad15ed08ce5628abb05522ad2104c1f701ee06660158093246a01e4900805d06d6136c062819882f3024c0bc41f781ee00ac049923500f2480459b81f706d6189207bc02b012648d403c850109464f54233805d0ad6042428993a301ee082409f823305fa2c9403a83c128862bec1b584db018a2ba405b8e528467144c01581090ad6017404993d508ce48d403c84a30a024e8c07b815524020bda104c513005604242b5805d01264f54233923500f2128c28093a301ee45d42a59201158e2aec55f8a6f00ea5e2490c8837016e1814559944106d6091a07bcb23157a2cbc09f80cf05a1024e01581b71426082407b8b050ab61914832809301ee2c1410486450466085c46187cb00ba042455d80750a0e501c55a423380560e9c09d81b707220dac0cd80c50cce5c1445940f7961a) (q (ReplayFast.packedGroup 6 0x186430b964b30de4ba417882570b765c0c6c340ad87620df405642fdab6255c4b02956685ef5804395833307d90b9628d946f2c9a05ba16ad5712c8a56c2168cd551b1a3fd2157c8b9149a230a029c02b00a60abc66842c59742001c56142c380560d1412342af8056014c667805300562c2c2af8cb48513205c37a917d248e148c290969080a70a240298a3100a62c3a155d289143d0a26029801719b20a241558053104601e427e8b0f2bee2e52155c053002e3364144805319aa052c0d88a5300f2552406e80cb104a330a144c05319aa014c144836b185e2c3c5ca8a750aa655bc0be886d23da5dc465c428980a60dac6178b0f14ea154c91b886d10ee47b43dd8387055201e4384850d23d232c414481ae8553045cafa42098b7a2a0a03ec36b1941014e02982a900fa1cdc91e88d1250e4a24003820914390aa600b822f00a5082641191371685014e00b805306d60aa410482ab17264e2458642ab86d615441558ae309b22ada155c36b0556208c03c84fd2bee2d944ac88c3250e564c5c642ab8556256445c88c322fa4a1c9bb923714510aae9c48b6484132c4466b8b97186205f41048cba85530dac15482ab185a2c341578a73029606c408d88932cad0abe91b886d17d232da155c36b0aa20aac571890f1226191c76888c3250e0e1ca8a913114250aae39b836b0e320aac411807909fa0abc4ac88b91186491c943877329ca564c1c3866d08ce3d3c4ce9514855f25bc4b6965d2a290aae01c8a49246e21b4913821718490aa65888cd704db00e46184053993a0b94580401780a6001c00b824780562c2a111c70729c1005e38f8053072200ac00b82470a3609b4c09822326d2492c19989ea84db014c0038017161e001c5868551000e2adc1bf95e8848f014c00b81ab800e2adc93c8a12802f014c1c883770356014c0038017048e2c3a126c54d2bd1005e38f801706664da2123c5510e3e052c76c8007131a2c245868b07094613f489b98112bd221ac1a4835d06962b34aa381df05ce597c581416d82da05a449041ab80a6001c5878a130aa2001c1af8a4f30222c32029c02b00a606acb3b86fb048e451ca0d89a9073d091e0d597fd0356014c1b591472d121c7ca6d8389083a375c4d6890f136600e44b641ab80a606acc09802b0a361c7c92593690666005c4f58223801e00448b740178e3e492cc09851b029646040ba916f002e003c04641ab9602066e64f82e5193905b630e860f28e6495ca4a963707e605b46d68d81068e3662029c1ab2ffa06ac8ea807906d6066c01580530482091c0158beb14e22c2c1118b90848f506c336871f07121e0ca6d802b04da091c53a824d14e509b620e84731bb626b423b89a0848f153427e802b0af621b48f68247049a2c3cbd88b94849b259c16a81dc848f2c34bd88b92848329246158ae327162f62029c1ab07165c8438f954d0e8a151c8ea836b033600aca6d82410d2610741d388b3048e22c4239849f09ca06bc161881f00a60cc49318ee112c9091e2a3853f0a721c7c2b985171bb609b40e681d11759014e1d3941b06d61cac0298489018a0d9a120c3891f5222b2119c55123f106ae01581ab1935088e1b082408413191c05d848328710776a7295dd2cc506ae533819b23aa2c040cfcbe1271632620cdc02b033607740d589fb033d06ae8ea8079005606ac3708209161629c49208b90841306ac38386e123aa01e42ab871f28aa00ac544954d0e6a1d3c461884509720e2c8ea80790412045c47a88f300dd0826492819e83bb066c0158c9a8337066c8ea807903ba1b84104822314ea238c5874223a3aa01e411188e1033d088e2a6871f11c655bc43692270e9e2adc39a945f255908260cd81dd0e0e1b848ea80790e3e55341c582090446238c47c819e844724bc496806e84131cd48b141dd833606ae8ea8831033f1c7ca6d8389083a433a0cdc37706d62c041b58c9f14ce1c7c91b814110de21c495288a10356066c4c88995273e327438f87090a1a236439785f90c1e4a4c0cf878883570df41c6933b1711067e33686b11929066e64c88e3022e1b848df8f7d192506667d08179877e395464a41259f42047e1df9205192904460d581ad09ca32c207bcbe920a102b67dc98611f26088c7ea40398abe00e2049c50b079900e6b10886d23da489c9d540379d36423413490e4805700ac0498513006e04ec8f54037812600aca66802b01263dac049836b0a2600e401594490e3e511c2b780c51c8a3da4049851300564d0c19891d506d600dc00383a7074622cc1d69666812700dc2b780f70ac600ac05681330222024c44a947b000e047c34b883313961fec4a2411f800e27241628832822348049ef81b8815b03dc1b8802b0e7a158c05640f781ee044408f80370fc237ca08fca31006d0446157803681ef00e4500803681274d8c1ba4039807215b40154039812600dc003802b01ee0dac8ea8d63007103de01b8007132203da049c02b012604cc99084d1012700ac2c28093024a044403c811f0a26166401c80f7268617e430b81b711d21034477411f824a00dc08880790056047c092811100f200aca2380930b0a144c2cc80f7268617e430b8949081a253a088c111024b095c01595eb06ed024e0158585083a2674049411fa4fa4902088c02b288e161420e92350a1215841d386872642) (ReplayFast.packedGroup 6 0x5c19c4337802e0cda1b5c01706f10d9600b837a86a3005c1b9434b802e0dd21a2c5b307890cce00b98a68663005cb62432f802e4682193c01725d50bde12b95f083470c2c0d142e5859e39b216cc53d2a0d09b601583b6841b0b842034065802e019200ac4ad002907960e6896a835713bca17418b9c6221ca0c0c721268905fe1c4966482a300ac877413d86da4cca038c36d1c8d01b61068dec80d3157cbb340678552019c0348111246e21bc9528553002e45fc0a08bf103be091caed8f7d0e3a06aa034c26d19b1019e1548069246e21bc9528553002e0444033917f02822fbc0ef82472bb63df438e91bf1959019e08882e9246e21bc952886d23da21ac9238505070e154c2b380170e6e03e403381df048e576c19f871d237e05440f2818b02f614a4296817f030206bca36813d02b63df4038806d132e26643c787192852216c33783e683cb123c91b8871114221bc95285050156405c31f814102b601ac07686b882a3032c06c80dd03b6505424f92c91949019e39b8719234650a45f3866d01ba55d4166806708ca15140d7984f09ee0544b1f872e81f343a491b4069891e0aa491b88770f760e1c2a9811105b230bc4db82db016603e44d980fd019645fc035807517de32b417691bf0c3a13dc122806903c90b66154923710da489c4359247070e154c39b895922fe1c648d18bd92852309c176866d01ba0b2caba918b18510b0e06e841d2909011600b81e9067e011414942a994e60aa4155c387002e1c0c9b394c507565444174803b14950aa600b838707560ba453a803914910a266418078848f005c0878117067e1c2403c41aba37e32ba088c6e10e12238c03c4017805604445858111002e0db401583448223005c088873d26da06aa088c1ab0222001c00b836d291e03445888acd25120d745099251098e2c220d5c0170356131c088800706e20db4b3c8ae3161a2c2416c84fd0a9a0344c4b41ab848e044400b93df0355091e08880070483284c9448b108223005c1b681111601063e0a597c3024e04aca4289508223005c1b683711842154c0888b8902fa02cc0c791ed10da090453384c7226e3262120d12f192907de2638cf68223005c1b68371184202cc08884c71932052c89b886d10ee47b43dd8189021e32542428e550782324cbe18be105a632a407e4111802e0db40888a67002e0db4a478be1033e4d3c98c4111802e0db408893df1941044600b836d0056070c381855306e2308464e8a6705b6123c282923701661c647f8886d201e07dc06591ed022e0df40888c9880fb128c08b84b710b60fe40ad4053a69a043cb408c94802f01f40158cd1002e01f40298cd8818f0e0c144405380a6001c03e8b0e80a701f464f807d00a60dac61780c7104601e4587854d21662e52029c07d193e031c9e2805283ef21ac436924723da553c3ba40c7818e001c03e82aa818f01f464f807d161e031c029807d06d630bc1788141016607dc5f7940b0c321c241988079048a01ac21241f78a9e32e2063ca7500fb031c00b802b00fa334a063c0c700fa0b0a0d4c2eb2c021fd4193419d82960d449d34199924e001c4e840c7818e01f4015836b18562c2c4d489ab069e2e440fb9376818f031c03e8246818f01f406381990585031e9c480c6833300ac1b58c2a818f01f4029802b04ae0ddc5c8802b14e23b0c1d380c717d6502c37087091192331a063c361296501f600b81a9045e005c06381a9172e01f40ce8b211842066401581bf0ef61f248f6922319f5067600b81a91862005c06381a9172e2c440be89bb137e06640298823199a0b941d380b30fa211e4233848b198a32bc217819d248906660d4801714ee06a400b8198835306a4063855100a609040038ab707061bd491783990dc2490cab2835d1612140c566812f1606504cbe14241818e0aa417b938904810bde5b2836b17110aa60d480c700a6095c1bb82570e6e00ac28d882305ee3bb403c84fd04661b84a05896705e20c820d4c0c700a606a401581bb0e6e3ee49638505246e08cc43686e123da502c3958617011e37ac0ab92a312790906580836b15c506a655b97d91425031e0638017045e031c00b81a914ee014c03e8ca1186206c417241a9802e031c0ccc22f00a6005c03e8ca118622c442a88141033201e4384940b0e562fc430b8361225a32ba0ccc7c71975031e0cc814b018e005c003839101a24bc4ab282dd09fa140c5668b0910f22c0a0ccc737018e001cc438a12818f0904384850d0aa2014c01580c7160206645338505246e21b443791ed254a32c4ab28a3f06fa2f84a09987c818f1c242a8836b1046502c39586110c2e06a40638a13159a57cc58141a994922f64af98c22818f208c38485f50e2614341b5885f23d215441548505246e4924436837d23da489c6588ed1035206bc31f83a705fa031c0228c84855329a419795cd113109060298241278a1cdc64c8b0109fa08cc64a8fa509663952120c0530482299c64c8b01022e3e9464a42418e6e01e427e8241142644dc119886f0dc220e4952940b0e562b342fc861700e64aec581424180f213f41b58737005644dc119886d10ee1b848f687bb28161cac30b824105520cbe51d939114d10c9e28d8eed0e565fc43674325af0a2c8a190c84d2c6a3d8217bc331065e1cac8f4964b28e50b9612b82e505ee))) (q (ReplayFast.packedGroup 6 0xee420987a100a201140038c95192e5e14b46812480d30144022814b000e327c64c84fd2aca0df40348c9722a603746498c95035e122c05a817b0fa101a60288007193e1cdc27e956506fa128c022814b00d206bc0bd8531192901a689b886b248e01440038c9f0e6e1c643b986730cea13f4ab2886d244e154cbee80d901960df40288007226e21dc3dd886d23da327c4ca898f1326011428d814b0aea01a4649818f27262f84274871d2e460f340588c2105a603d2058c71d05d607ac1638251254101a689b886d244e18148f6886b02c613f42518553000e551cc788519028e050c1a4852d085a02c4034878b0f2e3084445886305d6422c25a874b078661aa0cdc051000e066a089c1132f21067e3709310831b04bc3849161232a0cfa088c2e1022102462ba949105865dcc0d78541012105de0e981cd06710576959829c82b7008c1dc943f0271053ead68faa80a301449e2804481f70e1c1254051870e014206acfb91f560d0c7ba4051808a572c0bd81b1029601448b4814f010609bc02281b12b9605ec0a581ad2ac6154c0c680fb23da21b42bf94091a1227844ef80d4829f01140a5855302ee05bc27d810f205101461c3804523fa06c402892851f723f1c1a08faa81f7154c8f7962080a301140d8814b035a032c08d806b23fa00fc0878575002e294c02883a900f20b3c89b88a31d6221dc37087bb079a03ec0e6848f13da5452096c69d214501866e08e9b044e3ad2028c4ab0e3a014403040f98e424e7203ec3cd0bae0e6a028c51b0df61c747e2404580a21414c69804480a301444fb4067891611e464998dd192d0116022872300a3011498680670a0a48dc43792a502ba019c028804500fa03e4a058123051103e691b886f254a03e203ec051008a019c0968c1506de01f417996a8825b01f40918c6100f204dc16d811705da3c6a03ec55318c245fc5ed405180ce01144d88067246e21bc952850502ba0144033923710de4a944369227008a319403e80f994b62f6a028c067246e21bc952850502ba01146328737070e019c91b886f254a21ac923886d0a0a01142bb805118c2123c8d181410e32296c62d8f7d02b61dcc5ed80dd18ae01ac33695750c3a3164a11985480a30e1c39b8067246e21bc952886b248e01142bb810f022e01e438c8a5b0ee631844c0898317b619b4338803905da316c60a80dd22860b34165957503f2093c01296cd094214dc028407db126502a033c045261a03e4539807d00ce01140a7812d024629d2096ca770e32154c39b812d10d621b492392270ee625fc3a8414f8c2e1864534808f1476236c1ac8e12825b5e1453540f980fa29dc1c3962110da489c8f680450aa614340968a750aca4d343809579021e053c07c818c825b085c53540f982f614b429781af28da0374536407d80ce01e408e84fd008a04dc53b946114ea3bcc09d89f480cf011452c4053802e3f02022c05300ce001c02281fb132a26449ef8ca10e3201f49a6943f0a1a043c098931917c2079c07c926d06d903e60ef870322820f3436e91be81ef4fac64a404580a6019c00381fb0a0a48dc4359247008a264464f80f70e120bac5278ca12e4a1c64ab2877306fa19b407c812d17c103de0038141246e21bc9528505033e326417a861903be045c9ed8244808b07ec02980670aee001c64e8991193e0aa438f838d131a26f464b80450e12143407b82e731f604b4649866d08aa325207bc477000e48dc43688150aa62f8498c8c95021e1914214972b0991011638f80071322265491b886d0c0a14142a9819f19320b9c0ef88e3079201943708135007e5764022823d0b3a03da154c007132248dc43592470a0a154c65087192aca50a41be866d00fa1c2415482e702590aa68bf8be080fb001c0a0923710de4a94436860510d614142b3819f1932238c370807c848f077c19f405383f6014c0038067002e2644123948f116e067a123d23710da001c03382471841014e00380671842014c03393df03f648dc4368007048f091c64f40bb8a764aaa029c00700ce32740338053055207ec91b85050e06001c610856710d621b443788150c0a4a944ca89911942050438c807d193214340f380bb06d9079e381873f0e820f34a3a81e7207102eea1f83bf000e18fc64a84830176110a03ec007022e12dc03e815b077e4ed464942a9800e308400b857700020aac64e80070552299a155c70906e21cacb2583cc8553133491b886d244e47b4003811726525f1c64f40538552019c0fd8007184248dc43691ed000e014c0cf42a980ce001c64f800700ce30840fd923710da091e5f48c9483f727dc033c06705e20e1c1ba412d83be0ce419f810702620b0c8aa4111890a5722033c067055103de0fd82b70259019e033838b002e1c7cb9081110f060eac8f485473101019e15582a9246e21bc95280670222050452d80f717da077c12383cd06723df436e91bf195503de0338cd5185a03dc65b4067855615dc0334207840e117a1edc20b0b250f4630783fa831709a40c543cd802e576a1e4c0172d4d0f1600b9312876f5c249e143ad805643ea1cdc01712e9028e00b80a28733005c9ec437b802e3c421bcc0171d7d0dde00b94c486eb005c1d542c180f20b0207fc71d01fd0dce2638e0c86e31c741e4436d802e4c0219dc01706750cfe00b833e8673) (q (ReplayFast.packedGroup 6 0x2b40db81790e3208a41d5862706fa1dd446692a5142601cc1b08a3f1c26140404787a300f108a6174822906c242341708b0c845302b4114808082f32884039836102f2384c113cf73011d05e61b0817921190206585816d015a06c455b941f044e0ba40cd806996162c441c2808125c221ac4898b072fe601a41924227815a06c455b941f161608365888627041a148c1f0420dafea2c320d7d02721be086c71140ad844e02b208dd389155502b605682e9023606bc56c826f055106be06c80ad1599046e05681f90716557a056c289035e08340568a7106c2046a155c2e11a890aa605183a885132c2c0d7c0ad01b205b208dc0a31f5902b617480ad01f700ac1d940ad815a06bcaa591fd023600fc481890501f509be1c381f8844f00acc4e40ad85d202b210bd1fd02365524ab1803f01ba588c161420d8712557a0fdcbef27122fc20fccc1101b20ed20f3c657227a4a84bfd41db97224e2466941c581b202e20d7c0d917d506b602280b881f3129c28685650e0250fc9a686fd0e1a1da43b395792f5e013489e853d24da040c07c419f807202e20cec5770171066e00e800f018211220bcc2e116a105b65098b0f0a0a296c953975e828f5d9485d409d813a2f9209ec12f0a1e1c240c6813d2f8613dc8df413d867e04f419d41438a0a04fcbef956e827b0ca4c8d40d9808a0364092c039024a2e5466c8f4d19710496022850d00720494022850d271202c465d412581622e32088cf51061e3d4a07ac04501b34754a66407d84d2424a038c7370a0a08ca022c07d00ca01e401c857700e2044408e80d90a3603d403280d90aee00e403e80712a1a01e4088811d0276011207acf3911463c0407a819e81b301e4088811d01b104462bb803900ca01f4088807100f24bf41be8124824f049c0e689b8824f19743b386ff1e261b3c30c8b5d057209440698efe824b00e4c238b74822301c41b78f2881b315dc01c807d00ca01c406c40f58022056a03fd36931da1d9a03ec07900fa533c03c807d10ae044203ec07f00fa0194b4b855318c2123ca798c6480ff01f401c8b7480fb04940328079002e01fc9b380f5021e4f2c9bd871d2bb21c8438181772d4601f44cf897a80fb05f403c807d301e0dda092c06500fe4d9c07a810f00ca01e400b93cb022300e45c640f58e064dec38e83cd0e4247a40bb833b28e60c24b25802312f501fe0328079007215dc0dd807f1af2036203fc0170e064d9cb5192cb2a220ba4176803b0fb601f2032c07900ca533c03c8065061601fa034c49302210196032807909fa154c2be886b22fa01a40be937724b231941be87f680d3019403f807880cb01a44db80f50aa601e427e857d10da181409280652bee372c66c406980f213f42a9857d10da47b407a877b02fa1814092806500d20ba44b78dcb2cc101a607a807902fa005c03440f581ea00e45ca40f58aa601e427e857d10da18140928065007203d44a18dca81eb00e40938b9700f213f417880f4824f00e45c9803911822e32092c12700f213f489b8129024a2962094c86f254a21b48f6886b22fa05f408b813f27ee633cc80412780722dd4092c0170aee00e4ac1411f8b3e0712088d24b0c2e551207bc70302ed01960e981cd00c9036609b81bb1de501c606c807081eb59741ba40d9827a1c0cb51937b3132523c093871d061201f2048d713040a05ba038c1bb00e101fe01c8b752ab62e52034d4e724b1019e18d8edc808b228c7dc83111f5500e6022851b00d2052c028800713222654650871f007232642538067136a0d2c0cd802121ea62b4394403980a201a40038ca127be01440348007194226544c88045193e00e48b7955b18a900e60288007193e01a46508045193a123cb10955b10ee31543dd80390e3e26544c8851b02960e340c78be105c20244a39807f130d02460a5812b024e024201cc577000e014464e962110de20e44368605193e556c62a80391842123c27e806919421c7c0228553131a324c64e871f132a264428d814b0aea325c24f838d033a03645f081df05ce0194be485f302da256a06cc07726a5024e32898b080d3014400389910ee201a40498c99287e4d341df810f293a3252049c093008a052c0288007226e21ac436924723da036462a811d01ba325407a92fe81b3036489b88770f7621b48f6886b248e024c022851b00a2001c4c8877100d226540a583c5193a037464a871901ee043c97f817b0a5e51140d740f7808a052c028800702ea5f0c035811117c10366028800713221dc40348c9301b2315408e80f681eb05ec29781af06fa5a6a06cc051000e324c245913710da20544ca8991008a0f143818c9d192a083405a93eb07822f84221810f2e1a5d22049c051000e26443b880690aa6325c23c857f10da20540498c99023e50fa049c051000e325c0498c5510ae3252049c55308f215fc43888a110d6014400389910ee201a44ca80450296005c1e28703193a60040ed8c3f01960df40d7876d0c7e1ad464a80e32a4101a603480450a36014400380931a0e31ccaad8cfb19d602c62a98efa812701a40cd834500a2001c64f8c5501265e1464a409380a2001caad8c99008a146c0a5855310d621b492391ed244e5f343708cb128ee0df40d7812902f21322034c00700a2066c6508045029601a40978ed90e1245840c694730126) (ReplayFast.packedGroup 6 0x5aa0bccb59000e2ac2096c12d213e429c34f90a8825b04b435486a3215904b609690a082d73cb435386ad2235059e35286af222905760628e6880cf019c77341539b0e41ec12c4147854a0a8c0694035a1f600d481041319ec63f6c1358e5e813b02e457e4093961a120c58240819b5e077cb869141079a05ac0b297c9238d01fe2b193ff26a2126a00dc01b013a01fcb51865f0e0605dc9b3989906de158cc3f80930b4e10740ef97470c3d01fe04e801b0e0605dc1b782e907560e1c04081bb098e01fc4d5811b808a244a07cc931008a27fa04ec01b06de0ba41d5838701f21b8437b87010dfe60d403c8127023615bcae285630a2604dca648131013a1c840d4816d0e62023c2f68bdb109a5b84004800d02a606046a68d8b0442367a093c0230022056c0ae411b80360dbc17483ab01f21bdc04083870376049c28d86ff04ae0e4408d85330a6a14dc29c875d0336051c0b3960109ee4a840ba862104a20a6414a863d13125634115868f03fe021c24e91792226411c8358e371db5059e3ae85390a6e146c12b872702f2412c0d48fcf2022179c250806902ce411c88b8e21214a0f6c88c417984a218f45ae868f3162127479a41478336146c3808165201644940c0829904a247c208dc01b06de0ba41d580f90dee02041c381bb024e60d437f811b130202740d48fcf094201a486190470686436208dc01b06de0ba41d580f90dee02041c381bb024e1c04c1a86ff29923c0404e81a9023503e600d836f05d20eac1c380810e5654440cd81472b8a158c28980f90bd204dc011815d8346260a0a3c76723d25a9439581bb0a364da403f84f3002210740ad952316f205d2098c8df1212490449c411b894201a487a40fb82920c1a04ed3792af9024e96283cc8103006c1b7989c80d32f242358d190902349a032c075243d017e769867701ce03b47154051a07e380410d8fe88037020402882f302621e6c00d8e5b0c32024ca7f841c803704c4028808103be0bcc04e813100a20bcc040879b00be088c0ef801706f6006caeb8147007e0574034866080bf046c028808103be017c179965f031a01940bc8cd08103017c631808100a20bcc07d81b500be2e5402882f3010200ac1d5837d0236017c0a281db022a40ec65c41db80a20bcc04080fb036e017c53a4179836e03ea040c05f299a0202098c05f02360364668411b80be2c3a040c08101b22c3a040c0b9169501a6318808080bf01a402882f30236077c0bc805f23ea076c098809d23ea15840ef802b05e64b7c3bc86c72025076e2b0850903be0f24b35870f001a4f1c1db967c80bf142401581b700bd05e6028811b00d200ac1799693075606dc1bd822300365754aeb8147282a00fc7b98327224a19843188398828f077c179823d056644941cc401b8a2605b411181df066e0f2417f801b001a008c2da825101820e6208dc0690056014417983b3075606dc0a391b10236024c72d411b80d2046c2bb81db00d20144179802b076606d40a38371036e46c42b084a70a2605e41e8856f29925ebc2bc984b03d207ac38285b504a2466c49d829883d715849d941e980a20bcc01583b3036e46c42b085130ade5154a1e8be5224a515c950414780d2144c0bc805105e600ac1d981b70aee04dc0a394c903b702e45794179860660d436e872c828f046c034409d8ac21424015809d0016051a0b6c60f2fc904beb458730813b1584015856f0ef2027485d40ad87760ee420d406980a202b403483870f3501a60568017283e01a406c81da815b01a406c94cd0171024e38e86191ef21fd4c1186cf03c62552040d555052501a658580510102502c370809300d24f14588873704661414509409396160144040806901260df4a0586e1245a2c42049c0510102502c37082f300d20ec40dd809316221cdcbe68233055e140c1c28aba80d301a4040c12f070e01443cd8b0b01020144179812f02da284c0a08505045221bc952886d0c0a21ac923838716222c34489890f15e605e439b871923460d6ca03807928522c1c701806b0cda037458180ad2aea18741e7985482db0e1c0d88216810301440978387010104be0978b0b041a2ada097c05107120202056c0ad09ea0fc445a40ad886211942a283f681031e6c3fb405f825e5542028c05f17de0144056805f036a05b404081fb16ad020608d80518102055402f80ad037605b40288bea82db017c566408180be02b404081b7036a2834511811b2712291208dc02b283d020602f80ad0102046c02f81f8823706c40288a428103017c0568a0d03620ed2034d5312c21017e056805f002e0e8c03487f7038901a602f802b00d205540b68b0a80d302b402f83a3002e1fdc0e28069156e06c45094069815a017c01583a3002e1fdc0e283a7032a06ec28d80811dda0c840e6806881032c2c3fb820c80bf628c02f941f05d202b40da81b701020eac79890d505c2088408d82271c31046e519811b1559017e040805f015a01440d88a7106c20e1cb6c82e900a241fc1708cce83531c8428b97e080bf020406c8cd1010202b40dd80d9283e02e4174851b04de066c776832103d607a4144941f05d2146c4ff8819035219fc128802f2c4a017a137c26f05134e245c8426f97a20aacb80964e8407080c6fa4229af7a5d7c2478505143905e6509944115e50206a0f808105d2))))) (q (q (q (ReplayFast.packedGroup 6 0x5c5406982492e4102b60618007015a12bc94540ad8186001c056891e81fb626405d40ad815a007c07e834512a503f6011857700a6004400c801f01f2022c04083b901fa01d41e08de3023f0d140e040fd8186001c00f891b01f310741dc81ca818702b400f8081017f0d144a340ad8046141404083b900e6275ca1f89cf13925b1c094891680e714141c187e3255a23443bb866d1e9e034c23380cb09aa1602011c08100a6008a00fc08100a6007c011c8e7000e235a00fc08100e602b4087892b01865a0c48580230032004400f88510a02245c05f805301fa047c0cc81c301f221bc9528125120204fc0b082471209049600885b325122374498411f81fa020403980ad021e24ac06196831216005c01180190022007c428891703ca014c09281b9023e158c92d876912621cd41cb411f923e24ac2d6859f023e24ba092c91f12560ee42d6859f240224bc33086450b6e3f6207ec08100e602b4087892b01865a0c48585ad0b3e1c0c49780fd123e047e3308645075903f60408073015a24ac08780c32d06242c38180fc82375c5448d40fd8102014c0e1892b125e16b42cf811b123d030e0408053077212bc28691b109924a2c07c891f0dc221b4322973c815b043c1dc8007022e04544e78fd3130901ce0408053083a0ee400880230b4e167c00c80ad0112030c48b892b120a0da40398159254a21bc07c91b12e7e04d448d861f08e903e60cc8a030a0a123c2bd40c38032004402980ad01120204003896900e603e2056c08100a610740088019018601ac04585170c3a02b423384910332280c95e40c38102030c003947101f303e40cc8a030072050c4a340f98102014c20e83b90022008c8d8973f026a2704b3a8dd081870204029841d07720044011801f0032245c06181c323625cfc428891b00ea0d7c0a0815f123d030e029841d07720044011801f0032030c8d8973f026a214448f8eeb1235030e04089171256066450185050f324c0a05fc08100a600440118147026a030c00388d7017e070c07c88d7017607ac008801901120becb8d890481f3030c003805311ae008c0088147010204d405f8a031256066498188770f76123c05d81eb01f203f405b891e81f3030c003805311ae008c0088147026a02fc1dc806b00ea246c28b8124817f24ac008801f017e02ec2d6859f0056199448f80f9023e192405b8c7b1c7a3a5c0ab8dbe8187051c0298011004604d400f80bf010202ec0f5841d0032239c48b89cf0166045c7198e2d05f6070ca3880c30922022c6d941478b5a167c1dc943f0cc6020405d81eb00a6004400f80bf23620d940e189791f2a051c3c840f992565c1c48f40818036004400f80bf0176167c0fd815b01020bb407c415b82b6006c2d6859f0cc907ee00c80230036007c008965282b7006c00f80bb00a610742d682f10d120d147a78495037609541ec40f983e2047c06ac3a72425020600d80bb0022167c0fc8367002e07d2029c08100a603e404080110b62008c182815b07da05bcb00963701a903e60408fc101f2049e00d836a81f303e44ca411b8cc24e5a07cc0071225020604081b30362066401c891281031074040811b300e03e208dc081036e006c05d89710276046c8ff892682370ee4a1f811a81f302040db8971024e280c1dc916100f203e40fd804509fa0d4c48041fb92ae249c9c489fc824f167c00d85ad0cd202ec00881f5023e0e9c17e4081810206fa08fc0bb03b6051c734408192e200ac20e8571002216b42d880230b4e167c00c80c3092a12442c1811f0cc219940fd820b04f20c2444a87572a3a02040fe808d0c3e22349b38962810300ac1dd8081024d082e1dc943f12e200442d880230526082c0ef830502b6085c003820d02fa251a10bc1e51e1e242a106c007130a27244e784271381082e00885a70b3e5f9c30f936683f7167c20e8971018612542d686610cca124400885a700320b9c046861f26ce056c0e3c51b238a580208fc41d12e2030c24884950056146c0088023003e169c00c811f028e076c8d681fb038e5dbc398872b09ee0cd40ba41c78022167c173872b2c0207d419a81c683f7004400c82350119047e20e897101861254015802303f2047cb6e876b0e6a0f1c276838f0416034c15a81fb03ca001c4ca420b8cda0adc0fd81e5000e251c23889da83f740cc8399080823f00ac0fc80c30b6607ec08f841d0ae244420fdc41d0ae2008c00f845b05725c840c38746818700ac20e85ad0b3e030c7a793fd0d120af4158866103f339e414c80ba83d70b6c1c941e5922e0b8c49541db853656fc05d40c7818e4cda0cec36909fa15342be8877104221ac408838102820d541ce820b0f99049630e946281b30ee46f787b8817706745718007184203d4022850d094e03641dc81250e0215940ed801723c25a8c6f780bb02ee13bc8cd92a083b72b8c0038c21008a03d40928c15088e048a0cec19d185503660ce8ae3000e308406c804518550366a1f8c2f033a0364571419d95c6001c61081db11da5a7c289802b03d607e40f2817f033907e68fa8e510e123dba0f5cae303b615dcb4a870901720f5457180071842076c91a96950e1206d4b4f813323be2d9460a8f671491076e571800703b600ac7e0419d833a2b8a0f4c35b2ab903663a480071842036461541db9ac630820b3c2cf02ce) (ReplayFast.packedGroup 6 0x2ec0c98017231e39dc0ac959f12ee56843f68183099636840e5807904c627a408e811900c22832163c2f10149042e08583c90601016e848805b04d23cdc87884b321f10b0e5088a6314ca00e4abf417f8c6e086a008c01102fd079e00881e6831f00440c7424b8022092a157c0110d6d0aae008881884db0044136402180220082154c0110fe90a6e00890c085330044825429580223bfa146c0112c0d0a2600892a0835700440d5406f802201ba13dc01105b109be008865884d700446ed42618022375a12cc0110ca5095600884f084930044c3f424780220f1211bc011304508d6008945a84670044345422b802245ba114c01126f1089e00892b484430044931421f802247c210ec0112525086e00885b4804b0044012421795f200e45bd40198ebe0062107c17d2b6906be0d7820f043a087c709420fa65e4062106c01b1e49082e1ac90088407128403495ee80cf019c10183191e0d080e7db831f1ea5044610198570221080e7728ee7061a3b72033c0671de107ee8948ff283d70d5c1ac8ace83cb4014846830d20f9061e0c38d711b3a0c546c74187830e35b46bd4187861a0c6c6c9415b82b63a6418a8e8c82b70c3418d8e9080a30144598820f0405055e0088eed1885035600d833d01750296093815b003602ec0f28017014a03540f5804b2d5e009a06ac01b002e02949e0815701aa01e40f285fa81ab055c0ad81e501aa006c00b80a5278202ec1ef84cb0992143c3be4159803605620abc0a500363ba4176801103ca029400d952f324a002c774801701020034a7680bb02b6055c3be87590ec200ac0fd918b04aa18dc1d883870572061c61489f11ac107ee0f2801b0176009c0ad418b83f6082c187818b1e05082e7178e7483f7366c12e8263061e39fa0abc1e5014a056c00d8ee9002e580ca9799250082006c05d8fb905da15a40ab8dc104d238220f5d00b06e615e20e7c69103d60c3c0e741cb839607ec85b831721c507ee0e5831d061e432a0f5d0771d1e096c82b415b83ca056c7ed41e58276049a0e7cd9b1e11072e7a28f2106223caa0e0c50d10b903560e0801b002e02ec0c98c61183a02940ad80d5039e3ba4c92804103ca3ae4872825b20da072c88e8243056e44820f2c01b002e02ec0c98c1d2acd073e0ad80a5002e31840e0801b002e02ec0c98c1d01aa42bc75c825b20da439439581cb802e1744af381f520920c8c1a190cc83830044052832f0036005cb0194d30b36167404093e282ef399483b82651d1d02960528161803602ec0c9836a81ab0b3cab340a581aa02940ad801700360dacb428305060e1b7c3b285651fee3d2206ac15b003102960ad801b0176029406280d506cd057eb588cb70c8e32e2062c01b0189029600d80bb02b602940e082a505460e9c8c5802b02c1029600d80a5054a0a8c1d3918b02bd0296052801b2b760daa052c0a50036462c0ad80bb07420e8c1b587610eb207040e7817703965a1404f8387030e356c6af41cb803602ec0ccce6503323bf20bbc01b01760e840e0918b04f6229c0bb81ca839f006c8c58d691ad63bd40e5c549014e0e1cc2541c1838209ec0e581cf04d611fc74041cfa0ee0c3484341cb84ca36120e0c9731de906661878dd882ef35a46bb8d5282bf00acb668c2902863d62052c01b2316056c015836b027605dc2b287650c7202940af82a502c105de77b827b02b6006c05d817720060b94731828d1d320c54733417780363bdc00b900b06d6095431b813b231600ac1518161ad9a30a40a18fa282bf006c73580ba82b7006c333801702b601e40af9189278204ec3af85fa82bf005c00d9541060602ec33381930ebe3fca0adc01b0cce1d8c3af815b002e5504181801b01763fcc0c9415ba3125eaa0acc2ed13dd051e0598a968287051c0a1846f08f2349a0a3c47b090e123c68f41439a6612146904135805649d2098c65d017504a6a9580ba824b3d8c7d583151fbd047e4d197ce8103020408dc007121d0206040899081f31b2c0ed40d385ce02ea061c0c103b502fe2ba8548815b07440e684492a6602ea045c2950db202ea040c0810116006c05d819303a207340e98ff30ebe02b416783a11d7602fc806905b04c2433205fc1cf0682569a056c08b0102006c05d8193039a074c7f9875f03a20bdcadc8fed061a3644ad9408b824e02064c081cd03a649aa039c01b1e1602ea01dc01126ce1c0c00d801700760f34b5185cb00ca08dc0bb93e30c6202ec0628f0a80cb0f341cd98bb03e1014e0088767000a158c28985e8804702dc3268667018a3a8a00fc011121e0d3a00cc01b017600641d381308033006c17e80ba802301cc00880810331004602980110032007c07c808b0046020420e83b9092a47d405689c1139259d403240ad800e246c48f8481124501ce00f8345003e03e404080730aee014c0e088f080e702b4040857700a6004400c801f01f2022c0118073068a0704b8a894a815b0204056801f01f2279c011857700a6004400c808b023e5c52056c0ad0aa215dc02980110032007c07c808b004602042d885b30b3e40dc33d846701a65c84065837d04924ea4435917d2fa202fc003811a815b02b42bb801f00a6004400c80f90116008c20e83b9018650fcc1796731c3e279a061c0530022006400f80f90116008c04085b10b66167c50489e30cf6)) (q (ReplayFast.packedGroup 6 0x1c63708161002e00ac00d807102060b14540924119ea1c0467f87bd06fa1fdc0514103822a053c058810301d6098c7ea8fdb0d56034c7cd411580e2006c07586e102c2005c08a816f097e3bca038c01b1572053c58e802b1636285408180eb0dc2098c00b808102c23f547ed923b0d561a743428f9b1fba1be43808705056201c41198a071d9105be0b08907022a48dcbc585b880e300ac50a8b1b164201c458f414f85d6098c00b808100360a341a54111820603ac13180170036044414085db029e180c0b7899b1a9601120b7c0170102006c1a587010ec237e40d59600829f053c0b083591de5053e00b813702471c041a5411181d6053c0b0410381d6006c081811111120d2c3708161002e048c1654111802e03ee19680fb24ad040e08880eb002e05840b782570e02040a0b7c161002e05bc89c897c8207040c0a7c14f1f71040e0f091390272040cc8a41118c3a005c00d8111026e0f5ca1f834a867315cc31a947a822303ac0b08111045a0ce41acc3951f710ce677286f31dcd0b2e14785d91de50a3e0b0802b000e031c5618a0b24760b02079c0f3051e421c83b830f1e2d0a3e14782cb061e3c6434e8f148597421434e9088851f41e434e907481e703cc35086ab1e82431c18790dc81e7436c079830f1e7e1a947a140f3a18a1a9486440eb803600ac0df40e992fa0582072c0eb01ca36da070c0e901c1013e71480f3009d0a0e276838f14bd098e12b828f0ebe005c0b08263250a3d22131cff302c1095e00d834a8413123c23d8cee8393005c1ac40c78412001c0b083570392031c58841c9839208260b0835706fe0e441a58007005626d45859251161107260e4800700562d320e4c719039205820fbc34f0566002c18a823e82c3005c0fb816118a907de00b81e9800e2bca0eec48f03b9072e3918af281c3560471480e11d0d05ae64d80071615059e2e88329064a07e2096c12d02ce1aac0b5417d857607e207ace931c820c5c75e40b18162333c104801b005605f45558023152502c60588aad143a03d4104417d81622ab42de9697150504f69878707067102c63b88045961a072c0a38553008a006c0fb817d016204f4556956f10da47b4bb88d2c827b0e14bec93891c224d3c55540b183ee02c463081cb028e01142bb84c7027902c60e5814700722e4c0e58147008a07a412b82631a922ab428780b11a59098e0be85533182006a12bc1cb028e095c9a6804484af072c0a3810f03ee38441c28cd683ef072c0a380391725072e22781f7163a02e42278b1d04ae340c0e580390505095e22781f718de2c740e5825700722e8c0be9135070a1f748f68e35268233da12bc44f04c607de2278b1d0396095c5d18399059605f4bec838524b207dc5414399889e2c7412b8ba303960e64abb88d08733072c2278d030e6e095c91c8ba284af113c58e80390595055e12b92e880cb095c032402384ae008a05dc1570175070612b81c082bb095c0ae419b833602ea00dc01b0175048612b81208727095c2fe438984ae59221c1c2571ac90dde12b97e28143095c050437584ae192a136c26d01750dce3bc80ba85530aa405d437196ba02ea1b7c98901750db612b8fea86d7095c6fb436984ae521a1b2c2572c050d8612b8f0486b3095cacc435584ae56a21a8c2572a6d0d3e12b97028693095c4bb434584ae64921a0c2571dd10cfe12b882e8677095c63d432f84ae4f02194c25731710c9e12b95c2864b095ca69432184ae18e211bc23701750c6612b952c862b095cb71431384ae592a185c2572ca10c1612b95b88603095cacf42ff84ae54ba17dc257231d0bde12b918a85eb095c8c3428f851e02ea148c29101750a1614280ba83c3078405d41f584ae07d2140c281017509de13b80ba850f0a1c05d427f84fe02ea13cc2790175094612880ba849f093c05d425384a602ea0efc1df017507be12b81ee83e3095c0f841ed84ae07b2179c65501750bae17a80ba85d30bac05d42e784ae199a172c2570cd10a7614e80ba852f0a5c05d41e383c602ea170c65b01750a4e14980ba85b3095c1b542d384ae0d42166c56b0e32050494d8f7c83cf1584284802b269a1c04a1f86fd059a04d43b3804d0e8249b40f384c2859b00ac6f7870b2d290b2e22781471939098e05c8b1c839734140038b50828f006c05d8ccf028e006c015958683270bb4030413d803604f403c8193008a13f42a6835316a1064e5a48d452712350a0c1c01b0176006405580612b4501de51d807714d1018600d80610e06570a0acc019003601842ed81f10016359405d81592e063c2a0acc019003601842ed81f100163594b2481f90c721dac2b1802e80c3006c0ac85d700c2060c39f8064830700640ac85d70036592409a802e82b35a8c0304153ad9a30a40a18fbc80c3006400d882e8033005c09d801900c2006409d8017003602ec0ac81531aba356c0628d872c8616ea0acc01b0176566418096850b75054e00c813b003602ec0c981591f120c541898f991dc61d7c0a94159803602ec0c9801902760994c2c813b003602ec0a9875b0ec603142dd8d511a9e56a20a9c01b02a602ea030c01b0176567cade89ef287500660ac8061018a006c05d819300323fca0acc0610276006c05d8193002e047436d928500cd047600b830280c3031400b801b03de07b4bd3813b0036) (q (ReplayFast.packedGroup 6 0x82053c6c7032d026607b824880ff18dc36740118a260042039c079193100069df807300fe037400d800102c24c5406f909709be139c21080a70132187410582708003037c26f84e7084214d430b858b0001037626f84e701ba108206fcda709be139c210931501ba006c01584eb22d6070a06ec61d0691029e27384df00fe10842e8832905020a1429f84ab094e13a429a84df0ed61c443964099808e139c26f807f084218740f9407fa27213a426f873080e7005c6d3402980e6006c0e2802900e6006c062807f074e064cae34073805201cc03f801b013204ec0ca409980e601fc062801b05ce06b41688301006e502a039c0c500fe005c039407f818a006c318807f05ce0b9409382f101ba006a03fc029027601fc1c383ab005204ec06f96a5013201fc0da80c505e20a8c05340df8c62006c2e991a505e209f4b54807e813318c400d80eb005201fc09d838701f653ac178818280ff18c400d80df013201fa075c00505c902a605b80b3166d026601580c5003602a4289863103a2175c04c82890e6101fe3188029018a006c075813b074e0b942eb807e81d703ac07d86310036175c17280290376074414a40eb81d603ee318801b01bf00148d240a7854a30a40a18eb280ff0b64ad14029803601fc16c80290c62006c03f82e50bae03143d3801b038a01fe01480a7014a031400d8fd701f60ebc03f82a301be0a940a9407f8546029400d80df26ea01fc27082a508c903ee00d82a12b4503ae062801b01530bc4ad140a7805218c402480a70152002c00d96e7002e058413e801930320be4add81f70392182c25480eb01f64fca014c01b018a00a472f41c585e20b9a0d8c48f08f62cf20a1c467028645cc034418baa32333c2438c0a82b3385c70782111bf503e62eb804b03e1037e173862f2d4a174c8d240bdb10a006a04ec0f903c1022631885d705c9013e0f48af48027072c009815902c20eca009c1b1013a072c00d8161036e0e94c94804f0316078415c825f0382002c0098631017a0222027c09d0396006cc9481b1074a06d40b0804f062a00240058041038a037c24a803c838b072c0d88161013a013c00d8315008264a41d2825e838318c4024404f836e006c1ba813700f20cbcc9483a5010207e402d85db06320ae40058041009e01242c185ab048660b20d8c1cb05e205841d581ca835b006c0cac26f1eb9056617881ca813b056404e81cb05e2006c0b08f5c82b3058404e81cb0036056418082f904dd056604e81cb02c20bc404581cb013a006c0b0826e813b072c17881cb02b20274040819504b201820cac1cb2c2206520acc161039606b40ac818a835b072c00d81610c620834ad141958396071457940bd85e20acc024823d047e186c05e415985e2056400d409d839602740b081bb2dcd056604f834f02b9027604e81cb02c25b4a04ec09d03960be40b096a8813b072c00d9929036206540b082f104ea568c0e5801b02b20c9c0f681c1039602740d682170586153c56542798d9a1b1c0c54275affa072a137d49b29ba3c2a121c5a3048509767ae83251e15090e2d581d684771544af442338e8a0ce206cc0d9287d007e01c801e8143028400d410383a2040a118c37b010108b61b382968093012400d41e1aa660a4a0e9c331010106960e986db0435065e015837282b7295c58440fd88de0f040cb80ed01ce06948ae40bb9ee6001c015851301fa056c50c88d51436078450f8737129a08cc11680bb046108ce174909882b73dcc0ad8de50447001c581415b9ee603f4111822d05ae144c05d815a845b0b74003839115a22b540b7819715ad056e116802b05ae0b3c0cd82dd1ee6001c1c88ad10c86056c09a8131051908b61c08940844703f42898f73000e2c8c6598b2f07ba141c251822305ae0b7456980bb15f204641664223800e379459140fd87224e8c26781b8815b144c0158c3d0e0603f409a876732521b2c05641e18a2600ac2b181350dee1bfc77681d6826b144c01581350ece4c7439f826e83af09bc0e7c2290ed5065e0eb80e3032d02ee30c822328161bec4ae80bb046d062e734829c830f16840e685af05ca1b620bfcd831b1209746d1416f81ca001c11d415b9656001c67140e58dd62982070d929006903762eb95a280ab125434480dd01e5013e0278e2101ca01546e2404f81c2013a0a7cbf309022fd206ec4950d120a8c06e93fd0da21b4c31885cb05c9037615180dd056a0ae434484950b0a00ac0e882512746144c36882e10556006c0dc84ed2a1a4344091d0bd06864102088c34f04f103ce231846109c253f2058c039159d00de0a78109014a005c17f8111024600dc1a2804106ca0d040b0861904860bd40e7822d056e071c36780f306b602c20a7c75f06820734169828d0149048e091863f006e005c1b2816105fe176c17a818a82470d140058275006e005c1b282ff02c2053c1348122829f0c140b041239d260c3c72041159cfa097475c4037802e0d94088803680ab560402a41118ebe0b62081c5e702fd03ee07d831b061a365207dcd7d062235ba075d51d04c6400c07d809f01d602a40c3903d1ae64fcc16c951c81f754741319929106903ae132815a812301c400b80eb0122006c1a598350102058411a828281475c4c102817480e3005c075814f00e203ec08840718dc2006c0388123051d) (ReplayFast.packedGroup 6 0xe2caa683ab0f0e09ec167866d03ba01e208acb11160a564c109886c80770264586801b00762bcc08a8acd00c207540148b050c9240aa08ac099161a0bb408a401d8002007200cc019001d036601480348133006c01495c1325200440028e8a804753cc291844c803b0074583801b2b822c140158b1100463dcc5818099246a5a3c03c8451159902661ee81b5036e2adc509813f070a5d02011c01d160e006cc9495c1160a00a40158b11161a0b6c08a86490ce24f8475b8b0f054a0264176833f03b5007600d9929160a00a400e8f7309220764586401d8046144c00d99292b822c14014890f1606056c24080d9008a12549d1829b1d5a06dc00e40d98f662c12011c01b160a00ac48791f5092a03640118b0e822b006c0148b0532525c1a085c28b1601040e2e78408820304040b940f781ee3bd207ac161005606fc7d14011859e55c400881151d4e005c0b080371d7a03d40fa859d30563a4c1888e9a80230b3c134825b21f641b40b080372246040c02583230021040e13490fb002e0b3c01b912302c2096c83681f50b3a60ac866831121c903d60b0804b064603d207dc00705ba2b4c56e8ad115ae2b542ad80fc81f306c4003820881ef066413282671d2e0c340bb40ef814a0422072c12d0089037e0028f1c81bb2fec0038ad8816f00144c540b38a3605b2058c855096d003e16c8256800b001400740ad816602b203bc3210ed5003e03b800e815b02dc58a400f81be1b2c00782e92b8e0a8c7538b8321e9001600280658bb61744395405d8296069c15693a68043125c20f4005800a0082016c0b91635008600790d4800b003c17482ef000a00840f7802d05426212016c02105de0ba40f78005001e621401082ef05e2004c17481ef000a003c14f992908b207ac05983471ce10086002800f05d20bc4177802101ba000428980ad036664a401681d105420a7c15585ab00ca13b402e832b024500b6002800f005a076a056c005001e0ba405682a1005a6212056c0dd1ee60bbc04785130002003c17482f1016207341c181f1005a0aac006829f0b560c2405680d10245037e007803505d1037601082f10386001400780dd054200b403b81da81bb0084002800f05d20bc406e833b02d201dc0e9833703b61164115810b0546129427640dd85d2008417882ef016207c402580c3a84251ca058c2e9000a003c03b8034805b0ba417781f100960e240e68021000a0bc4061851b02ea13dc0a581bf0162580433f86cd005a4fe2061c2e905de07c4004838907060bec0e68021000a003c17881c306d200042898f7305563bb433f81fd005a4fe436680ad018602ec16f40c3959e03940ac40ad800e02cc0728dba805b14dc7774021800a0ba417780ad0706008417782e907120e0c151800f005902b6002800f05d201dc19e405d89da1162002c2f105de01740e8829f0c621afc36494f1000a509414480c30bee0884009405d80ee02b402e800f05d20bc417786c9284a001436586bf059e048417282af282e571c1c980f903e2108c0e3800903fa03747508f332dfa388206ec0dd0bba03bc0ac40dd829e001c56e92f108d1030e10582892c0102c628d82aa815b003c174836b039a571a02ec00f00ba435203bd92905d101be00581f080bb003c17482f105de01741bc801280bb06440f54057837e009e0588bfa8043009c1534011a19a0c5c7a3400f85d20bc4169400180025a8400785130baa14e43a181330b0e1c1c037839f055a02b2000d6a1001e000429c947b00ee000429c947b23be037cb50802b0022008419382bb06dd008600080df0a7251ec8ef802b004205f2019d1390e610086289871f0e62000400880470182026c29c802b28f6008489c861d0d2e126c019401181be000429c947b23be00ac02e400181be5a84007802b00ae022c000801100ef1bec383839e80230aec3fb400180ae00048ba851300225a84007871f0f0e51ec1c68076815b51ec2a1800f00421c7c28994cb0e6209ac15785eb30e501de3a285730266088406e818080af144c38f87312d42176c00080df001e00ac2b980570c1e0abc10e840f03f2011c89580c080af015cb5085db001e037c061802b0fbe0c9c1b885a5081e0aba02bd6a10bb6003c13080010a26161c8ba80df0022008401586fb066a015c10d91fb0bce17ac0d4854300ee0ae4c394077ad42003c2ed86fb0056144c00880df22ea161c000833500ae086c13085e7071a15cca9285ed03f2011c05681b8803b007403b40ad829a0524164802480af09842d1874504660abc0d08057020607e402381b904aa05d2000c0df01865a840078021005612ac98d85990b9a4ebc08192dd015a05fc0ef80010911030e01580c281bf5a8400780210a2608d4a2440dd826606e40a481650791004600780108187158cb6e40bd800e284a056c6370c56022a02ec2bb0115007646d8be2801f0204af580210a2600ac0e881cd001e0074a2480c28043037452780210e921c7c2b696d50b0a144c056947b0a72161c9b0822b00ba5202056c02b0b321b0436193d5037208ac0e88187033500862b680df0042144c01580ad01ee08aca4081cd03a2275421a80bc81ef08c411340dfa64a4b7a06ec39101ba1614289936d0d0e293c2b685391eee08ac9b040dd8a264db429c85870d9a5202010c71f0ac218ccc8693990102)))) (q (q (ReplayFast.packedGroup 6 0x42017c02f0052006c01a801905da028201ac00f00360bdc15182a5000a050c61490f4805f003c014801b310a00d404f8157005d01ee0078fbc80f3003c8774077801e43f2038c00f20cd01a6007807b2b45019e0078e1880cb003c84c405d801e026c0608047057a022a028c00f21f5013e0079034807f003c87a4037801e5f12019c00f21ed00ae00780348033003c82740178022003e00780190036005c1c6802a801f006400d800e805b00b488f911d0d4242aa00cc2d3058e0b4c01480c5003200dc17e40198032502c0524017802e1fdc015402da24242bc34e86ab216100ae0198099001e00ac01c8b008057005c015802c801f00cc0b08017005606f4007813701263bca007c00f005600cc0de8161007e013c9a68ef3021201c47ef831d1f7100fe0158033037a058401f934d017e019a01fc02b006606f47b181ff0a1a12bc0b08017007e3f34a1f810904c601c41e58fdb024a10f48db8e5e809f00ac01981bd002e3f4402581071f56013c18c8070809f05847ef83111f71003e0158033037a003c286803302c2005c3808565287e55ec8cf8124808b00ac02793fd3252014404e8081026a1bfc2b18243052a0bfc45b800100890146c9480810056013c09a86ff0ac61bdc0eb860927fa15bc06f86cb0eae014404b835480a3013c04081350dee1bfc015856303ae182406f836d00160442027c005009d011600980450056014400380bb1482288457f8e3880a302b42ec8e38809f013c0158f5d00a218c4075405180a2013e0278349064e1caa027c3750a26013a02dc07f03f1013e30c812f0bb6502a022c02b008a013c00d992900520352027c045005248042899235009e006c015837700b6059c0974045803601141ba802b018a0362022c1b7009e006c0158137008a07bc02d82ed04b9016e027801b03ea002c02d806503820172032c04f003607d400589f900910176015856300ed016e027801b03de07d40058325065e01e401582ed0036070402d40578056158c0e7405180560572027c065008b00a401580e1003500460089098807f130425e957b024900ce0348033002e60d2019c03f0a36011477680690066005c015800f0032024438094d7009e39ec0fe808300a22b3201fc033003201a4007875f012200fc00b820501d10116052800f00d200cc015851b00ba535cb89810f002e1d64048857502960b4c02b82870baa01140cf80b3016e06bc56640b78a360604034875f0e021b84019802b0e4e13e408188b108164e3c92f80f91966181c59940b382c235fc6cb830d1b3d015e019802b0a360174a6b80692e26005c048946b010208d40b0802b008a3d840f282e300ad024603482d301210176034803302c2005c10280b304c6003c048897d007f052c2ba80690eb21d8438080170066081428d808102d200fcc1c813903020414064821f0a9218ec72b805d045902ce0198161014a02dc1a88304810f021c27640838056020a043c0d1010700e40b540698066146c00b816126d21cac8f4871d00d2514c0fd406982c2005c0ba913906063bda019c51b02c201a4019872b23d205d411c8f488067003c03480e5010e030c077807104c6020ca4a80b30a36005c0408761043e1d6437f86f7023a043401281850866094c31e80e9035600ca077c01702120d843af80d3b2520b52061c08700d2058400b9473029605240388307006e25f2043c0e500d200ac07780c300d2034c043833302c200ac10140e580d203941d380efb18a180a072c01b01a601a428d8161002e00dc072875f02760404c9480f681cb03bc00d40d3801e005c040825880d301a4176806905a6034a034c0b300d2003c07a81150e4e0914025873301c9045600b872b0c3a0204059800f0c2a08a47fe900b281603d40159125022903d600780690e3a005c89480b302c2021c04180e50e5608e47f940e58e3e13bc2748017010200ac39387010ec2087c3af8139020a18d436784a101c901a6034800e817f04240384069b162146c39683d7002e50fc80591250a361cb43ac875f0166005c040821f0ec262c41eb943f291200ac08c808300661284c1c8139045a02940348105020e18ec05f80f4823362c4a44802b022b1284034956c818f5c9464f40a38cda09ca04cc0070056090458540938bb2001c0638a0b02320b02027c51b0296028a00ec79f160a00745808b11009e024c49b8b0e81270074580890f01262c2400f8247291e284c0ce8acc81270074580934d098e043c54c8a12807708ac2b6401f961a0074580848f003e2adc41d837f00460d5c1af8b11009e284cb3c823b161d007e00e801f161a284c2828b0106be047a00fcb0d003a2c04171801f1612128c27e854d226e21ac01d98971606159c586801d01a224d458383dd211e007408f8b0080770074580824d003a2c0427e837d023e0074580890f06ae0d74027818f1599007e0a58b0d003a2c04171803b10ee208400f837d01a24e9438f8b0f1db215447da8af2803f0074580839d003e0d5c0c6804e80775e14582401f803a2c041ce918506ae2b3443c804e803b024c38f801f156e0074585803b161e0264586848f2f7a21acc03942b160d024e00f8ab7013200745858b110126008a00fc01d161600ec587801b01322c34323801f1426141408a803b161e003c04c8b0d003a2c2c00d890f0e3e) (q (ReplayFast.packedGroup 6 0x7200dc577003a01542bb800f0066051400d8553005200ec099871f002e5194b10801310d61a5c8be94fb0f09009e7af802c803715dc00780330072009c0a280350052146c3e4979300c213f4a7a984727e2006c1be80cb019e1c7c00986970f0a150c3a18745009e0c2409e821a80c32c240038072803f0004029401d807200cc007c03d001e007c01480630a4e00ec00c8053247e234c00397eb0039007e0158061007a007c9448a4f00a5018601e802900aa49e41bf802b003e00d401d8060801f001c01e8029161213f42a6800f00aa49e41a9802b00a600ec00f400f800e2c2401e800f003e494489b8a4f06ae007443b400f801e293c031c01f007901860108098803f001c00f4017889e005a024c55d0091017e2aa80fc80831dc4020405d8a4e079a02dc3f507a5003620d800c80b3185c0064057810a0032016c43b005900ae05e802a80ab0afc0134053845e006a017c02f000e2432014c11b005100c60188007122101461af923f02825042027c3ef0d29012e24b800c809302d4058974280332c3c0038018808f124400640458a22003200ac055002900960b897b70256009200ac045002a00140454045808a00540028055016d011624a89330a6e011c9fa80d70181003e00780868083003c063403f801e042a01ec00f02d500de00784ec806b003c0df4033801e2c02018c00f132500be007898e805b003c64a402b801e299a014c00f1321009e0078b888043003c1c7401b801e328200cc00f193d005e0078c9c802b24cc00b80150d761254a50800d23ea5d3400d4015802e186424a80170d7603ccac6853708ba0fc4a5086c9011a010400a4017800a53fa00ac0550165004e0078b07000e325a006c223001900463818052801b003c649400b822e1f3c0c4400380060014005800d01b2019404980f1007d0036001801700160014006801100ca029410a80348023003c0038617006202ac0098bf317ea00442898045002a26bc5fc4015a3ea1584b4a86c70e760322008c00f0aba001c06e802708fa140c1078178801b003c00186090c2e005c00580050ada020400a801915a22b4c56f802101ba4154008886b001a491c91f8adc804315b456f8ad30c2e2b44304861100260204022826d15ba1204057803f014e2b5a00cc01500260d8c01a4015801e005c567800b000a00540358f60802b000c00b861718fa019a006c0050262035412880be8007002c0028011001e003400b800b000a1a6c00c80650066029410c80dd002a01c400180770d121af401f9609000e025200cc00d01020aa4295400d8016003200bc61903fe002c002801301021a6c05280650066003403482a905e60b84a44801500e2000c03b86831e2603fc09b897d013a069418f8082800716fc45588811106464c3f4961d00064f3a00ac5bf04fe024c3f282070fe2024443382b7115601da006c033014a16fc00280650d36022c36782b7057a0244036807e80170014040800b0032005400686cf0cfe00840f18289002d0086005800500320034367802101921caa010c277057a019404980e300fd0036009861928a60034c1d40158032002c0408513002a158496f84c50c32078c07f8236802b003c2898019001600142b68081002a44e402086cf0daa1a0c33f8497017e00b40f18c7d011e016405b834d057613b403c4015ae32144c2b78019000a02040108029262a04dc8058e7b0096030401280b70292015401584f9006e17ac00a40298032002c04080290c32078c11b871d1cb500a600c800b000a00a401580d10d9e02dc02e806500ce039c03f402b8032002c040825104ee0a24308803680535c6401085130032002c0028013010200bc128824f04ee00dc308860900ae086c255805f00560ae406d8028806f001436782bd00bd00be06480d10e51006600580810552006428980131cb61cc4b7d9453001b0034061402da27204ba015c56f007a017c24a80628053003c28980050a3a05bc04d809701f6176200cc00b01020aa400b96fb00820a440028065012603b40334017a9120062005c005002e0c54005834f00a1005e00280512bbe005a00dc0ad00ce0ff401f4019801e013a008c06901a5003e014800f003664a4015400f8022016c00780a1003600640308577011200140a3802f000a0224054815f1d71003e02d801b001e17440f88019001607041858016801f016c00c80df018a00a4007802d044a0acc03e400f8036003c39580490bb601ba016c02901be031400c805b00360bec0e680370aee144c39587310bb60a2431b802c806f61540c5803681bf016c00d85ef07110316aef80198052016c05080188093012405b405b80b60bb40088577018a00a405b82bb01be1b3c016c02d028d037e02d80c505da00a405b82b900360c4c02f405b85da01f2007c00f00b50366007827881ab003c0944053801e014a01ec00f0079034600783708193003c1b740c3801e068a05fc00f053102de00781f88167003c0f040ad801e43ca052c00f2041022e007808a813f003c875409d801e3ce204dc00f1b9d02660078fba812f003c7024093801e3a9a048c00f2085020e00790fe80ff003c76b407d801e0eaa028c00f032900de028800f00fa3a8200cc019003500d600790d4805f00dc00d4011805e00a4008800f02ba006a008c00f0052006c017949b2bbe) (ReplayFast.packedGroup 4 0x2ec0198441009202d4022804b077e0014005816300b21b4c051800c8013006c01e801f006a006c01e802d004200740258047002e004c004802300650026015801b007a00b401a8021003a012c00b8047002600dc02a81b302961dc40148515295a00bc1be824b0012015c012819e805f00ac00d803d005a157405a8035004200740258017008e004c01b80550366052c2148719006200bca28876f187e134c1f283e3019603343e7883d034e4814222817b077e170c320846d25fe1ce408781132cd6018201bc145264629540194021803600f4243846f002e0054009401d8ee200740108037013d0076015801b003a00f201ac02b003600f401d8041036619ac030802d078212047e4803500b5010601d801b007a1dc401080370082004c00a8017091a027a020c055028a1dc401b83dd2e8200b201dc03b00260f7402180410059010e015801b007a06cc016801b007a00ec0098201000a3e6c91a805f00c101063b88055006e12ea01dc02b003600f4016803b077a00cc7a680548077006c01e8771070200ec0108150807700ac00d83bd007900d6021804d02e1008e01582e3003600f452a93e100aa4d8c00c401d836601ea00dc02b0036007402a8053005215dc01b800f028a008ca7a8719007e452424780610082149c00b401d8aee))) (q (ReplayFast.packedGroup 2 0x62006c033005a2304001400b800215dc0148011017100163138396800700142848561002e0054009802d005200248fa804b00ea141c02e80190ab6002c01980b52432485c001400b8052001402e8019002e47d402580090a0e01d4000805100a5001600b8015002600b423784290002014c004815500c2) (q (ReplayFast.packedGroup 1 0xc00080530012002c00382e3001a4ff4002400d8006002c0008053001200340238c3b00250036001800b05c600040298de50011002e019800d0016) (ReplayFast.packedGroup 0 0x2003c000803d006600e401f80268003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36500 : (runProg 6 (evenMask 217) (s36500,get4 s36500 0) p36500).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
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
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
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
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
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
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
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
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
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
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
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
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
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
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h27 h29 h30 h64 h72 h78 h87 h91 h92 h93 h102 h124 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s36500 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3521,Z7430,(R u1 Z3 1)⟩,⟨Z990,Z4714,Z990,Z990⟩,⟨Z1858,Z5381,Z1858,Z1858⟩,⟨Z2651,(R (R Z6805 u64 64) u128 128),Z2651,Z2651⟩⟩,⟨⟨Z177,Z3793,(R Z7644 u92 92),Z177⟩,⟨Z1132,Z5016,Z1132,Z1132⟩,⟨(R u8 Z2062 8),(R Z5631 u102 102),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2818,(R Z6972 u92 92),Z2818,Z2818⟩⟩,⟨⟨(R u1 Z414 1),(R Z4124 u78 78),(R (R Z7802 u64 64) u128 128),(R u1 Z414 1)⟩,⟨(R (R Z1301 u91 91) u93 93),(R (R (R Z5138 u29 29) u78 78) u93 93),(R (R Z1301 u91 91) u93 93),(R (R Z1301 u91 91) u93 93)⟩,⟨(R u43 Z2246 43),Z5782,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u124 Z2984 124),Z7207,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u45 Z627 45),(R (R Z4426 u29 29) u93 93),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u27 Z1579 27),Z5242,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6378,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3258 u128 128),(R Z7327 u16 16),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3619,(R (R (R Z7460 u30 30) u64 64) u128 128),(R u65 Z31 65)⟩,⟨Z1006,(R Z4920 u78 78),Z1006,Z1006⟩,⟨Z1887,(R (R Z5454 u29 29) u93 93),Z1887,Z1887⟩,⟨Z2681,(R (R Z6873 u64 64) u128 128),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z227 65),Z3829,Z7674,(R u65 Z227 65)⟩,⟨(R u87 Z1176 87),Z5045,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R (R Z2101 u72 72) u102 102),(R (R Z5716 u29 29) u93 93),(R (R Z2101 u72 72) u102 102),(R (R Z2101 u72 72) u102 102)⟩,⟨Z2844,(R Z7003 u30 30),Z2844,Z2844⟩⟩,⟨⟨Z481,(R Z4166 u78 78),(R (R Z7850 u64 64) u128 128),Z481⟩,⟨(R Z1333 u30 30),(R Z5156 u78 78),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u45 Z2300 45),(R Z5819 u102 102),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7244,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z753,(R (R Z4526 u29 29) u93 93),Z753,Z753⟩,⟨Z1653,Z5272,Z1653,Z1653⟩,⟨(R u113 Z2510 113),(R (R (R Z6568 u64 64) u92 92) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3351,(R Z7345 u16 16),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3675,(R Z7531 u30 30),(R u65 Z64 65)⟩,⟨(R Z1039 u92 92),Z4946,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1965,(R Z5487 u102 102),Z1965,Z1965⟩,⟨Z2737,(R (R Z6916 u64 64) u128 128),Z2737,Z2737⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z3877,(R (R Z7711 u64 64) u128 128),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨(R u87 Z1192 87),(R Z5067 u78 78),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2201,(R (R Z5734 u29 29) u93 93),Z2201,Z2201⟩,⟨Z2872,(R Z7054 u16 16),Z2872,Z2872⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R (R Z4211 u29 29) u93 93),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R u27 Z1361 27),(R Z5177 u78 78),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u109 Z2324 109),Z5859,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 Z3139 109),Z7284,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R Z828 u72 72),Z4556,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1742,Z5296,Z1742,Z1742⟩,⟨(R u49 Z2527 49),(R (R Z6730 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3418,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3721,(R (R (R Z7596 u64 64) u92 92) u128 128),(R u65 Z118 65)⟩,⟨Z1102,Z4986,Z1102,Z1102⟩,⟨Z2046,(R (R Z5604 u29 29) u93 93),Z2046,Z2046⟩,⟨(R Z2781 u102 102),Z6933,(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨(R u8 Z354 8),(R (R Z4078 u29 29) u93 93),(R Z7763 u92 92),(R u8 Z354 8)⟩,⟨(R u8 Z1220 8),(R Z5089 u78 78),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u107 Z2228 107),Z5757,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2946,(R Z7175 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R Z590 u16 16),Z4250,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u27 Z1421 27),Z5207,(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u109 Z2356 109),(R Z6270 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3203,(R Z7305 u16 16),Z3203,Z3203⟩⟩,⟨⟨Z921,Z4608,Z921,Z921⟩,⟨(R u43 Z1793 43),(R (R Z5363 u29 29) u93 93),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2579 49),(R (R Z6770 u16 16) u30 30),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3464,Z7399,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3547,Z7440,(R u65 Z19 65)⟩,⟨Z994,Z4732,Z994,Z994⟩,⟨Z1866,(R Z5390 u102 102),Z1866,Z1866⟩,⟨(R u124 Z2659 124),(R (R Z6828 u64 64) u128 128),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R Z188 u72 72),Z3800,(R Z7649 u92 92),(R Z188 u72 72)⟩,⟨Z1136,Z5024,Z1136,Z1136⟩,⟨Z2066,Z5642,Z2066,Z2066⟩,⟨(R u87 Z2823 87),Z6978,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4138 u78 78),(R (R Z7817 u64 64) u128 128),(R u65 Z446 65)⟩,⟨(R (R Z1306 u91 91) u93 93),(R (R (R Z5142 u29 29) u78 78) u93 93),(R (R Z1306 u91 91) u93 93),(R (R Z1306 u91 91) u93 93)⟩,⟨(R u107 Z2269 107),(R Z5789 u102 102),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u124 Z2988 124),Z7223,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4442,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u87 Z1607 87),(R (R Z5258 u29 29) u93 93),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨Z2483,(R Z6458 u30 30),Z2483,Z2483⟩,⟨Z3263,(R Z7332 u16 16),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3635,Z7484,(R u1 Z36 1)⟩,⟨Z1016,(R (R Z4926 u29 29) u93 93),Z1016,Z1016⟩,⟨(R u45 Z1892 45),(R (R Z5458 u29 29) u93 93),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2700 49),Z6895,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3842,Z7679,(R u65 Z239 65)⟩,⟨(R u87 Z1180 87),Z5050,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5720 u29 29) u93 93),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2852,Z7009,Z2852,Z2852⟩⟩,⟨⟨Z489,(R Z4174 u78 78),Z489,Z489⟩,⟨Z1341,(R Z5161 u78 78),Z1341,Z1341⟩,⟨(R u45 Z2308 45),(R Z5831 u102 102),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R (R u124 Z3099 124) u128 128),(R Z7249 u92 92),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨Z773,(R (R Z4534 u29 29) u93 93),Z773,Z773⟩,⟨(R Z1672 u92 92),(R Z5277 u102 102),(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨(R u113 Z2514 113),(R (R (R Z6599 u30 30) u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3372,(R Z7351 u16 16),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3683,(R (R Z7563 u64 64) u128 128),(R u65 Z68 65)⟩,⟨(R (R Z1064 u23 23) u29 29),(R (R Z4955 u29 29) u93 93),(R (R Z1064 u23 23) u29 29),(R (R Z1064 u23 23) u29 29)⟩,⟨Z1969,Z5494,Z1969,Z1969⟩,⟨Z2750,(R Z6920 u16 16),Z2750,Z2750⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),Z3881,Z7727,(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨(R u87 Z1197 87),(R Z5072 u78 78),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2205,(R (R Z5739 u29 29) u93 93),Z2205,Z2205⟩,⟨Z2879,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2879,Z2879⟩⟩,⟨⟨(R u107 Z542 107),Z4218,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u27 Z1366 27),(R Z5183 u78 78),(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R u109 Z2328 109),Z5871,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3158,(R (R Z7292 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4560 u102 102),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1755,Z5301,Z1755,Z1755⟩,⟨(R u49 Z2532 49),(R (R Z6747 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3436,(R Z7377 u16 16),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z139,Z3756,(R (R Z7611 u64 64) u128 128),Z139⟩,⟨Z1111,(R (R Z5003 u29 29) u93 93),Z1111,Z1111⟩,⟨Z2050,(R Z5609 u102 102),Z2050,Z2050⟩,⟨(R Z2785 u102 102),(R Z6937 u30 30),(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R u8 Z360 8),Z4086,(R (R (R Z7768 u64 64) u92 92) u128 128),(R u8 Z360 8)⟩,⟨(R u87 Z1229 87),(R Z5095 u78 78),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u107 Z2233 107),(R Z5766 u102 102),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2963,(R (R Z7179 u16 16) u30 30),Z2963,Z2963⟩⟩,⟨⟨Z602,Z4276,Z602,Z602⟩,⟨Z1430,(R Z5214 u102 102),Z1430,Z1430⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6302,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3207 u128 128),(R Z7309 u16 16),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z926,(R Z4628 u102 102),Z926,Z926⟩,⟨(R u107 Z1815 107),(R (R Z5367 u29 29) u93 93),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2603 113),(R Z6777 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3489,(R (R Z7410 u64 64) u128 128),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3572,(R Z7447 u92 92),(R u65 Z23 65)⟩,⟨Z998,(R Z4908 u78 78),Z998,Z998⟩,⟨Z1875,Z5410,Z1875,Z1875⟩,⟨(R u124 Z2665 124),(R Z6843 u92 92),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R Z193 u72 72),Z3816,(R Z7653 u30 30),(R Z193 u72 72)⟩,⟨Z1140,(R Z5031 u102 102),Z1140,Z1140⟩,⟨Z2080,Z5652,Z2080,Z2080⟩,⟨Z2830,Z6990,Z2830,Z2830⟩⟩,⟨⟨Z460,(R (R (R Z4147 u29 29) u78 78) u93 93),Z7834,Z460⟩,⟨Z1311,(R (R (R Z5147 u29 29) u78 78) u93 93),Z1311,Z1311⟩,⟨(R u107 Z2273 107),(R Z5795 u102 102),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2997,(R Z7228 u92 92),Z2997,Z2997⟩⟩,⟨⟨(R Z696 u30 30),(R (R Z4514 u29 29) u93 93),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1625,(R (R Z5263 u29 29) u93 93),Z1625,Z1625⟩,⟨(R u49 Z2490 49),Z6520,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3320,(R Z7337 u16 16),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3644,(R Z7503 u30 30),(R u1 Z40 1)⟩,⟨Z1022,Z4932,Z1022,Z1022⟩,⟨(R u109 Z1931 109),(R (R Z5463 u29 29) u93 93),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2714 113),Z6904,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u8 Z258 8),Z3854,(R (R Z7686 u64 64) u128 128),(R u8 Z258 8)⟩,⟨(R u87 Z1184 87),(R Z5057 u78 78),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2169,(R (R (R Z5725 u29 29) u93 93) u102 102),Z2169,Z2169⟩,⟨(R Z2861 u64 64),Z7023,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z505,(R Z4188 u78 78),Z505,Z505⟩,⟨Z1351,(R (R Z5166 u78 78) u102 102),Z1351,Z1351⟩,⟨(R u45 Z2312 45),Z5839,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R u124 (R Z3103 u92 92) 124) u128 128),(R Z7258 u30 30),(R (R u124 (R Z3103 u92 92) 124) u128 128),(R (R u124 (R Z3103 u92 92) 124) u128 128)⟩⟩,⟨⟨Z809,(R (R Z4545 u29 29) u93 93),Z809,Z809⟩,⟨(R (R Z1676 u92 92) u128 128),Z5284,(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u113 Z2518 113),Z6713,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3392,(R (R Z7356 u16 16) u92 92),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z87,Z3708,Z7574,Z87⟩,⟨(R u87 Z1072 87),Z4961,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2018,Z5505,Z2018,Z2018⟩,⟨Z2759,(R Z6924 u16 16),Z2759,Z2759⟩⟩,⟨⟨(R Z326 u23 23),Z3885,(R (R Z7733 u30 30) u92 92),(R Z326 u23 23)⟩,⟨Z1212,(R Z5079 u78 78),Z1212,Z1212⟩,⟨(R u43 Z2214 43),(R (R Z5745 u29 29) u93 93),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2890 u128 128),Z7112,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u107 Z556 107),Z4230,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u27 Z1383 27),(R Z5189 u78 78),(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u45 Z2332 45),(R Z6040 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7296 u16 16),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4572,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1778 u102 102),Z5306,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2552 113),Z6757,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3452,(R Z7389 u16 16),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3761,(R Z7634 u30 30),(R u8 Z152 8)⟩,⟨Z1124,(R (R Z5007 u29 29) u93 93),Z1124,Z1124⟩,⟨Z2054,Z5615,Z2054,Z2054⟩,⟨Z2795,(R Z6950 u30 30),Z2795,Z2795⟩⟩,⟨⟨(R u8 Z369 8),Z4100,(R Z7778 u30 30),(R u8 Z369 8)⟩,⟨(R u87 Z1236 87),(R Z5101 u78 78),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u107 Z2237 107),Z5772,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z2970 u60 60),(R Z7186 u16 16),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z613,(R Z4340 u102 102),Z613,Z613⟩,⟨Z1563,Z5220,Z1563,Z1563⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6310 u92 92),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3211,(R Z7316 u16 16),Z3211,Z3211⟩⟩,⟨⟨Z932,(R Z4648 u102 102),Z932,Z932⟩,⟨(R u107 Z1828 107),(R (R Z5372 u29 29) u93 93),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2614 113),(R Z6783 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3496,(R Z7414 u30 30),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3615,(R (R (R Z7452 u64 64) u92 92) u128 128),(R u65 Z27 65)⟩,⟨Z1002,(R (R Z4913 u78 78) u102 102),Z1002,Z1002⟩,⟨Z1882,Z5436,Z1882,Z1882⟩,⟨(R u124 Z2672 124),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R u1 Z206 1),Z3823,(R (R (R Z7659 u30 30) u64 64) u128 128),(R u1 Z206 1)⟩,⟨Z1145,Z5040,Z1145,Z1145⟩,⟨(R (R Z2097 u72 72) u102 102),(R (R Z5711 u29 29) u93 93),(R (R Z2097 u72 72) u102 102),(R (R Z2097 u72 72) u102 102)⟩,⟨Z2834,(R Z6999 u92 92),Z2834,Z2834⟩⟩,⟨⟨Z475,(R Z4154 u78 78),(R (R Z7841 u64 64) u128 128),Z475⟩,⟨Z1321,(R Z5151 u78 78),Z1321,Z1321⟩,⟨(R u107 Z2277 107),Z5807,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u43 (R u27 Z3018 27) 43),Z7235,(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4519 u29 29) u93 93),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5268,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2506 113),(R Z6546 u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3326,(R Z7341 u16 16),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3654,(R (R Z7511 u64 64) u128 128),(R u1 Z44 1)⟩,⟨Z1031,Z4939,Z1031,Z1031⟩,⟨Z1956,(R Z5481 u102 102),Z1956,Z1956⟩,⟨(R u113 Z2725 113),(R Z6908 u30 30),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z265,Z3873,(R Z7695 u92 92),Z265⟩,⟨(R u87 Z1188 87),(R Z5063 u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2178,(R (R (R Z5730 u29 29) u93 93) u102 102),Z2178,Z2178⟩,⟨(R Z2866 u64 64),(R (R Z7033 u64 64) u128 128),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z510 u78 78),Z4202,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1355 u92 92),(R (R Z5171 u78 78) u102 102),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2316 109),Z5853,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 Z3117 45),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R (R Z824 u72 72) u78 78),(R (R Z4549 u29 29) u93 93),(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5290 u102 102),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2523 49),(R Z6721 u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3397,(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3715,Z7586,(R u1 Z102 1)⟩,⟨Z1096,(R (R Z4980 u29 29) u93 93),Z1096,Z1096⟩,⟨Z2029,(R (R (R Z5600 u29 29) u93 93) u102 102),Z2029,Z2029⟩,⟨Z2771,(R Z6928 u16 16),Z2771,Z2771⟩⟩,⟨⟨(R u87 Z343 87),Z4056,(R (R (R Z7758 u64 64) u92 92) u128 128),(R u87 Z343 87)⟩,⟨Z1216,(R Z5083 u78 78),Z1216,Z1216⟩,⟨(R u43 Z2223 43),(R (R Z5752 u29 29) u93 93),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2916,Z7152,Z2916,Z2916⟩⟩,⟨⟨(R Z586 u16 16),Z4238,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u27 Z1415 27),Z5198,(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u45 Z2336 45),(R (R Z6098 u64 64) u128 128),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3191,(R Z7301 u16 16),Z3191,Z3191⟩⟩,⟨⟨Z906,Z4586,Z906,Z906⟩,⟨(R Z1782 u102 102),(R (R Z5316 u29 29) u93 93),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2556 113),(R Z6765 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3458,(R Z7393 u16 16),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z161,Z3765,Z7640,Z161⟩,⟨Z1128,Z5012,Z1128,Z1128⟩,⟨(R u8 Z2058 8),(R Z5625 u102 102),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R Z2813 u23 23),(R Z6962 u30 30),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z4114,(R Z7792 u30 30),(R (R u8 Z377 8) u16 16)⟩,⟨Z1245,(R (R Z5119 u78 78) u102 102),Z1245,Z1245⟩,⟨(R u107 Z2241 107),Z5777,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u124 Z2975 124),(R Z7192 u92 92),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z617 u92 92),Z4356,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R (R Z1570 u78 78) u93 93),Z5238,(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R Z2456 u64 64),Z6336,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3236 u64 64),(R Z7321 u16 16),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u87 Z968 87),Z4692,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1841,Z5376,Z1841,Z1841⟩,⟨Z2628,(R Z6796 u92 92),Z2628,Z2628⟩,⟨Z3505,(R Z7424 u92 92),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3525,Z7432,(R u1 Z4 1)⟩,⟨Z991,Z4716,Z991,Z991⟩,⟨Z1859,(R Z5382 u102 102),Z1859,Z1859⟩,⟨(R Z2652 u60 60),(R Z6819 u92 92),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z181,Z3794,(R Z7646 u92 92),Z181⟩,⟨Z1133,Z5017,Z1133,Z1133⟩,⟨Z2063,Z5634,Z2063,Z2063⟩,⟨(R u87 Z2820 87),(R Z6973 u30 30),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4126 u78 78),(R (R Z7807 u64 64) u128 128),(R u65 Z434 65)⟩,⟨(R (R Z1302 u91 91) u93 93),(R (R (R Z5139 u29 29) u78 78) u93 93),(R (R Z1302 u91 91) u93 93),(R (R Z1302 u91 91) u93 93)⟩,⟨(R u43 Z2247 43),Z5784,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u124 Z2985 124),Z7215,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4428 u29 29) u93 93),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1582,Z5243,Z1582,Z1582⟩,⟨Z2476,(R (R Z6446 u64 64) u128 128),Z2476,Z2476⟩,⟨(R Z3260 u128 128),(R Z7328 u16 16),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3620,(R (R Z7467 u64 64) u128 128),(R u65 Z32 65)⟩,⟨Z1007,Z4921,Z1007,Z1007⟩,⟨Z1888,(R (R Z5455 u29 29) u93 93),Z1888,Z1888⟩,⟨(R u49 Z2682 49),(R (R Z6877 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3830,Z7675,(R u65 Z231 65)⟩,⟨(R u87 Z1177 87),Z5046,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R Z5717 u29 29) u93 93) u102 102),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2846,(R Z7005 u30 30),Z2846,Z2846⟩⟩,⟨⟨Z483,(R Z4168 u78 78),(R (R Z7851 u64 64) u128 128),Z483⟩,⟨Z1338,(R (R Z5157 u78 78) u102 102),Z1338,Z1338⟩,⟨(R u45 Z2301 45),(R Z5821 u102 102),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u107 Z3037 107),Z7246,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z756,(R (R Z4528 u29 29) u93 93),Z756,Z756⟩,⟨Z1654,Z5273,Z1654,Z1654⟩,⟨(R u113 Z2511 113),(R Z6586 u30 30),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3352,(R Z7347 u16 16),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3677,(R (R (R Z7538 u30 30) u64 64) u128 128),(R u65 Z65 65)⟩,⟨(R Z1040 u92 92),Z4947,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1966,Z5488,Z1966,Z1966⟩,⟨Z2742,(R Z6917 u16 16),Z2742,Z2742⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3878,(R (R Z7722 u64 64) u128 128),(R (R Z296 u72 72) u102 102)⟩,⟨(R u87 Z1193 87),(R Z5068 u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2202,(R (R Z5736 u29 29) u93 93),Z2202,Z2202⟩,⟨Z2873,(R Z7055 u16 16),Z2873,Z2873⟩⟩,⟨⟨(R u43 (R u27 Z528 27) 43),(R (R Z4212 u29 29) u93 93),(R u43 (R u27 Z528 27) 43),(R u43 (R u27 Z528 27) 43)⟩,⟨(R u27 Z1362 27),(R Z5179 u78 78),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u109 Z2325 109),Z5864,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 Z3143 109),Z7287,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R (R Z829 u72 72) u78 78),(R Z4557 u102 102),(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨Z1745,Z5297,Z1745,Z1745⟩,⟨(R u49 Z2528 49),(R Z6732 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3432,(R Z7372 u16 16),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3724,(R Z7599 u30 30),(R u65 Z125 65)⟩,⟨Z1105,Z4989,Z1105,Z1105⟩,⟨Z2047,(R (R Z5606 u29 29) u93 93),Z2047,Z2047⟩,⟨Z2782,Z6934,Z2782,Z2782⟩⟩,⟨⟨(R u8 Z356 8),(R (R Z4080 u29 29) u93 93),(R Z7764 u92 92),(R u8 Z356 8)⟩,⟨(R u8 Z1221 8),(R (R (R Z5091 u29 29) u78 78) u93 93),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u107 Z2229 107),Z5759,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2952,(R Z7176 u16 16),Z2952,Z2952⟩⟩,⟨⟨(R Z591 u16 16),Z4264,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1424,Z5209,Z1424,Z1424⟩,⟨(R u109 Z2358 109),(R Z6272 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3204,(R (R (R Z7306 u16 16) u64 64) u128 128),Z3204,Z3204⟩⟩,⟨⟨Z922,Z4616,Z922,Z922⟩,⟨(R u43 Z1801 43),(R (R Z5364 u29 29) u93 93),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2588 49),(R Z6772 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3465,(R Z7401 u92 92),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3553,Z7442,(R u65 Z20 65)⟩,⟨Z995,(R Z4904 u78 78),Z995,Z995⟩,⟨Z1869,(R Z5392 u102 102),Z1869,Z1869⟩,⟨Z2661,(R Z6829 u92 92),Z2661,Z2661⟩⟩,⟨⟨(R Z189 u72 72),Z3810,(R Z7650 u92 92),(R Z189 u72 72)⟩,⟨Z1137,Z5027,Z1137,Z1137⟩,⟨(R u8 Z2067 8),Z5645,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2827,(R (R Z6981 u64 64) u128 128),Z2827,Z2827⟩⟩,⟨⟨(R u65 Z449 65),(R Z4140 u78 78),(R (R Z7822 u64 64) u128 128),(R u65 Z449 65)⟩,⟨Z1307,(R (R (R Z5143 u29 29) u78 78) u93 93),Z1307,Z1307⟩,⟨(R u107 Z2270 107),(R Z5791 u102 102),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2989,Z7225,Z2989,Z2989⟩⟩,⟨⟨(R Z693 u16 16),Z4452,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1608,(R (R Z5259 u29 29) u93 93),Z1608,Z1608⟩,⟨(R Z2484 u128 128),(R (R Z6490 u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3317,(R (R Z7333 u16 16) u92 92),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3637,(R (R Z7485 u64 64) u128 128),(R u1 Z37 1)⟩,⟨Z1018,Z4927,Z1018,Z1018⟩,⟨(R u45 Z1899 45),(R (R Z5459 u29 29) u93 93),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2708 113),(R (R Z6900 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z247,Z3843,(R (R Z7681 u64 64) u128 128),Z247⟩,⟨(R u87 Z1181 87),Z5052,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5721 u29 29) u93 93),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2853,(R (R Z7015 u64 64) u128 128),Z2853,Z2853⟩⟩,⟨⟨Z499,(R Z4176 u78 78),Z499,Z499⟩,⟨Z1342,(R Z5163 u78 78),Z1342,Z1342⟩,⟨(R u45 Z2309 45),(R Z5833 u102 102),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R (R u124 (R Z3100 u92 92) 124) u128 128),(R Z7253 u92 92),(R (R u124 (R Z3100 u92 92) 124) u128 128),(R (R u124 (R Z3100 u92 92) 124) u128 128)⟩⟩,⟨⟨Z774,(R (R Z4536 u29 29) u93 93),Z774,Z774⟩,⟨(R (R Z1673 u92 92) u128 128),Z5279,(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u113 Z2515 113),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3375,(R (R (R Z7352 u16 16) u64 64) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3684,Z7567,(R u65 Z69 65)⟩,⟨(R Z1065 u23 23),(R Z4958 u102 102),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1996,Z5495,Z1996,Z1996⟩,⟨Z2751,(R Z6921 u16 16),Z2751,Z2751⟩⟩,⟨⟨Z300,Z3882,Z7728,Z300⟩,⟨(R u87 Z1198 87),(R Z5075 u78 78),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2206,(R (R Z5741 u29 29) u93 93),Z2206,Z2206⟩,⟨Z2882,Z7083,Z2882,Z2882⟩⟩,⟨⟨(R u107 Z545 107),Z4220,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u27 Z1367 27),(R Z5185 u78 78),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2329,Z5953,Z2329,Z2329⟩,⟨(R Z3179 u64 64),(R Z7293 u16 16),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4562,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1756,Z5302,Z1756,Z1756⟩,⟨(R u113 Z2549 113),(R Z6748 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3437,(R Z7379 u16 16),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z141,Z3758,(R (R Z7622 u64 64) u128 128),Z141⟩,⟨Z1114,(R (R (R Z5004 u29 29) u93 93) u102 102),Z1114,Z1114⟩,⟨Z2051,Z5611,Z2051,Z2051⟩,⟨(R Z2786 u102 102),Z6942,(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨(R u8 Z363 8),Z4088,(R Z7770 u30 30),(R u8 Z363 8)⟩,⟨(R u87 Z1231 87),(R Z5096 u78 78),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u107 Z2234 107),(R Z5767 u102 102),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2964,(R Z7181 u16 16),Z2964,Z2964⟩⟩,⟨⟨Z604,Z4318,Z604,Z604⟩,⟨Z1556,Z5215,Z1556,Z1556⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6304,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3208 u128 128),(R (R Z7310 u16 16) u92 92),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z927,(R Z4634 u102 102),Z927,Z927⟩,⟨(R u107 Z1818 107),(R (R Z5368 u29 29) u93 93),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2604 113),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3491,Z7411,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3575,(R Z7448 u92 92),(R u65 Z24 65)⟩,⟨Z999,(R (R (R Z4910 u29 29) u78 78) u93 93),Z999,Z999⟩,⟨Z1876,Z5417,Z1876,Z1876⟩,⟨(R u124 Z2668 124),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z194,Z3817,(R Z7654 u30 30),Z194⟩,⟨Z1142,(R Z5032 u102 102),Z1142,Z1142⟩,⟨Z2081,(R (R Z5708 u29 29) u93 93),Z2081,Z2081⟩,⟨(R u87 Z2831 87),(R (R Z6991 u64 64) u128 128),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z466,(R (R (R Z4148 u29 29) u78 78) u93 93),(R (R Z7836 u64 64) u128 128),Z466⟩,⟨Z1315,(R Z5148 u78 78),Z1315,Z1315⟩,⟨(R u124 (R u107 Z2274 107) 124),Z5798,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨Z2999,(R Z7229 u30 30),Z2999,Z2999⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R Z4515 u29 29) u93 93),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1630,(R (R Z5264 u29 29) u93 93),Z1630,Z1630⟩,⟨(R u49 Z2495 49),Z6526,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3322,(R Z7338 u16 16),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3651,Z7504,(R u1 Z41 1)⟩,⟨Z1025,Z4933,Z1025,Z1025⟩,⟨(R u109 Z1936 109),(R Z5473 u102 102),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2718 113),Z6905,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u8 Z261 8),Z3861,(R (R Z7687 u64 64) u128 128),(R u8 Z261 8)⟩,⟨(R u87 Z1185 87),(R Z5058 u78 78),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2175,(R (R (R Z5726 u29 29) u93 93) u102 102),Z2175,Z2175⟩,⟨Z2863,(R (R Z7026 u64 64) u128 128),Z2863,Z2863⟩⟩,⟨⟨(R Z506 u78 78),Z4194,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1352,(R (R Z5167 u78 78) u102 102),Z1352,Z1352⟩,⟨(R u109 Z2313 109),Z5843,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R u124 (R Z3104 u92 92) 124) u128 128),(R Z7259 u30 30),(R (R u124 (R Z3104 u92 92) 124) u128 128),(R (R u124 (R Z3104 u92 92) 124) u128 128)⟩⟩,⟨⟨Z810,(R (R Z4546 u29 29) u93 93),Z810,Z810⟩,⟨(R (R Z1677 u92 92) u128 128),(R Z5285 u102 102),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u113 Z2520 113),Z6714,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3393,(R (R Z7357 u16 16) u92 92),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3710,(R (R Z7577 u64 64) u128 128),(R u1 Z89 1)⟩,⟨Z1078,Z4962,Z1078,Z1078⟩,⟨Z2020,Z5508,Z2020,Z2020⟩,⟨Z2762,(R Z6925 u16 16),Z2762,Z2762⟩⟩,⟨⟨(R u87 Z340 87),Z3886,(R (R Z7735 u30 30) u92 92),(R u87 Z340 87)⟩,⟨(R u8 Z1213 8),(R (R Z5080 u78 78) u102 102),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u43 Z2216 43),(R (R Z5746 u29 29) u93 93),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z2891 u128 128),(R (R Z7117 u64 64) u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R Z559 u91 91),Z4232,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u27 Z1384 27),(R Z5192 u78 78),(R u27 Z1384 27),(R u27 Z1384 27)⟩,⟨(R u45 Z2333 45),Z6042,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3183 u30 30),(R (R Z7297 u16 16) u92 92),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4576,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1779 u102 102),Z5308,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2553 113),Z6759,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3454,(R Z7390 u16 16),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3762,Z7635,(R u8 Z158 8)⟩,⟨Z1125,(R (R Z5008 u29 29) u93 93),Z1125,Z1125⟩,⟨Z2055,Z5616,Z2055,Z2055⟩,⟨Z2801,Z6959,Z2801,Z2801⟩⟩,⟨⟨(R u8 Z372 8),Z4102,(R (R (R Z7781 u30 30) u64 64) u128 128),(R u8 Z372 8)⟩,⟨Z1238,(R (R (R Z5116 u29 29) u78 78) u93 93),Z1238,Z1238⟩,⟨(R u107 Z2238 107),Z5773,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2971,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2971,Z2971⟩⟩,⟨⟨(R Z614 u92 92),Z4346,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R (R Z1566 u78 78) u93 93),Z5221,(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6312 u92 92),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3232 u64 64),(R Z7318 u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z933,Z4674,Z933,Z933⟩,⟨Z1833,Z5373,Z1833,Z1833⟩,⟨(R u113 Z2616 113),Z6788,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3498,Z7419,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3616,(R Z7453 u30 30),(R u65 Z28 65)⟩,⟨Z1003,(R Z4914 u78 78),Z1003,Z1003⟩,⟨Z1884,Z5438,Z1884,Z1884⟩,⟨Z2673,(R (R Z6862 u64 64) u128 128),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z221 65),Z3825,(R (R Z7666 u64 64) u128 128),(R u65 Z221 65)⟩,⟨Z1146,Z5041,Z1146,Z1146⟩,⟨(R (R Z2098 u72 72) u102 102),(R (R Z5712 u29 29) u93 93),(R (R Z2098 u72 72) u102 102),(R (R Z2098 u72 72) u102 102)⟩,⟨Z2840,(R (R (R Z7000 u64 64) u92 92) u128 128),Z2840,Z2840⟩⟩,⟨⟨Z477,(R Z4156 u78 78),Z7843,Z477⟩,⟨Z1322,(R Z5152 u78 78),Z1322,Z1322⟩,⟨(R u124 (R u107 Z2278 107) 124),Z5813,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R u43 (R u27 Z3019 27) 43),(R (R Z7237 u64 64) u128 128),(R u43 (R u27 Z3019 27) 43),(R u43 (R u27 Z3019 27) 43)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4520 u29 29) u93 93),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z5269 u102 102),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2507 113),(R Z6556 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3327,(R (R (R Z7342 u16 16) u64 64) u128 128),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3656,(R Z7525 u92 92),(R u1 Z45 1)⟩,⟨Z1034,(R (R Z4941 u29 29) u93 93),Z1034,Z1034⟩,⟨Z1959,(R Z5482 u102 102),Z1959,Z1959⟩,⟨(R u113 Z2726 113),Z6910,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z267,Z3874,(R (R (R Z7696 u64 64) u92 92) u128 128),Z267⟩,⟨(R u87 Z1189 87),(R Z5064 u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2195,(R (R (R Z5731 u29 29) u93 93) u102 102),Z2195,Z2195⟩,⟨Z2867,(R (R Z7035 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨(R Z511 u78 78),Z4204,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1356 u92 92),(R Z5172 u78 78),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2317 109),Z5855,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u45 Z3119 45),(R (R Z7271 u64 64) u128 128),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R (R Z825 u72 72) u78 78),(R (R Z4550 u29 29) u93 93),(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5291 u102 102),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2524 49),(R Z6722 u30 30),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3399,(R (R Z7362 u16 16) u30 30),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3716,(R (R Z7587 u64 64) u128 128),(R u1 Z104 1)⟩,⟨Z1098,Z4982,Z1098,Z1098⟩,⟨Z2032,(R (R Z5601 u29 29) u93 93),Z2032,Z2032⟩,⟨Z2773,(R Z6929 u16 16),Z2773,Z2773⟩⟩,⟨⟨Z344,Z4058,(R Z7759 u92 92),Z344⟩,⟨(R u8 Z1217 8),(R Z5084 u78 78),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u43 Z2224 43),(R Z5753 u102 102),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u113 Z2928 113),(R (R Z7162 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z587 u16 16),Z4240,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u27 Z1416 27),Z5202,(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u45 Z2337 45),(R Z6234 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3193,(R Z7302 u16 16),Z3193,Z3193⟩⟩,⟨⟨Z907,Z4588,Z907,Z907⟩,⟨Z1784,(R (R Z5341 u29 29) u93 93),Z1784,Z1784⟩,⟨(R u113 Z2557 113),(R Z6766 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3460,(R (R (R Z7394 u16 16) u64 64) u128 128),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z165,Z3767,Z7641,Z165⟩,⟨Z1129,(R Z5013 u102 102),Z1129,Z1129⟩,⟨(R u8 Z2059 8),(R Z5626 u102 102),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2815,Z6967,Z2815,Z2815⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4116,(R (R (R Z7793 u30 30) u64 64) u128 128),(R (R u8 Z378 8) u16 16)⟩,⟨(R Z1253 u72 72),(R Z5120 u78 78),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2242,Z5778,Z2242,Z2242⟩,⟨(R u124 Z2976 124),Z7200,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z618,Z4364,Z618,Z618⟩,⟨(R Z1571 u78 78),(R Z5239 u102 102),(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R Z2457 u16 16),Z6342,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3237,(R (R Z7322 u16 16) u92 92),Z3237,Z3237⟩⟩,⟨⟨(R u87 Z969 87),Z4702,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1849,Z5377,Z1849,Z1849⟩,⟨Z2647,(R Z6797 u30 30),Z2647,Z2647⟩,⟨Z3506,(R Z7425 u30 30),Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3545,(R (R Z7433 u64 64) u128 128),(R u1 Z8 1)⟩,⟨Z992,Z4718,Z992,Z992⟩,⟨Z1862,Z5384,Z1862,Z1862⟩,⟨(R Z2653 u60 60),(R Z6820 u30 30),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z182,Z3795,(R Z7647 u92 92),Z182⟩,⟨Z1134,Z5020,Z1134,Z1134⟩,⟨(R u8 Z2064 8),Z5638,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2821,Z6974,Z2821,Z2821⟩⟩,⟨⟨(R u65 Z437 65),(R Z4128 u78 78),(R (R Z7814 u64 64) u128 128),(R u65 Z437 65)⟩,⟨(R Z1304 u91 91),(R (R (R (R Z5140 u29 29) u78 78) u93 93) u102 102),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u43 Z2249 43),Z5785,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u124 Z2986 124),Z7216,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u109 Z659 109),Z4432,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u27 Z1591 27),Z5245,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨Z2479,Z6452,Z2479,Z2479⟩,⟨(R Z3261 u128 128),(R Z7330 u16 16),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3632,(R (R Z7478 u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z1008,Z4922,Z1008,Z1008⟩,⟨Z1889,(R (R (R Z5456 u29 29) u93 93) u102 102),Z1889,Z1889⟩,⟨(R u49 Z2688 49),Z6889,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3831,(R (R Z7677 u64 64) u128 128),(R u65 Z232 65)⟩,⟨(R u87 Z1178 87),Z5047,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z5718 u29 29) u93 93),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2847,(R Z7007 u30 30),Z2847,Z2847⟩⟩,⟨⟨Z484,(R Z4170 u78 78),Z484,Z484⟩,⟨Z1339,(R Z5158 u78 78),Z1339,Z1339⟩,⟨(R u45 Z2306 45),(R Z5822 u102 102),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u107 Z3042 107),(R (R Z7247 u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z758,(R (R Z4530 u29 29) u93 93),Z758,Z758⟩,⟨Z1659,Z5275,Z1659,Z1659⟩,⟨(R u113 Z2512 113),(R (R (R Z6597 u30 30) u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3357,(R Z7348 u16 16),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3680,(R (R Z7545 u64 64) u128 128),(R u65 Z66 65)⟩,⟨(R Z1041 u92 92),Z4951,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1967,Z5490,Z1967,Z1967⟩,⟨Z2748,(R Z6918 u16 16),Z2748,Z2748⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),Z3879,Z7723,(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨(R u87 Z1194 87),(R Z5069 u78 78),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2203,(R (R Z5737 u29 29) u93 93),Z2203,Z2203⟩,⟨Z2876,(R Z7056 u16 16),Z2876,Z2876⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z4214,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u27 Z1363 27),(R Z5181 u78 78),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u109 Z2326 109),Z5865,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 Z3145 109),Z7288,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4558 u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1749,Z5298,Z1749,Z1749⟩,⟨(R u49 Z2529 49),Z6736,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3433,(R Z7375 u16 16),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3733,(R Z7601 u30 30),(R u65 Z127 65)⟩,⟨Z1107,Z4990,Z1107,Z1107⟩,⟨Z2048,(R (R Z5607 u29 29) u93 93),Z2048,Z2048⟩,⟨(R Z2783 u102 102),Z6935,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R u8 Z357 8),Z4082,(R (R (R Z7765 u64 64) u92 92) u128 128),(R u8 Z357 8)⟩,⟨(R Z1223 u23 23),(R Z5093 u78 78),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u107 Z2230 107),Z5760,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2953,(R Z7177 u16 16),Z2953,Z2953⟩⟩,⟨⟨Z592,(R (R Z4270 u29 29) u93 93),Z592,Z592⟩,⟨Z1425,(R (R Z5211 u29 29) u93 93),Z1425,Z1425⟩,⟨(R u109 Z2361 109),(R Z6280 u16 16),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3205 u128 128),(R Z7307 u16 16),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z923,Z4618,Z923,Z923⟩,⟨(R u43 Z1802 43),(R (R (R Z5365 u29 29) u93 93) u102 102),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2591 49),(R Z6774 u16 16),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3467,Z7405,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3555,(R (R Z7443 u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z996,(R Z4905 u78 78),Z996,Z996⟩,⟨Z1870,(R Z5395 u102 102),Z1870,Z1870⟩,⟨(R u124 Z2662 124),Z6831,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R Z190 u72 72),Z3811,(R (R (R Z7651 u64 64) u92 92) u128 128),(R Z190 u72 72)⟩,⟨Z1138,Z5028,Z1138,Z1138⟩,⟨(R u8 Z2068 8),Z5646,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R u87 Z2828 87),(R Z6982 u92 92),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z455,(R (R (R Z4145 u29 29) u78 78) u93 93),(R (R Z7829 u64 64) u128 128),Z455⟩,⟨Z1309,(R (R (R Z5144 u29 29) u78 78) u93 93),Z1309,Z1309⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z5792 u102 102),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨Z2991,(R (R Z7226 u64 64) u128 128),Z2991,Z2991⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4468,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u87 Z1618 87),(R (R (R Z5260 u29 29) u93 93) u102 102),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R Z2485 u128 128),(R (R Z6492 u64 64) u128 128),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3318,(R (R Z7334 u16 16) u30 30),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3639,(R (R Z7488 u64 64) u128 128),(R u1 Z38 1)⟩,⟨Z1019,(R Z4929 u102 102),Z1019,Z1019⟩,⟨(R u45 Z1905 45),(R (R Z5460 u29 29) u93 93),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2712 113),(R Z6901 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u8 Z249 8),Z3847,Z7682,(R u8 Z249 8)⟩,⟨(R u87 Z1182 87),Z5053,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5723 u29 29) u93 93),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2856,Z7016,Z2856,Z2856⟩⟩,⟨⟨Z500,(R Z4182 u78 78),Z500,Z500⟩,⟨Z1343,(R Z5164 u78 78),Z1343,Z1343⟩,⟨(R u45 Z2310 45),(R Z5834 u102 102),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R (R u124 (R Z3101 u92 92) 124) u128 128),(R Z7255 u92 92),(R (R u124 (R Z3101 u92 92) 124) u128 128),(R (R u124 (R Z3101 u92 92) 124) u128 128)⟩⟩,⟨⟨Z775,(R (R Z4538 u29 29) u93 93),Z775,Z775⟩,⟨(R (R Z1674 u92 92) u128 128),Z5281,(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u113 Z2516 113),Z6606,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3384,(R (R (R Z7353 u16 16) u30 30) u92 92),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3688,(R Z7568 u92 92),(R u65 Z70 65)⟩,⟨(R Z1067 u29 29),Z4959,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z2006,Z5498,Z2006,Z2006⟩,⟨Z2754,(R (R Z6922 u16 16) u92 92),Z2754,Z2754⟩⟩,⟨⟨(R u8 Z304 8),Z3883,(R (R Z7729 u64 64) u128 128),(R u8 Z304 8)⟩,⟨(R u87 Z1199 87),(R (R (R Z5077 u29 29) u78 78) u93 93),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u43 Z2212 43),(R (R Z5742 u29 29) u93 93),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2885,Z7107,Z2885,Z2885⟩⟩,⟨⟨(R u107 Z547 107),(R Z4224 u102 102),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u27 Z1369 27),(R Z5186 u78 78),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u45 Z2330 45),(R (R Z6026 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7294 u16 16),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4566,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1771,Z5303,Z1771,Z1771⟩,⟨(R u113 Z2550 113),(R Z6754 u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3439,(R (R (R Z7382 u16 16) u64 64) u128 128),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3759,(R (R Z7629 u64 64) u128 128),(R u8 Z146 8)⟩,⟨Z1122,(R (R Z5005 u29 29) u93 93),Z1122,Z1122⟩,⟨Z2052,Z5612,Z2052,Z2052⟩,⟨Z2787,Z6944,Z2787,Z2787⟩⟩,⟨⟨(R u8 Z365 8),(R Z4092 u102 102),(R Z7772 u30 30),(R u8 Z365 8)⟩,⟨(R u87 Z1232 87),(R Z5098 u78 78),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u107 Z2235 107),Z5768,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2965,(R Z7183 u16 16),Z2965,Z2965⟩⟩,⟨⟨Z609,(R (R Z4326 u29 29) u93 93),Z609,Z609⟩,⟨Z1558,Z5216,Z1558,Z1558⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6306,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3209,(R (R Z7311 u16 16) u30 30),Z3209,Z3209⟩⟩,⟨⟨Z930,(R Z4636 u102 102),Z930,Z930⟩,⟨(R u107 Z1819 107),(R (R Z5369 u29 29) u93 93),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2605 113),Z6779,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3493,Z7412,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3613,(R Z7449 u92 92),(R u65 Z25 65)⟩,⟨Z1000,(R Z4911 u78 78),Z1000,Z1000⟩,⟨Z1877,(R (R Z5432 u29 29) u93 93),Z1877,Z1877⟩,⟨(R u124 Z2669 124),(R Z6850 u30 30),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u1 Z195 1),Z3818,(R Z7656 u30 30),(R u1 Z195 1)⟩,⟨Z1143,(R Z5034 u102 102),Z1143,Z1143⟩,⟨Z2083,(R (R (R Z5709 u29 29) u93 93) u102 102),Z2083,Z2083⟩,⟨(R u87 Z2832 87),(R (R Z6992 u30 30) u92 92),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z471,(R Z4150 u78 78),Z7837,Z471⟩,⟨Z1316,(R (R Z5149 u78 78) u102 102),Z1316,Z1316⟩,⟨(R u107 Z2275 107),Z5801,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u43 Z3011 43),Z7233,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z724,(R (R Z4516 u29 29) u93 93),Z724,Z724⟩,⟨(R (R Z1646 u16 16) u30 30),(R (R Z5266 u29 29) u93 93),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u49 Z2496 49),Z6528,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3324,(R Z7339 u16 16),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3652,Z7506,(R u1 Z42 1)⟩,⟨Z1027,Z4935,Z1027,Z1027⟩,⟨Z1947,Z5475,Z1947,Z1947⟩,⟨(R u113 Z2719 113),Z6906,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u8 Z262 8),Z3866,(R (R Z7688 u30 30) u92 92),(R u8 Z262 8)⟩,⟨(R u87 Z1186 87),(R Z5060 u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2176,(R (R (R Z5727 u29 29) u93 93) u102 102),Z2176,Z2176⟩,⟨(R Z2864 u64 64),(R (R Z7030 u64 64) u128 128),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z507 u78 78),Z4196,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1353,(R (R Z5168 u78 78) u102 102),Z1353,Z1353⟩,⟨(R u109 Z2314 109),Z5849,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3105,(R Z7260 u30 30),Z3105,Z3105⟩⟩,⟨⟨Z813,(R (R Z4547 u29 29) u93 93),Z813,Z813⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5287 u102 102),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2521 113),(R Z6715 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3394,(R (R Z7358 u16 16) u92 92),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3712,(R Z7578 u92 92),(R u1 Z91 1)⟩,⟨(R Z1093 u93 93),Z4964,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z2021,(R (R Z5598 u29 29) u93 93),Z2021,Z2021⟩,⟨Z2764,(R Z6926 u16 16),Z2764,Z2764⟩⟩,⟨⟨Z341,(R Z4050 u78 78),(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),Z341⟩,⟨Z1214,(R Z5081 u78 78),Z1214,Z1214⟩,⟨(R u43 Z2221 43),(R (R Z5748 u29 29) u93 93),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R Z2892 u128 128),(R Z7139 u30 30),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z565,Z4234,Z565,Z565⟩,⟨(R u27 Z1385 27),Z5195,(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u45 Z2334 45),Z6044,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R Z7298 u16 16) u30 30),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨Z894,Z4582,Z894,Z894⟩,⟨(R Z1780 u102 102),Z5309,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2554 113),(R (R Z6763 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3455,(R (R (R Z7391 u16 16) u64 64) u128 128),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3763,Z7638,(R u8 Z159 8)⟩,⟨Z1126,(R (R Z5010 u29 29) u93 93),Z1126,Z1126⟩,⟨(R u8 Z2056 8),(R Z5617 u102 102),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2804,Z6960,Z2804,Z2804⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z4104,(R (R (R Z7786 u30 30) u64 64) u128 128),(R (R u8 Z374 8) u16 16)⟩,⟨Z1240,(R Z5117 u78 78),Z1240,Z1240⟩,⟨(R u107 Z2239 107),Z5774,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z2972 u60 60),Z7190,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R Z615 u92 92),Z4348,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R (R Z1568 u78 78) u93 93),(R (R Z5236 u29 29) u93 93),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6314 u30 30),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3234 u64 64),(R (R (R Z7319 u16 16) u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z934,Z4676,Z934,Z934⟩,⟨Z1837,(R Z5374 u102 102),Z1837,Z1837⟩,⟨(R u113 Z2617 113),(R (R Z6792 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3500,(R (R Z7422 u64 64) u128 128),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3617,(R Z7455 u30 30),(R u65 Z29 65)⟩,⟨Z1004,(R Z4917 u78 78),Z1004,Z1004⟩,⟨Z1885,Z5441,Z1885,Z1885⟩,⟨(R u124 Z2674 124),Z6863,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u65 Z225 65),Z3826,(R (R Z7672 u64 64) u128 128),(R u65 Z225 65)⟩,⟨Z1147,Z5042,Z1147,Z1147⟩,⟨(R (R Z2099 u72 72) u102 102),(R (R Z5713 u29 29) u93 93),(R (R Z2099 u72 72) u102 102),(R (R Z2099 u72 72) u102 102)⟩,⟨Z2841,(R Z7001 u30 30),Z2841,Z2841⟩⟩,⟨⟨Z478,(R (R Z4158 u78 78) u102 102),(R (R Z7845 u64 64) u128 128),Z478⟩,⟨Z1323,(R Z5153 u78 78),Z1323,Z1323⟩,⟨(R u45 Z2298 45),Z5816,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7238 u92 92),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R Z749 u16 16),(R (R (R Z4522 u29 29) u93 93) u102 102),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5270,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2508 113),(R Z6562 u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3328,(R (R Z7343 u16 16) u92 92),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3671,(R Z7526 u92 92),(R u65 Z62 65)⟩,⟨(R Z1036 u92 92),Z4942,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1962,(R Z5484 u102 102),Z1962,Z1962⟩,⟨Z2731,Z6913,Z2731,Z2731⟩⟩,⟨⟨Z272,Z3875,(R Z7697 u30 30),Z272⟩,⟨(R u87 Z1190 87),(R (R Z5065 u78 78) u102 102),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2199,(R (R Z5732 u29 29) u93 93),Z2199,Z2199⟩,⟨Z2869,(R (R Z7036 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨Z512,(R (R Z4209 u29 29) u93 93),Z512,Z512⟩,⟨(R Z1357 u92 92),(R Z5173 u78 78),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2320 109),Z5856,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 Z3134 109),(R (R Z7282 u64 64) u128 128),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R Z826 u78 78),(R (R Z4551 u29 29) u93 93),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5292,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2525 49),Z6725,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3412,(R (R Z7364 u16 16) u30 30),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3718,(R Z7593 u92 92),(R u65 Z115 65)⟩,⟨Z1099,(R Z4983 u102 102),Z1099,Z1099⟩,⟨Z2043,(R (R Z5602 u29 29) u93 93),Z2043,Z2043⟩,⟨Z2775,(R Z6930 u16 16),Z2775,Z2775⟩⟩,⟨⟨(R u87 Z346 87),Z4060,(R Z7760 u92 92),(R u87 Z346 87)⟩,⟨(R u8 Z1218 8),(R Z5086 u78 78),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u43 Z2225 43),Z5754,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u113 Z2934 113),(R Z7173 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z588 u16 16),Z4246,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u27 Z1418 27),Z5204,(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u45 Z2338 45),(R Z6236 u16 16),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3201,(R Z7303 u16 16),Z3201,Z3201⟩⟩,⟨⟨Z908,Z4600,Z908,Z908⟩,⟨(R u43 Z1789 43),Z5347,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2558 113),(R Z6767 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3462,(R (R (R Z7396 u16 16) u64 64) u128 128),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z175,Z3769,(R (R Z7642 u64 64) u128 128),Z175⟩,⟨Z1130,Z5014,Z1130,Z1130⟩,⟨Z2060,(R Z5628 u102 102),Z2060,Z2060⟩,⟨Z2816,(R (R Z6970 u64 64) u128 128),Z2816,Z2816⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4120,(R (R (R Z7795 u30 30) u64 64) u128 128),(R (R u8 Z379 8) u16 16)⟩,⟨(R Z1279 u29 29),(R Z5122 u78 78),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u43 Z2243 43),Z5779,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2978,(R (R Z7201 u64 64) u128 128),Z2978,Z2978⟩⟩,⟨⟨(R u45 Z622 45),Z4366,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1572,Z5240,Z1572,Z1572⟩,⟨(R (R Z2458 u16 16) u64 64),Z6344,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3248,(R (R Z7323 u16 16) u30 30),Z3248,Z3248⟩⟩,⟨⟨(R Z986 u91 91),Z4704,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1850,Z5378,Z1850,Z1850⟩,⟨(R Z2649 u60 60),Z6798,(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3517,Z7428,Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3546,(R Z7434 u92 92),(R u1 Z18 1)⟩,⟨Z993,Z4720,Z993,Z993⟩,⟨Z1863,Z5389,Z1863,Z1863⟩,⟨(R Z2654 u60 60),Z6824,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z187,Z3799,(R Z7648 u92 92),Z187⟩,⟨Z1135,Z5023,Z1135,Z1135⟩,⟨(R u8 Z2065 8),Z5639,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨(R u87 Z2822 87),Z6976,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4132 u78 78),(R (R Z7816 u64 64) u128 128),(R u65 Z440 65)⟩,⟨(R Z1305 u93 93),(R (R (R Z5141 u29 29) u78 78) u93 93),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u43 Z2251 43),Z5788,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u124 Z2987 124),(R Z7217 u92 92),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R Z4438 u102 102),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R u87 Z1606 87),Z5246,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R Z2482 u128 128),(R Z6456 u92 92),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R Z3262 u128 128),(R (R (R Z7331 u16 16) u64 64) u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3633,(R (R Z7482 u64 64) u128 128),Z35⟩,⟨Z1009,Z4924,Z1009,Z1009⟩,⟨Z1890,(R (R Z5457 u29 29) u93 93),Z1890,Z1890⟩,⟨(R u49 Z2694 49),(R Z6892 u30 30),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3833,Z7678,(R u65 Z237 65)⟩,⟨(R u87 Z1179 87),Z5049,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5719 u29 29) u93 93),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2850,(R (R (R Z7008 u30 30) u64 64) u128 128),Z2850,Z2850⟩⟩,⟨⟨Z488,(R Z4172 u78 78),Z488,Z488⟩,⟨Z1340,(R Z5159 u78 78),Z1340,Z1340⟩,⟨(R u45 Z2307 45),(R Z5828 u102 102),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u124 Z3080 124),(R (R Z7248 u30 30) u92 92),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z772,(R (R Z4532 u29 29) u93 93),Z772,Z772⟩,⟨Z1665,Z5276,Z1665,Z1665⟩,⟨(R u113 Z2513 113),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3359,(R Z7349 u16 16),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3682,(R (R Z7556 u64 64) u128 128),(R u65 Z67 65)⟩,⟨(R (R Z1063 u23 23) u29 29),Z4953,(R (R Z1063 u23 23) u29 29),(R (R Z1063 u23 23) u29 29)⟩,⟨Z1968,Z5493,Z1968,Z1968⟩,⟨Z2749,(R Z6919 u16 16),Z2749,Z2749⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3880,Z7724,(R (R Z298 u78 78) u102 102)⟩,⟨(R u87 Z1196 87),(R Z5071 u78 78),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2204,(R (R Z5738 u29 29) u93 93),Z2204,Z2204⟩,⟨Z2878,(R (R Z7059 u16 16) u30 30),Z2878,Z2878⟩⟩,⟨⟨(R u43 (R u27 Z532 27) 43),Z4216,(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨(R u27 Z1365 27),(R Z5182 u78 78),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u109 Z2327 109),Z5868,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3153 u93 93),(R (R Z7289 u64 64) u128 128),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4559 u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1754,Z5299,Z1754,Z1754⟩,⟨(R u49 Z2530 49),(R Z6739 u30 30),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3434,(R (R (R Z7376 u16 16) u64 64) u128 128),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3735,(R (R (R Z7604 u30 30) u64 64) u128 128),(R u65 Z130 65)⟩,⟨Z1108,(R (R Z5002 u29 29) u93 93),Z1108,Z1108⟩,⟨Z2049,Z5608,Z2049,Z2049⟩,⟨(R Z2784 u102 102),(R Z6936 u92 92),(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨(R u8 Z359 8),Z4084,(R (R (R Z7767 u64 64) u92 92) u128 128),(R u8 Z359 8)⟩,⟨(R u87 Z1228 87),(R (R Z5094 u78 78) u102 102),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R u107 Z2232 107),(R Z5761 u102 102),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2956,(R (R Z7178 u16 16) u92 92),Z2956,Z2956⟩⟩,⟨⟨Z596,(R (R Z4272 u29 29) u93 93),Z596,Z596⟩,⟨Z1427,Z5213,Z1427,Z1427⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3206 u128 128),(R Z7308 u16 16),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z924,Z4620,Z924,Z924⟩,⟨Z1807,(R (R Z5366 u29 29) u93 93),Z1807,Z1807⟩,⟨(R u113 Z2602 113),(R Z6775 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3488,Z7406,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3566,(R (R Z7444 u30 30) u92 92),(R u65 Z22 65)⟩,⟨Z997,(R Z4906 u78 78),Z997,Z997⟩,⟨Z1873,Z5403,Z1873,Z1873⟩,⟨(R u124 Z2663 124),(R (R Z6839 u30 30) u92 92),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R Z192 u72 72),Z3813,(R Z7652 u30 30),(R Z192 u72 72)⟩,⟨Z1139,(R Z5030 u102 102),Z1139,Z1139⟩,⟨(R u8 Z2069 8),Z5649,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R u87 Z2829 87),Z6988,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z459,(R (R (R Z4146 u29 29) u78 78) u93 93),Z7833,Z459⟩,⟨Z1310,(R (R (R Z5146 u29 29) u78 78) u93 93),Z1310,Z1310⟩,⟨(R u107 Z2272 107),(R Z5794 u102 102),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2992,Z7227,Z2992,Z2992⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z4513 u29 29) u93 93),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R (R Z1621 u91 91) u93 93),(R (R Z5262 u29 29) u93 93),(R (R Z1621 u91 91) u93 93),(R (R Z1621 u91 91) u93 93)⟩,⟨(R Z2486 u128 128),(R Z6494 u92 92),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3319,(R Z7336 u16 16),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3641,(R Z7502 u92 92),(R u1 Z39 1)⟩,⟨Z1021,Z4931,Z1021,Z1021⟩,⟨(R u109 Z1930 109),(R (R Z5462 u29 29) u93 93),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2713 113),Z6902,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u8 Z251 8),Z3848,(R (R Z7684 u64 64) u128 128),(R u8 Z251 8)⟩,⟨(R u87 Z1183 87),Z5056,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2155,(R (R Z5724 u29 29) u93 93),Z2155,Z2155⟩,⟨Z2859,(R (R Z7021 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨Z501,(R Z4184 u78 78),Z501,Z501⟩,⟨Z1350,(R (R Z5165 u78 78) u102 102),Z1350,Z1350⟩,⟨(R u45 Z2311 45),(R Z5837 u102 102),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u124 (R Z3102 u92 92) 124),(R (R (R Z7256 u64 64) u92 92) u128 128),(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨Z776,(R (R Z4540 u29 29) u93 93),Z776,Z776⟩,⟨(R Z1675 u128 128),Z5283,(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u113 Z2517 113),(R (R Z6628 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3385,(R (R Z7354 u16 16) u92 92),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3707,(R Z7569 u30 30),(R u65 Z71 65)⟩,⟨(R u87 Z1071 87),Z4960,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2017,Z5502,Z2017,Z2017⟩,⟨Z2757,(R (R Z6923 u16 16) u30 30),Z2757,Z2757⟩⟩,⟨⟨(R u8 Z309 8),Z3884,(R (R Z7732 u64 64) u128 128),(R u8 Z309 8)⟩,⟨Z1201,(R Z5078 u78 78),Z1201,Z1201⟩,⟨(R u43 Z2213 43),(R (R Z5743 u29 29) u93 93),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2888 u128 128),(R Z7109 u30 30),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u107 Z551 107),Z4226,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u27 Z1371 27),(R Z5188 u78 78),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u45 Z2331 45),(R Z6038 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7295 u16 16),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4568,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1772,Z5305,Z1772,Z1772⟩,⟨(R u113 Z2551 113),(R Z6755 u30 30),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3451,(R Z7388 u16 16),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z150,Z3760,(R Z7633 u92 92),Z150⟩,⟨Z1123,(R (R Z5006 u29 29) u93 93),Z1123,Z1123⟩,⟨(R u8 Z2053 8),Z5613,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2792,(R (R Z6945 u64 64) u128 128),Z2792,Z2792⟩⟩,⟨⟨(R u8 Z366 8),Z4094,(R (R (R Z7775 u30 30) u64 64) u128 128),(R u8 Z366 8)⟩,⟨(R u87 Z1234 87),(R Z5100 u78 78),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u107 Z2236 107),Z5769,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z2968 u60 60),(R Z7184 u16 16),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R Z612 u92 92),(R (R Z4328 u29 29) u93 93),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1560,Z5218,Z1560,Z1560⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6308,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3210 u128 128),(R Z7315 u16 16),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z931,(R Z4644 u102 102),Z931,Z931⟩,⟨(R u107 Z1827 107),(R (R Z5371 u29 29) u93 93),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2612 113),Z6781,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3495,(R Z7413 u92 92),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3614,(R Z7451 u92 92),(R u65 Z26 65)⟩,⟨Z1001,(R Z4912 u78 78),Z1001,Z1001⟩,⟨Z1879,(R Z5435 u102 102),Z1879,Z1879⟩,⟨(R u124 Z2671 124),(R Z6851 u30 30),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u1 Z200 1),Z3821,(R Z7658 u30 30),(R u1 Z200 1)⟩,⟨Z1144,(R Z5035 u102 102),Z1144,Z1144⟩,⟨Z2092,(R (R Z5710 u29 29) u93 93),Z2092,Z2092⟩,⟨(R u87 Z2833 87),(R Z6997 u92 92),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z472,(R Z4152 u78 78),(R (R Z7839 u64 64) u128 128),Z472⟩,⟨Z1317,(R Z5150 u78 78),Z1317,Z1317⟩,⟨(R u124 (R u107 Z2276 107) 124),Z5803,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u43 (R u27 Z3015 27) 43),Z7234,(R u43 (R u27 Z3015 27) 43),(R u43 (R u27 Z3015 27) 43)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4517 u29 29) u93 93),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1647 u30 30) u64 64),(R (R Z5267 u29 29) u93 93),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u49 Z2505 49),(R (R Z6530 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3325,(R Z7340 u16 16),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3653,Z7507,(R u1 Z43 1)⟩,⟨Z1028,Z4936,Z1028,Z1028⟩,⟨Z1955,Z5480,Z1955,Z1955⟩,⟨(R u113 Z2720 113),(R Z6907 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3868,(R Z7693 u92 92),(R u8 Z263 8)⟩,⟨(R u87 Z1187 87),(R (R (R Z5062 u29 29) u78 78) u93 93),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2177,(R (R (R Z5728 u29 29) u93 93) u102 102),Z2177,Z2177⟩,⟨(R Z2865 u64 64),Z7031,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z508 u78 78),Z4201,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1354 u92 92),(R (R Z5170 u78 78) u102 102),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2315 109),Z5852,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 Z3108 45),(R Z7261 u30 30),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z822,(R (R Z4548 u29 29) u93 93),Z822,Z822⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5288 u102 102),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2522,Z6719,Z2522,Z2522⟩,⟨Z3395,(R (R Z7360 u16 16) u92 92),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3713,Z7584,(R u1 Z100 1)⟩,⟨Z1095,Z4965,Z1095,Z1095⟩,⟨Z2022,(R (R Z5599 u29 29) u93 93),Z2022,Z2022⟩,⟨Z2769,(R Z6927 u16 16),Z2769,Z2769⟩⟩,⟨⟨(R u87 Z342 87),(R Z4052 u78 78),(R (R (R Z7747 u64 64) u92 92) u128 128),(R u87 Z342 87)⟩,⟨(R u8 Z1215 8),(R Z5082 u78 78),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u43 Z2222 43),(R (R Z5749 u29 29) u93 93),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u49 Z2902 49),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z579,Z4236,Z579,Z579⟩,⟨(R u27 Z1414 27),(R (R Z5197 u29 29) u93 93),(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u45 Z2335 45),(R Z6066 u30 30),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3189,(R Z7299 u16 16),Z3189,Z3189⟩⟩,⟨⟨Z905,Z4584,Z905,Z905⟩,⟨Z1781,Z5312,Z1781,Z1781⟩,⟨(R u113 Z2555 113),(R Z6764 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3456,(R Z7392 u16 16),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3764,Z7639,(R u8 Z160 8)⟩,⟨Z1127,(R (R Z5011 u29 29) u93 93),Z1127,Z1127⟩,⟨Z2057,Z5624,Z2057,Z2057⟩,⟨(R Z2810 u23 23),(R Z6961 u92 92),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4108,(R (R (R Z7790 u30 30) u64 64) u128 128),(R (R u8 Z375 8) u16 16)⟩,⟨Z1242,(R Z5118 u78 78),Z1242,Z1242⟩,⟨(R u107 Z2240 107),Z5775,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u124 Z2973 124),Z7191,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R Z616 u92 92),Z4354,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R (R Z1569 u78 78) u93 93),Z5237,(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨Z2435,Z6334,Z2435,Z2435⟩,⟨(R Z3235 u64 64),(R Z7320 u16 16),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z959 u23 23),Z4680,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1840,Z5375,Z1840,Z1840⟩,⟨Z2626,Z6794,Z2626,Z2626⟩,⟨Z3501,Z7423,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3618,(R Z7457 u30 30),(R u65 Z30 65)⟩,⟨Z1005,(R Z4919 u78 78),Z1005,Z1005⟩,⟨Z1886,Z5442,Z1886,Z1886⟩,⟨Z2677,(R (R Z6868 u64 64) u128 128),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z226 65),Z3827,Z7673,(R u65 Z226 65)⟩,⟨(R u87 Z1175 87),Z5043,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R Z2100 u72 72),(R (R Z5715 u29 29) u93 93),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2843,(R Z7002 u30 30),Z2843,Z2843⟩⟩,⟨⟨Z480,(R (R Z4160 u78 78) u102 102),(R (R Z7847 u64 64) u128 128),Z480⟩,⟨Z1327,(R Z5155 u78 78),Z1327,Z1327⟩,⟨(R u45 Z2299 45),(R Z5818 u102 102),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7240,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨Z750,(R (R (R Z4524 u29 29) u93 93) u102 102),Z750,Z750⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5271,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2509 113),(R (R (R Z6566 u64 64) u92 92) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3339,(R (R Z7344 u16 16) u30 30),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3672,(R (R (R Z7530 u64 64) u92 92) u128 128),(R u65 Z63 65)⟩,⟨(R Z1037 u92 92),Z4943,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1964,(R Z5486 u102 102),Z1964,Z1964⟩,⟨Z2734,Z6915,Z2734,Z2734⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3876,(R (R (R Z7704 u30 30) u64 64) u128 128),(R (R Z294 u72 72) u78 78)⟩,⟨(R u87 Z1191 87),(R Z5066 u78 78),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2200,(R (R Z5733 u29 29) u93 93),Z2200,Z2200⟩,⟨Z2870,(R Z7053 u16 16),Z2870,Z2870⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4210 u29 29) u93 93),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1359 u92 92),(R Z5176 u78 78),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2323 109),Z5858,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 Z3137 109),Z7283,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R (R Z4552 u29 29) u93 93),(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1731,Z5294,Z1731,Z1731⟩,⟨(R u49 Z2526 49),Z6727,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3417,(R (R Z7366 u16 16) u30 30),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3719,(R Z7595 u92 92),(R u65 Z117 65)⟩,⟨Z1101,Z4985,Z1101,Z1101⟩,⟨Z2044,(R (R Z5603 u29 29) u93 93),Z2044,Z2044⟩,⟨Z2778,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨(R Z348 u72 72),Z4070,(R (R (R Z7762 u64 64) u92 92) u128 128),(R Z348 u72 72)⟩,⟨Z1219,(R Z5087 u78 78),Z1219,Z1219⟩,⟨(R u107 Z2226 107),Z5755,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u113 Z2937 113),(R Z7174 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z589,Z4248,Z589,Z589⟩,⟨(R u27 Z1419 27),Z5206,(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u45 Z2339 45),(R Z6248 u16 16),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3202,(R Z7304 u16 16),Z3202,Z3202⟩⟩,⟨⟨Z920,Z4606,Z920,Z920⟩,⟨(R u43 Z1792 43),Z5351,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2576 49),(R (R Z6769 u16 16) u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3463,(R (R (R Z7397 u16 16) u64 64) u128 128),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z176,Z3773,(R (R Z7643 u30 30) u92 92),Z176⟩,⟨Z1131,Z5015,Z1131,Z1131⟩,⟨Z2061,(R Z5630 u102 102),Z2061,Z2061⟩,⟨(R u87 Z2817 87),Z6971,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4122 u78 78),(R (R (R Z7796 u30 30) u64 64) u128 128),(R u1 Z408 1)⟩,⟨Z1290,(R Z5126 u78 78),Z1290,Z1290⟩,⟨(R u43 Z2244 43),Z5781,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u124 Z2983 124),(R Z7205 u92 92),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u45 Z625 45),Z4368,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u27 Z1578 27),Z5241,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6346 u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3252,(R Z7325 u16 16),Z3252,Z3252⟩⟩,⟨⟨Z989,Z4708,Z989,Z989⟩,⟨Z1853,Z5380,Z1853,Z1853⟩,⟨(R Z2650 u60 60),Z6801,(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3519,Z7429,Z3519,Z3519⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36500 ok36500)
