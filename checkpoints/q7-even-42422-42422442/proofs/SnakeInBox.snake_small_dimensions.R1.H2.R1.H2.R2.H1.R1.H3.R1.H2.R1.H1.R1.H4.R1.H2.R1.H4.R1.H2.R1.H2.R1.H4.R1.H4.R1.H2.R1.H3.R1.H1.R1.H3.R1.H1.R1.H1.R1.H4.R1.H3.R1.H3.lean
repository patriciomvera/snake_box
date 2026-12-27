import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s30132 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441021) (lf 57349) (lf 57349)) (node (lf 31338833158153) (lf 138552290541646) (lf 31338833158153) (lf 31338833158153)) (node (lf 8781650092566125297806) (lf 6125057699778824273932) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203907735783) (lf 8707718976887310499876) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 13490004101) (lf 954870336271843392) (lf 13490004101) (lf 13490004101)) (node (lf 16040386703) (lf 116011094310920) (lf 16040386703) (lf 16040386703)) (node (lf 1728711) (lf 765699907113009166) (lf 1728711) (lf 1728711)) (node (lf 1135043461982863588) (lf 134151828045866) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 97317584773263) (lf 9150666003643397701648) (lf 97317584773263) (lf 97317584773263)) (node (lf 16845889707) (lf 950367285326413872) (lf 16845889707) (lf 16845889707)) (node (lf 778319) (lf 9002812830075578630164) (lf 778319) (lf 778319)) (node (lf 9335178535360133824700) (lf 8781695115361749106744) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 2080612379) (lf 116558836432926) (lf 2080612379) (lf 2080612379)) (node (lf 15503843527) (lf 7231862342004387381256) (lf 15503843527) (lf 15503843527)) (node (lf 16577781927) (lf 936849888300892216) (lf 16577781927) (lf 16577781927)) (lf 3375425))) (node (node (node (lf 1089541) (lf 13087408144) (lf 1089541) (lf 1089541)) (node (lf 101716705222821) (lf 139654889193596) (lf 101716705222821) (lf 101716705222821)) (node (lf 15101206735) (lf 8707610877302113878028) (lf 15101206735) (lf 15101206735)) (node (lf 62129856913457) (lf 8560081975002093977638) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 13624500363) (lf 1144037461594194016) (lf 13624500363) (lf 13624500363)) (node (lf 62126769446953) (lf 116011094409236) (lf 62126769446953) (lf 62126769446953)) (node (lf 8120901705) (lf 846777894545326094) (lf 8120901705) (lf 8120901705)) (node (lf 13872496543863466164280) (lf 936852088397889584) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 7674638256168252850316) (lf 927833887449874460) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12953575583) (lf 14161477688) (lf 12953575583) (lf 12953575583)) (node (lf 1013431976446263456) (lf 8781695095570539806740) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3252619) (lf 15570796648) (lf 3252619) (lf 3252619))) (node (node (lf 88521357582479) (lf 8855337962174994251806) (lf 88521357582479) (lf 88521357582479)) (node (lf 128107668906181) (lf 7674638242969750470664) (lf 128107668906181) (lf 128107668906181)) (node (lf 136904835915977) (lf 15570567272) (lf 136904835915977) (lf 136904835915977)) (lf 3457359))) (node (node (node (lf 13221601413) (lf 131948912074780) (lf 13221601413) (lf 13221601413)) (node (lf 1342130965958639626) (lf 9298113881832055013440) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 696403) (lf 7674638245168773726220) (lf 696403) (lf 696403)) (node (lf 132507057856689) (lf 127554489745446) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 113809185431691) (lf 7379409277394614468624) (lf 113809185431691) (lf 113809185431691)) (node (lf 3825623077) (lf 129756533358700) (lf 3825623077) (lf 3825623077)) (node (lf 1007691) (lf 1062937482922655764) (lf 1007691) (lf 1007691)) (node (lf 2056315) (lf 134152230699056) (lf 2056315) (lf 2056315))) (node (node (lf 116558232961156) (lf 1116998268757737500) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115691323553) (lf 6051162634893771505672) (lf 106115691323553) (lf 106115691323553)) (node (lf 1990851) (lf 1098968479770247204) (lf 1990851) (lf 1990851)) (lf 3326223)) (node (node (lf 352291) (lf 7379562412976084877352) (lf 352291) (lf 352291)) (node (lf 14027415749) (lf 12617580552) (lf 14027415749) (lf 14027415749)) (node (lf 7449976939) (lf 7010528450110397169700) (lf 7449976939) (lf 7449976939)) (lf 3490145))) (node (node (node (lf 7305658333200028598407) (lf 13826023502) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11879669903) (lf 9150593983432754987092) (lf 11879669903) (lf 11879669903)) (node (lf 9003002018649834406036) (lf 936852085981970444) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8121131123) (lf 846777896424374314) (lf 8121131123) (lf 8121131123))) (node (node (lf 26939175854089) (lf 123154966773776) (lf 26939175854089) (lf 26939175854089)) (node (lf 12953526441) (lf 1044957720103157796) (lf 12953526441) (lf 12953526441)) (node (lf 2056347) (lf 8560054943508725055508) (lf 2056347) (lf 2056347)) (node (lf 14020088513050675347548) (lf 8781695112063214223410) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12416458901) (lf 1144030862041055260) (lf 12416458901) (lf 12416458901)) (node (lf 11953940565910847266882) (lf 8707529810309797806088) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 15638241445) (lf 1098971778305130538) (lf 15638241445) (lf 15638241445)) (lf 3522847)) (node (node (lf 15503532199) (lf 123158187999296) (lf 15503532199) (lf 15503532199)) (node (lf 990906280788394124) (lf 6789068428839538032652) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 139104396091627) (lf 8707664933691781955620) (lf 139104396091627) (lf 139104396091627)) (lf 3408241)))) (node (node (node (node (lf 1204357) (lf 3359103) (lf 1204357) (lf 1204357)) (node (lf 57728186064937) (lf 136353669906516) (lf 57728186064937) (lf 57728186064937)) (node (lf 53331750412361) (lf 6789140486433576091660) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114734831) (lf 114360215797796) (lf 17114734831) (lf 17114734831))) (node (node (lf 13490266249) (lf 1080969471201927232) (lf 13490266249) (lf 13490266249)) (node (lf 1071953479747289230) (lf 1004396184787566604) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 2023647) (lf 6125057700878335901710) (lf 2023647) (lf 2023647)) (node (lf 1135043461982748884) (lf 8707664940288851722288) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 97316510998665) (lf 10603446300) (lf 97316510998665) (lf 97316510998665)) (node (lf 1126004373065187498) (lf 1098994319367241776) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1827023) (lf 8707691946493453205524) (lf 1827023) (lf 1827023)) (node (lf 14093884496544902529118) (lf 134152767569976) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1269907) (lf 138549069316126) (lf 1269907) (lf 1269907)) (node (lf 1646665) (lf 6494001586253917896712) (lf 1646665) (lf 1646665)) (node (lf 66528037642313) (lf 12349341752) (lf 66528037642313) (lf 66528037642313)) (lf 3506497))) (node (node (node (lf 4630585349) (lf 1080971122617221136) (lf 4630585349) (lf 4630585349)) (node (lf 128105521160357) (lf 9150485886046581620800) (lf 128105521160357) (lf 128105521160357)) (node (lf 114912858284177) (lf 6789167508031340363788) (lf 114912858284177) (lf 114912858284177)) (node (lf 62129722499121) (lf 8560118003799113007142) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1140957195) (lf 1144052856904466556) (lf 1140957195) (lf 1140957195)) (node (lf 11879653521) (lf 1062965520469164052) (lf 11879653521) (lf 11879653521)) (node (lf 1777877) (lf 1062952875682791438) (lf 1777877) (lf 1777877)) (node (lf 136905775554793) (lf 8707718983484380266544) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10134659219) (lf 12885426204) (lf 10134659219) (lf 10134659219)) (node (lf 17114325151) (lf 129756533588076) (lf 17114325151) (lf 17114325151)) (node (lf 1892581) (lf 130851816718356) (lf 1892581) (lf 1892581)) (node (lf 3178761) (lf 16376103028) (lf 3178761) (lf 3178761))) (node (node (lf 8191210140627843072142) (lf 9298113863140357341214) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 128107668906121) (lf 7231925392399170682888) (lf 128107668906121) (lf 128107668906121)) (node (lf 136904835899561) (lf 6272640672762163413028) (lf 136904835899561) (lf 136904835899561)) (lf 3293521))) (node (node (node (lf 7231862348606289805445) (lf 13087522846) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3288686605) (lf 9150666030031676768320) (lf 3288686605) (lf 3288686605)) (node (lf 1728659) (lf 96766418878476) (lf 1728659) (lf 1728659)) (node (lf 1085498367919587504) (lf 6789194546121779052586) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10671497359) (lf 9297870661063897497616) (lf 10671497359) (lf 10671497359)) (node (lf 7852154917) (lf 1728672) (lf 7852154917) (lf 7852154917)) (node (lf 1810643) (lf 6493992585651732906004) (lf 1810643) (lf 1810643)) (node (lf 8523833459) (lf 9002839868166017318962) (lf 8523833459) (lf 8523833459))) (node (node (lf 1237139) (lf 1008916274136809500) (lf 1237139) (lf 1237139)) (node (lf 106115288670369) (lf 6789032397843495747592) (lf 106115288670369) (lf 106115288670369)) (node (lf 7315726437) (lf 801732003874881574) (lf 7315726437) (lf 7315726437)) (lf 3490065)) (node (node (lf 1466531) (lf 8855301938875533361192) (lf 1466531) (lf 1466531)) (node (lf 13624713357) (lf 129751499767816) (lf 13624713357) (lf 13624713357)) (node (lf 16846266603) (lf 93469494558756) (lf 16846266603) (lf 16846266603)) (lf 3228003))) (node (node (node (lf 9740205138888510980100) (lf 16107044899) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16040468647) (lf 9372081013107238862932) (lf 16040468647) (lf 16040468647)) (node (lf 974937) (lf 12617613324) (lf 974937) (lf 974937)) (node (lf 8121131109) (lf 936852087995236394) (lf 8121131109) (lf 8121131109))) (node (node (lf 44531361882121) (lf 139647641436176) (lf 44531361882121) (lf 44531361882121)) (node (lf 136352328261800) (lf 14161313828) (lf 136352328261800) (lf 136352328261800)) (node (lf 8389402717) (lf 6567833605142233874452) (lf 8389402717) (lf 8389402717)) (node (lf 1711436585663037532) (lf 134152364916786) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 14564139157) (lf 1117024657037197340) (lf 14564139157) (lf 14564139157)) (node (lf 14295834821) (lf 765699906710355976) (lf 14295834821) (lf 14295834821)) (node (lf 16443547845) (lf 103365905481776) (lf 16443547845) (lf 16443547845)) (lf 3309863)) (node (node (lf 31338833174565) (lf 139650862661696) (lf 31338833174565) (lf 31338833174565)) (node (lf 1062970472298741900) (lf 9002677717688710758412) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 16175177957) (lf 7674674287159932289060) (lf 16175177957) (lf 16175177957)) (lf 3252619)))) (node (node (node (node (lf 1204359) (lf 3473791) (lf 1204359) (lf 1204359)) (node (lf 101716168335525) (lf 136354475212896) (lf 101716168335525) (lf 101716168335525)) (node (lf 53331750412305) (lf 7674584201973245181964) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040911055) (lf 129753378816036) (lf 16040911055) (lf 16040911055))) (node (node (lf 2885787659) (lf 1144021520621748288) (lf 2885787659) (lf 2885787659)) (node (lf 1450033) (lf 1062972117002059788) (lf 1450033) (lf 1450033)) (node (lf 2023575) (lf 846767998940528654) (lf 2023575) (lf 2023575)) (node (lf 17114800375) (lf 846777896827027504) (lf 17114800375) (lf 17114800375))) (node (node (lf 114910844559501) (lf 954849988058529820) (lf 114910844559501) (lf 114910844559501)) (node (lf 1126004372394033306) (lf 1062965522482430002) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 12986944728738600517712) (lf 936852086518841364) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 115457101795695841518534718) (lf 1071964476071067716) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1279072873654468628) (lf 7822284265248361283614) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 57729796874249) (lf 6494019600652427411464) (lf 57729796874249) (lf 57729796874249)) (node (lf 108807751488355205487820872) (lf 129754989854828) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3195205))) (node (node (node (lf 4630683653) (lf 1335324) (lf 4630683653) (lf 4630683653)) (node (lf 128104984289417) (lf 8265069192104676802624) (lf 128104984289417) (lf 128104984289417)) (node (lf 14027399313) (lf 8560054939110678544396) (lf 14027399313) (lf 14027399313)) (node (lf 13577312605488242360368) (lf 936852087726800934) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 9731940491) (lf 900799095143366672) (lf 9731940491) (lf 9731940491)) (node (lf 16174686353) (lf 116009483894820) (lf 16174686353) (lf 16174686353)) (node (lf 16711885001) (lf 129751902421006) (lf 16711885001) (lf 16711885001)) (node (lf 136905641107641) (lf 107763951239216) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12013756563) (lf 15033171996) (lf 12013756563) (lf 12013756563)) (node (lf 175926223028280) (lf 15571083368) (lf 175926223028280) (lf 175926223028280)) (node (lf 1876131) (lf 792723705108496420) (lf 1876131) (lf 1876131)) (node (lf 3326217) (lf 130855843250256) (lf 3326217) (lf 3326217))) (node (node (lf 15100813471) (lf 105564391079976) (lf 15100813471) (lf 15100813471)) (node (lf 8560262138234951729288) (lf 846777894142672904) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789159081) (lf 7674593222366639472676) (lf 132506789159081) (lf 132506789159081)) (lf 3490133))) (node (node (node (lf 9597689991) (lf 1144021518340046878) (lf 9597689991) (lf 9597689991)) (node (lf 7315218445) (lf 9372062987713613070400) (lf 7315218445) (lf 7315218445)) (node (lf 102762089264516544363790356) (lf 8707664920497642422284) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1085497268139327664) (lf 8560081977201117233194) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10671480967) (lf 8264898028930557345808) (lf 10671480967) (lf 10671480967)) (node (lf 7852204053) (lf 1004396186398179364) (lf 7852204053) (lf 7852204053)) (node (lf 1827019) (lf 7674584206371291693076) (lf 1827019) (lf 1827019)) (node (lf 16980599019) (lf 104465550524466) (lf 16980599019) (lf 16980599019))) (node (node (lf 10671546503) (lf 954876376337989660) (lf 10671546503) (lf 10671546503)) (node (lf 869299194305052832) (lf 76974940848136) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 7852630117) (lf 1098969579281874982) (lf 7852630117) (lf 7852630117)) (lf 3440925)) (node (node (lf 92370051022980) (lf 8855364989270316662824) (lf 92370051022980) (lf 92370051022980)) (node (lf 15906611409) (lf 846754804666581004) (lf 15906611409) (lf 15906611409)) (node (lf 16040943819) (lf 7010555471708161441828) (lf 16040943819) (lf 16040943819)) (lf 3228009))) (node (node (node (lf 9740205152083120300036) (lf 16644333688) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 12819194023) (lf 9298276029010826690656) (lf 12819194023) (lf 12819194023)) (node (lf 581655) (lf 8707800028486463782924) (lf 581655) (lf 581655)) (node (lf 139104933028083) (lf 12617859114) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10035389073414974177288) (lf 8855301925681393827856) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 16845889725) (lf 1004399485335765034) (lf 16845889725) (lf 16845889725)) (node (lf 8389369885) (lf 8707655917696434176020) (lf 8389369885) (lf 8389369885)) (node (lf 139104664527069) (lf 1071960077756121144) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14564139145) (lf 7084306415907579953182) (lf 14564139145) (lf 14564139145)) (node (lf 15369674949) (lf 936836692550746120) (lf 15369674949) (lf 15369674949)) (node (lf 7047274535) (lf 1098975076840013872) (lf 7047274535) (lf 7047274535)) (lf 3309867)) (node (node (lf 26940786663433) (lf 131954818023496) (lf 26940786663433) (lf 26940786663433)) (node (lf 100948774286038799349235726) (lf 765699906978791436) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1957999) (lf 101166076067876) (lf 1957999) (lf 1957999)) (lf 3449251)))) (node (node (node (node (lf 1597579) (lf 139651063988259) (lf 1597579) (lf 1597579)) (node (lf 97318121824393) (lf 138554572243056) (lf 97318121824393) (lf 97318121824393)) (node (lf 62127843385361) (lf 90169349013516) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129856946281) (lf 846770199574429734) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11476770955) (lf 1135023667417153620) (lf 11476770955) (lf 11476770955)) (node (lf 4362477585) (lf 122608164126734) (lf 4362477585) (lf 4362477585)) (node (lf 5973385289) (lf 7674638246268285353998) (lf 5973385289) (lf 5973385289)) (node (lf 1144050661371822310) (lf 8781478938181588418608) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 114910844690577) (lf 1144001175226662940) (lf 114910844690577) (lf 114910844690577)) (node (lf 69823350956063) (lf 14966734898) (lf 69823350956063) (lf 69823350956063)) (node (lf 1013431976714764496) (lf 8707745989688981749780) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 1148553160883421374) (lf 1071971073140834384) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 10551960965571011592206) (lf 9298023791147809767454) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 128106595147973) (lf 8707628889501600137224) (lf 128106595147973) (lf 128106595147973)) (node (lf 108807751488355205487591464) (lf 1062957274937262148) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3424585))) (node (node (node (lf 11074084997) (lf 116559171977244) (lf 11074084997) (lf 11074084997)) (node (lf 8560118005452542083208) (lf 9371873836529263165504) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 123709085524113) (lf 6567833600744187363340) (lf 123709085524113) (lf 123709085524113)) (node (lf 132507192107185) (lf 12617826342) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 43432789811215) (lf 1116971880478375952) (lf 43432789811215) (lf 43432789811215)) (node (lf 132504104607889) (lf 122607493185586) (lf 132504104607889) (lf 132504104607889)) (node (lf 1007709) (lf 792721505279934484) (lf 1007709) (lf 1007709)) (node (lf 1121531563521802424) (lf 127555160834096) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 5704491029) (lf 17046683676) (lf 5704491029) (lf 5704491029)) (node (lf 106115691421881) (lf 16376389748) (lf 106115691421881) (lf 106115691421881)) (node (lf 1892515) (lf 936838893184614436) (lf 1892515) (lf 1892515)) (node (lf 3162383) (lf 134155988795496) (lf 3162383) (lf 3162383))) (node (node (lf 15101075617) (lf 131952670539816) (lf 15101075617) (lf 15101075617)) (node (lf 1695947) (lf 936852085713534984) (lf 1695947) (lf 1695947)) (node (lf 8855486620552901755048) (lf 6494019616045590200356) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3375457))) (node (node (node (lf 11208351879) (lf 12886237248) (lf 11208351879) (lf 11208351879)) (node (lf 7315169293) (lf 9371954905720602493000) (lf 7315169293) (lf 7315169293)) (node (lf 134705007206549) (lf 8707691942095406694412) (lf 134705007206549) (lf 134705007206549)) (node (lf 16443662515) (lf 7231925411090868355114) (lf 16443662515) (lf 16443662515))) (node (node (lf 1187857) (lf 105562780467216) (lf 1187857) (lf 1187857)) (node (lf 4362543145) (lf 1004403882979688484) (lf 4362543145) (lf 4362543145)) (node (lf 2056403) (lf 6494019607249497178132) (lf 2056403) (lf 2056403)) (node (lf 2089211) (lf 8560226096787239862322) (lf 2089211) (lf 2089211))) (node (node (lf 10805764233) (lf 1008922871206674460) (lf 10805764233) (lf 10805764233)) (node (lf 1614019) (lf 720657313366704136) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 103365502828586) (lf 6778560549) (lf 6778560549)) (lf 3359007)) (node (node (lf 1324080283297005574) (lf 9372080988917983051816) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 14832672909) (lf 6051198665889813790732) (lf 14832672909) (lf 14832672909)) (node (lf 1941613) (lf 96768029491236) (lf 1941613) (lf 1941613)) (lf 3162479))) (node (node (node (lf 13490004103) (lf 16913031292) (lf 13490004103) (lf 13490004103)) (node (lf 16040583339) (lf 1004392885984198664) (lf 16040583339) (lf 16040583339)) (node (lf 1827033) (lf 9003074034455920082956) (lf 1827033) (lf 1827033)) (node (lf 139104933028053) (lf 8707908131370195288106) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 79724190736521) (lf 9298059812248247402512) (lf 79724190736521) (lf 79724190736521)) (node (lf 12684976283) (lf 14966669354) (lf 12684976283) (lf 12684976283)) (node (lf 1810645) (lf 6789203541226405904404) (lf 1810645) (lf 1810645)) (node (lf 1139548161054703836) (lf 8707746009480191049784) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 972878684649324680) (lf 9371702681051725103134) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 5302198343) (lf 6125057697579801018376) (lf 5302198343) (lf 5302198343)) (node (lf 15638257863) (lf 1044932980823097394) (lf 15638257863) (lf 15638257863)) (lf 3309873)) (node (node (lf 57727112241161) (lf 116562057658446) (lf 57727112241161) (lf 57727112241161)) (node (lf 131405666967695) (lf 1044923083876270092) (lf 131405666967695) (lf 131405666967695)) (node (lf 13503584177088541573222) (lf 1062952877159186468) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 3219847))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3473789) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57728185999397) (lf 139651802185806) (lf 57728185999397) (lf 57728185999397)) (node (lf 8781650092566125265038) (lf 6272631652368769122316) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507192058063) (lf 104464611000356) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 11342585993) (lf 1008911880586788928) (lf 11342585993) (lf 11342585993)) (node (lf 16040583311) (lf 122608164077576) (lf 16040583311) (lf 16040583311)) (node (lf 2023635) (lf 792721504877281294) (lf 2023635) (lf 2023635)) (node (lf 1135043461982863572) (lf 6789203556619568693296) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 114909770817679) (lf 9298275985030361579536) (lf 114909770817679) (lf 114909770817679)) (node (lf 12013887643) (lf 950373882396278832) (lf 12013887643) (lf 12013887643)) (node (lf 1040479) (lf 97866467393556) (lf 1040479) (lf 1040479)) (node (lf 1139544861982818492) (lf 8781713129760258621496) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 10671579283) (lf 123155906297886) (lf 10671579283) (lf 10671579283)) (node (lf 13893165191) (lf 8560027915313891016712) (lf 13893165191) (lf 13893165191)) (node (lf 15503777959) (lf 1044936279357980728) (lf 15503777959) (lf 15503777959)) (lf 3408193))) (node (node (node (lf 872488965) (lf 864780748316999696) (lf 872488965) (lf 872488965)) (node (lf 97318121808009) (lf 7600959383852160712768) (lf 97318121808009) (lf 97318121808009)) (node (lf 16174948559) (lf 91268860657676) (lf 16174948559) (lf 16174948559)) (node (lf 62129856716849) (lf 8707655927592038826022) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7453250302387237781643) (lf 1144037463741677664) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 62126769446929) (lf 122608164175892) (lf 62126769446929) (lf 62126769446929)) (node (lf 15101272277) (lf 882808890587643918) (lf 15101272277) (lf 15101272277)) (node (lf 13872496543863466033208) (lf 1044938479454978096) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 7674638256168252850312) (lf 954855485616750620) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 17114341567) (lf 14966784056) (lf 17114341567) (lf 17114341567)) (node (lf 843877) (lf 8781713109969049321492) (lf 843877) (lf 843877)) (node (lf 3293443) (lf 1071986466303623276) (lf 3293443) (lf 3293443))) (node (node (lf 8191075032088930599054) (lf 9150485867354883948574) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 128106595131529) (lf 8560081958509419560968) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835915945) (lf 15839002732) (lf 136904835915945) (lf 136904835915945)) (lf 3490127))) (node (node (node (lf 11074183301) (lf 138551552344092) (lf 11074183301) (lf 11074183301)) (node (lf 1400971) (lf 9371900858127027437632) (lf 1400971) (lf 1400971)) (node (lf 1745107) (lf 8560081960708442816524) (lf 1745107) (lf 1745107)) (node (lf 132507057660081) (lf 129753513033766) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 87420906365063) (lf 7600770206279531741200) (lf 87420906365063) (lf 87420906365063)) (node (lf 3825623061) (lf 129757338665068) (lf 3825623061) (lf 3825623061)) (node (lf 614427) (lf 1098966279941685268) (lf 614427) (lf 614427)) (node (lf 8523849851) (lf 846777896961245234) (lf 8523849851) (lf 8523849851))) (node (node (lf 1237015) (lf 1144019866924613660) (lf 1237015) (lf 1237015)) (node (lf 106115557171377) (lf 6272523563778688778248) (lf 106115557171377) (lf 106115557171377)) (node (lf 1990819) (lf 11007164452) (lf 1990819) (lf 1990819)) (lf 3375377)) (node (node (lf 1351843) (lf 7600923341861002149928) (lf 1351843) (lf 1351843)) (node (lf 15906513099) (lf 107761266884616) (lf 15906513099) (lf 15906513099)) (node (lf 7315742763) (lf 8560054952304818077732) (lf 7315742763) (lf 7315742763)) (lf 3514795))) (node (node (node (lf 1122313) (lf 14228676692) (lf 1122313) (lf 1122313)) (node (lf 16040468651) (lf 9298167936022699835476) (lf 16040468651) (lf 16040468651)) (node (lf 9002984002601856041108) (lf 1044938477039058956) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7852679253) (lf 8707691958588081111082) (lf 7852679253) (lf 7852679253))) (node (node (lf 44531361898505) (lf 131951059927056) (lf 44531361898505) (lf 44531361898505)) (node (lf 136902151184553) (lf 1062965521542905892) (lf 136902151184553) (lf 136902151184553)) (node (lf 9224371956932425629850) (lf 8707628896098669903892) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1711436586065756268) (lf 8781713126461723738162) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14563942549) (lf 1080987063388209180) (lf 14563942549) (lf 14563942549)) (node (lf 11953940559313576148996) (lf 81372987424776) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16443613413) (lf 11409817642) (lf 16443613413) (lf 16443613413)) (lf 3162407)) (node (node (lf 1035920284480454790) (lf 131954281152576) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1062963874826322060) (lf 7231790286609372577804) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 16175177963) (lf 9002812838871671652388) (lf 16175177963) (lf 16175177963)) (lf 3457393)))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (node (lf 57727649128457) (lf 138552693194836) (lf 57727649128457) (lf 57727649128457)) (node (lf 62127843434569) (lf 846766899294666764) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175194319) (lf 8707908128071660404772) (lf 16175194319) (lf 16175194319))) (node (node (lf 7379454313395251101828) (lf 1080971125838446656) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1071961176731369614) (lf 1004399483322499084) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 1826967) (lf 846766899428884494) (lf 1826967) (lf 1826967)) (node (lf 2023543) (lf 8781451916583824146480) (lf 2023543) (lf 2023543))) (node (node (lf 114908697043081) (lf 864777994168942620) (lf 114908697043081) (lf 114908697043081)) (node (lf 1126004373065187482) (lf 14161412144) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 2089183) (lf 9002839851673342902292) (lf 2089183) (lf 2089183)) (node (lf 14093884496544902398014) (lf 12752224318) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1269899) (lf 139648580960286) (lf 1269899) (lf 1269899)) (node (lf 57729796874309) (lf 846767998537875464) (lf 57729796874309) (lf 57729796874309)) (node (lf 66528037642281) (lf 107764757299268) (lf 66528037642281) (lf 66528037642281)) (lf 3522881))) (node (node (node (lf 1409392645) (lf 1135014318145765392) (lf 1409392645) (lf 1409392645)) (node (lf 128104447385737) (lf 9298059838636526469184) (lf 128104447385737) (lf 128104447385737)) (node (lf 132505178595473) (lf 846770197829599244) (lf 132505178595473) (lf 132505178595473)) (node (lf 62129454063665) (lf 8707691956389057855526) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 15944059559941) (lf 711647907975233552) (lf 15944059559941) (lf 15944059559941)) (node (lf 16174686377) (lf 1062972117538930708) (lf 16174686377) (lf 16174686377)) (node (lf 15101272265) (lf 1071960074937548814) (lf 15101272265) (lf 15101272265)) (node (lf 136905775554745) (lf 7674728336952530599984) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10403094675) (lf 13422362652) (lf 10403094675) (lf 10403094675)) (node (lf 17114325151) (lf 129757338894444) (lf 17114325151) (lf 17114325151)) (node (lf 1925349) (lf 134150351650836) (lf 1925349) (lf 1925349)) (node (lf 3211529) (lf 129755526299716) (lf 3211529) (lf 3211529))) (node (node (lf 8191210140077751713934) (lf 9150666011339979096094) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8560262142083443769540) (lf 8560090965708674318344) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 128108474212521) (lf 6494001601647080685604) (lf 128108474212521) (lf 128108474212521)) (lf 3342673))) (node (node (node (lf 1006706695) (lf 927831144039825438) (lf 1006706695) (lf 1006706695)) (node (lf 7315267627) (lf 9298239982621621616704) (lf 7315267627) (lf 7315267627)) (node (lf 1744981) (lf 6789203536828359393292) (lf 1744981) (lf 1744981)) (node (lf 8892402629997261095088) (lf 846773498377797674) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 13892722831) (lf 9371657637358869921808) (lf 13892722831) (lf 13892722831)) (node (lf 7852154901) (lf 1826976) (lf 7852154901) (lf 7852154901)) (node (lf 1810635) (lf 6567779561946705330196) (lf 1810635) (lf 1810635)) (node (lf 8523833451) (lf 101167015591986) (lf 8523833451) (lf 8523833451))) (node (node (lf 1302679) (lf 1080973869248479260) (lf 1302679) (lf 1302679)) (node (lf 7121298999747529801888) (lf 846753704886501384) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7852597349) (lf 828753601639153702) (lf 7852597349) (lf 7852597349)) (lf 3522833)) (node (node (lf 1351717) (lf 9150449844055423057960) (lf 1351717) (lf 1351717)) (node (lf 15906463885) (lf 134149546344456) (lf 15906463885) (lf 15906463885)) (node (lf 15906726091) (lf 6567833613938326896676) (lf 15906726091) (lf 15906726091)) (lf 3309923))) (node (node (node (lf 79791760605864921497911300) (lf 16107462768) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12819243151) (lf 9150666047623862812768) (lf 12819243151) (lf 12819243151)) (node (lf 729111) (lf 8707718963693170966540) (lf 729111) (lf 729111)) (node (lf 8121131093) (lf 1044938479052324906) (lf 8121131093) (lf 8121131093))) (node (node (lf 44533509398541) (lf 7379562399781945344016) (lf 44533509398541) (lf 44533509398541)) (node (lf 12819341491) (lf 14966620196) (lf 12819341491) (lf 12819341491)) (node (lf 6510321693) (lf 6789194534027151147028) (lf 6510321693) (lf 6510321693)) (node (lf 139105067245805) (lf 882808893406216248) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12416458889) (lf 1144046255204073500) (lf 12416458889) (lf 12416458889)) (node (lf 13490495621) (lf 792721504474628104) (lf 13490495621) (lf 13490495621)) (node (lf 16443547813) (lf 936845490254381104) (lf 16443547813) (lf 16443547813)) (lf 3326247)) (node (node (lf 22542605918217) (lf 113263120072776) (lf 22542605918217) (lf 22542605918217)) (node (lf 1695823) (lf 81373255860236) (lf 1695823) (lf 1695823)) (node (lf 16980517101) (lf 8560118002699601379364) (lf 16980517101) (lf 16980517101)) (lf 3375481)))) (node (node (node (node (lf 1597575) (lf 3506559) (lf 1597575) (lf 1597575)) (node (lf 92919941079177) (lf 138553498501216) (lf 92919941079177) (lf 92919941079177)) (node (lf 62127843434513) (lf 8560027917512914272268) (lf 62127843434513) (lf 62127843434513)) (node (lf 17114718415) (lf 130852890460196) (lf 17114718415) (lf 17114718415))) (node (node (lf 2885804043) (lf 1008922871206674467) (lf 2885804043) (lf 2885804043)) (node (lf 4362477609) (lf 14161117196) (lf 4362477609) (lf 4362477609)) (node (lf 9076798002143725928598) (lf 846770197963816974) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16712130791) (lf 7231952435987167510576) (lf 16712130791) (lf 16712130791))) (node (node (lf 97317584773257) (lf 1008893184392282140) (lf 97317584773257) (lf 97317584773257)) (node (lf 16980123837) (lf 1062972119552196658) (lf 16980123837) (lf 16980123837)) (node (lf 1585320401457348696) (lf 1098981673104474132) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1148555360443678942) (lf 13154877508) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1279072873654468620) (lf 8265006123018195828766) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 99135754527527676485877828) (lf 6567806576947399835656) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 108807751488355205487820840) (lf 130854501482606) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3227973))) (node (node (node (lf 4630814725) (lf 1597468) (lf 4630814725) (lf 4630814725)) (node (lf 6789194545579406164104) (lf 8855365002464456196160) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 16175079633) (lf 8707628891700623392780) (lf 16175079633) (lf 16175079633)) (node (lf 13577312604388730732592) (lf 1044938478783889446) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 9731940485) (lf 927820693310242832) (lf 9731940485) (lf 9731940485)) (node (lf 106114751733905) (lf 122606553661476) (lf 106114751733905) (lf 106114751733905)) (node (lf 1777865) (lf 738678309751390228) (lf 1777865) (lf 1777865)) (node (lf 136904835801273) (lf 8560226095687728234544) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 7748434236364146507923) (lf 16107044892) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 175926223028272) (lf 1099008065611399276) (lf 175926223028272) (lf 175926223028272)) (node (lf 1925351) (lf 801730904363253796) (lf 1925351) (lf 1925351)) (node (lf 3178765) (lf 134154378182736) (lf 3178765) (lf 3178765))) (node (node (lf 123708011454623) (lf 109962437656616) (lf 123708011454623) (lf 123708011454623)) (node (lf 8560262142083443769480) (lf 8707691939896383438856) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136904835670185) (lf 8560036937906308562980) (lf 136904835670185) (lf 136904835670185)) (lf 3539285))) (node (node (node (lf 11208302727) (lf 11275624488) (lf 11208302727) (lf 11208302727)) (node (lf 3288637453) (lf 9372081002112122585152) (lf 3288637453) (lf 3288637453)) (node (lf 102762974726248130400632852) (lf 9002812825677532119052) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1990771) (lf 8707655929791062081578) (lf 1990771) (lf 1990771))) (node (node (lf 13892706439) (lf 8855193839290336739344) (lf 13892706439) (lf 13892706439)) (node (lf 7852040213) (lf 950356289404665892) (lf 7852040213) (lf 7852040213)) (node (lf 2056415) (lf 8707601874500905631764) (lf 2056415) (lf 2056415)) (node (lf 2072827) (lf 7674728338052042227762) (lf 2072827) (lf 2072827))) (node (node (lf 10805764245) (lf 1008919572671741980) (lf 10805764245) (lf 10805764245)) (node (lf 869299194036617376) (lf 720654014831771656) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 7315693637) (lf 792727003643379754) (lf 7315693637) (lf 7315693637)) (lf 3473693)) (node (node (lf 125355601207458) (lf 9150593959243499175976) (lf 125355601207458) (lf 125355601207458)) (node (lf 14832771213) (lf 7674485122781442850828) (lf 14832771213) (lf 14832771213)) (node (lf 16040943787) (lf 8560081973902582349860) (lf 16040943787) (lf 16040943787)) (lf 3309929))) (node (node (node (lf 9731907719) (lf 16644595832) (lf 9731907719) (lf 9731907719)) (node (lf 11476983951) (lf 9298276037806919712880) (lf 11476983951) (lf 11476983951)) (node (lf 974871) (lf 114358605185036) (lf 974871) (lf 974871)) (node (lf 136905641320661) (lf 8707718980185845383210) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10035389090457605750796) (lf 9150449830861283524624) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 12685041835) (lf 122608164356138) (lf 12685041835) (lf 12685041835)) (node (lf 15101305045) (lf 8781442893991406600212) (lf 15101305045) (lf 15101305045)) (node (lf 139104664527037) (lf 1098981675520393272) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 828750302433935496) (lf 7379454321087469649950) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 14295801989) (lf 1044923083607834632) (lf 14295801989) (lf 14295801989)) (node (lf 7449927719) (lf 11812470832) (lf 7449927719) (lf 7449927719)) (lf 3391789)) (node (node (lf 57727649128487) (lf 136352864600136) (lf 57727649128487) (lf 57727649128487)) (node (lf 100949364644900102929465358) (lf 792721504743063564) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69826572574799) (lf 882808892064038948) (lf 69826572574799) (lf 69826572574799)) (lf 3473785)))) (node (node (node (node (lf 1335443) (lf 734173610343907344) (lf 1335443) (lf 1335443)) (node (lf 128104984289447) (lf 139654083887216) (lf 128104984289447) (lf 128104984289447)) (node (lf 62128917192721) (lf 6272640659568023879692) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856946257) (lf 8707628905994274553894) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 13624254603) (lf 1144030866671910996) (lf 13624254603) (lf 13624254603)) (node (lf 7583834161) (lf 116009215361044) (lf 7583834161) (lf 7583834161)) (node (lf 8120901717) (lf 846774596010393614) (lf 8120901717) (lf 8120901717)) (node (lf 2039929) (lf 9002839867066505691184) (lf 2039929) (lf 2039929))) (node (node (lf 6493974569610265067656) (lf 11274616860) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1581247) (lf 116011094704184) (lf 1581247) (lf 1581247)) (node (lf 8302034753247350751392) (lf 9002947938064399990804) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 9408965512754617893054) (lf 13960183888) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10551960982613777399830) (lf 9371810767442782191646) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 128107132035271) (lf 6567833598545164107784) (lf 128107132035271) (lf 128107132035271)) (node (lf 108807751488355205353373736) (lf 13154648132) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3457353))) (node (node (node (lf 13221568645) (lf 116561319460892) (lf 13221568645) (lf 13221568645)) (node (lf 8560118009301034123400) (lf 8265096213702441074752) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 132505178546321) (lf 6789194529629104635916) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507192074417) (lf 107763280150566) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 9961593089371192508422) (lf 1143993478645252112) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1080969475564830864) (lf 122607895838776) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 761883) (lf 801728704534691860) (lf 761883) (lf 761883)) (node (lf 9187586568371679461560) (lf 9003074054247129382960) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 5704425477) (lf 954868679756480540) (lf 5704425477) (lf 5704425477)) (node (lf 106115691421873) (lf 5239505895649074839560) (lf 106115691421873) (lf 106115691421873)) (node (lf 1990891) (lf 1044925284241702948) (lf 1990891) (lf 1990891)) (node (lf 3211535) (lf 130857722298476) (lf 3211535) (lf 3211535))) (node (node (lf 1008911880453079184) (lf 136350717116456) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1925323) (lf 1044938476770623496) (lf 1925323) (lf 1925323)) (node (lf 9150634525732254580904) (lf 6567806592340562624548) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3408225))) (node (node (node (lf 13355835527) (lf 13087801408) (lf 13355835527) (lf 13355835527)) (node (lf 1351139265060618276) (lf 9372081006510169096264) (lf 1351139265060618276) (lf 1351139265060618276)) (node (lf 134704470204565) (lf 9002839847275296391180) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846315699) (lf 8560090984400371990570) (lf 16846315699) (lf 16846315699))) (node (node (lf 9346855575561) (lf 109960827043856) (lf 9346855575561) (lf 9346855575561)) (node (lf 8120705081) (lf 116011094540324) (lf 8120705081) (lf 8120705081)) (node (lf 1728667) (lf 6789167512429386874900) (lf 1728667) (lf 1728667)) (node (lf 2056435) (lf 9002947954557074407474) (lf 2056435) (lf 2056435))) (node (node (lf 12416458903) (lf 1080980466318344220) (lf 12416458903) (lf 12416458903)) (node (lf 1630403) (lf 6272559592575707807752) (lf 1630403) (lf 1630403)) (node (lf 15906709733) (lf 882798996190953514) (lf 15906709733) (lf 15906709733)) (lf 3408159)) (node (node (lf 10847144904496058220550) (lf 109964048269376) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15906414733) (lf 6272559594774731063308) (lf 15906414733) (lf 15906414733)) (node (lf 68727060930661) (lf 6789203550022498926628) (lf 68727060930661) (lf 68727060930661)) (lf 3244399))) (node (node (node (lf 110512261111943) (lf 17046986878) (lf 110512261111943) (lf 110512261111943)) (node (lf 16040419471) (lf 1004393985495842824) (lf 16040419471) (lf 16040419471)) (node (lf 1777863) (lf 129751768203276) (lf 1777863) (lf 1777863)) (node (lf 136905641205973) (lf 127554758180906) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 88520417992845) (lf 9298086833846011674640) (lf 88520417992845) (lf 88520417992845)) (node (lf 16845873323) (lf 950357389721616432) (lf 16845873323) (lf 16845873323)) (node (lf 16980353237) (lf 846774596413046804) (lf 16980353237) (lf 16980353237)) (node (lf 1139548161054703804) (lf 9002947957855609290808) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 972878685320429704) (lf 105563719991326) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 6912860231) (lf 6272631650169745866760) (lf 6912860231) (lf 6912860231)) (node (lf 15638257831) (lf 1062947379332612146) (lf 15638257831) (lf 15638257831)) (lf 3424565)) (node (node (lf 31339370061861) (lf 123159127523406) (lf 31339370061861) (lf 31339370061861)) (node (lf 131405532684431) (lf 1062937482385784844) (lf 131405532684431) (lf 131405532684431)) (node (lf 13503521126143666995278) (lf 1071960076413943844) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 3375485))))) (node (node (node (node (node (lf 1106053) (lf 3506557) (lf 1106053) (lf 1106053)) (node (lf 57727112224777) (lf 123159530176596) (lf 57727112224777) (lf 57727112224777)) (node (lf 8781650092016033906830) (lf 6493992581253686394892) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194343) (lf 107763145932836) (lf 16175194343) (lf 16175194343))) (node (node (lf 13490069641) (lf 1008913531800387648) (lf 13490069641) (lf 13490069641)) (node (lf 855780697633505422) (lf 14966390792) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 1728663) (lf 936836692953399310) (lf 1728663) (lf 1728663)) (node (lf 1117027414004498644) (lf 7231925414389403238448) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 114910844559503) (lf 9372080975723843518480) (lf 114910844559503) (lf 114910844559503)) (node (lf 16845791403) (lf 1044951123838697520) (lf 16845791403) (lf 16845791403)) (node (lf 778271) (lf 846777894947979284) (lf 778271) (lf 778271)) (node (lf 2089087) (lf 9003074058645175894072) (lf 2089087) (lf 2089087))) (node (node (lf 10671579275) (lf 131951999451166) (lf 10671579275) (lf 10671579275)) (node (lf 15503777927) (lf 8707601867903835865096) (lf 15503777927) (lf 15503777927)) (node (lf 1908841) (lf 1062950677867495480) (lf 1908841) (lf 1908841)) (lf 3440961))) (node (node (node (lf 1409359877) (lf 878307490117713936) (lf 1409359877) (lf 1409359877)) (node (lf 128104984289445) (lf 8265042170506912530496) (lf 128104984289445) (lf 128104984289445)) (node (lf 14027448465) (lf 6494019602851450667020) (lf 14027448465) (lf 14027448465)) (node (lf 62129722695761) (lf 96768163708966) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1155085) (lf 1144046257687216240) (lf 1155085) (lf 1155085)) (node (lf 11216124835161333628944) (lf 1004410478975811604) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 14564368585) (lf 936852086116188174) (lf 14564368585) (lf 14564368585)) (node (lf 13872496543862660726840) (lf 1062952877964492848) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 7674638256168252833928) (lf 1008898681950502940) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1564831) (lf 116012436914256) (lf 1564831) (lf 1564831)) (node (lf 876645) (lf 9003074038853966594068) (lf 876645) (lf 876645)) (node (lf 3326211) (lf 15839232108) (lf 3326211) (lf 3326211))) (node (node (lf 8191210140627843104918) (lf 8265069173412979130398) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 128107668971721) (lf 8707655911099364409352) (lf 128107668971721) (lf 128107668971721)) (node (lf 128108608430249) (lf 15973220462) (lf 128108608430249) (lf 128108608430249)) (lf 3539279))) (node (node (node (lf 13221666949) (lf 139651063988252) (lf 13221666949) (lf 13221666949)) (node (lf 1925291) (lf 8855446067257749012544) (lf 1925291) (lf 1925291)) (node (lf 1728707) (lf 8707655913298387664908) (lf 1728707) (lf 1728707)) (node (lf 132506789224625) (lf 134151559610406) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 9731956871) (lf 8855148803294062952464) (lf 9731956871) (lf 9731956871)) (node (lf 7852204083) (lf 134154579869812) (lf 7852204083) (lf 7852204083)) (node (lf 1007643) (lf 10738630676) (lf 1007643) (lf 1007643)) (node (lf 8389615731) (lf 7674674294856513683506) (lf 8389615731) (lf 8389615731))) (node (node (lf 2080563219) (lf 927851479636181020) (lf 2080563219) (lf 2080563219)) (node (lf 106115557171361) (lf 6493884492663606050824) (lf 106115557171361) (lf 106115557171361)) (node (lf 1597603) (lf 765703206855852070) (lf 1597603) (lf 1597603)) (lf 3408145)) (node (node (lf 1368227) (lf 7822284270745919422504) (lf 1368227) (lf 1368227)) (node (lf 14027415693) (lf 8560226073697495678984) (lf 14027415693) (lf 14027415693)) (node (lf 7449960491) (lf 8707628904894762926116) (lf 7449960491) (lf 7449960491)) (lf 3539297))) (node (node (node (lf 40134926016521) (lf 15033720928) (lf 40134926016521) (lf 40134926016521)) (node (lf 12819243175) (lf 9150666041026793046100) (lf 12819243175) (lf 12819243175)) (node (lf 9003002017000365523092) (lf 1062952875548573708) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727597867093) (lf 101166478721066) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 44533509398543) (lf 136349106503696) (lf 44533509398543) (lf 44533509398543)) (node (lf 16711688377) (lf 1062972118612672548) (lf 16711688377) (lf 16711688377)) (node (lf 1810525) (lf 9002776801278559600660) (lf 1810525) (lf 1810525)) (node (lf 1711436586065756252) (lf 9003074055346641010738) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 12416360585) (lf 1117015860944044060) (lf 12416360585) (lf 12416360585)) (node (lf 97926681115941660810297348) (lf 738678308946083848) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676933) (lf 801737501433020464) (lf 15906676933) (lf 15906676933)) (lf 3211559)) (node (node (lf 1384489) (lf 136352327729216) (lf 1384489) (lf 1384489)) (node (lf 1062970472298791052) (lf 8559955859918876213260) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 16980484331) (lf 97867541135396) (lf 16980484331) (lf 16980484331)) (lf 3482023)))) (node (node (node (node (lf 1597573) (lf 3408255) (lf 1597573) (lf 1597573)) (node (lf 57728185999369) (lf 139652204838996) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535523123217) (lf 7010501415318493364236) (lf 44535523123217) (lf 44535523123217)) (node (lf 17114718443) (lf 127554355527716) (lf 17114718443) (lf 17114718443))) (node (node (lf 1138699) (lf 1135014321366990912) (lf 1138699) (lf 1138699)) (node (lf 1071961176731336846) (lf 116011094343692) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 2023623) (lf 8560027918612425900046) (lf 2023623) (lf 2023623)) (node (lf 8523817079) (lf 9002812845468741419056) (lf 8523817079) (lf 8523817079))) (node (node (lf 97317584773261) (lf 900806791724777500) (lf 97317584773261) (lf 97317584773261)) (node (lf 1126004373065121946) (lf 14966718512) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 1826975) (lf 101165002326036) (lf 1826975) (lf 1826975)) (node (lf 14093884496544365527102) (lf 936856487249707076) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1279038238836817932) (lf 7379562407478526738462) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 44535120437257) (lf 8560036922513145774088) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129453998121) (lf 114361827065936) (lf 62129453998121) (lf 62129453998121)) (lf 3547567))) (node (node (node (lf 2483134469) (lf 1144021517400522768) (lf 2483134469) (lf 2483134469)) (node (lf 101716705222793) (lf 9371846814931498893376) (lf 101716705222793) (lf 101716705222793)) (node (lf 15101206729) (lf 7010528436916257636364) (lf 15101206729) (lf 15101206729)) (node (lf 13577312605488510992464) (lf 101166210285606) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1946296333) (lf 756683904920027152) (lf 1946296333) (lf 1946296333)) (node (lf 12953460881) (lf 14161182740) (lf 12953460881) (lf 12953460881)) (node (lf 16711950553) (lf 1098981672701820942) (lf 16711950553) (lf 16711950553)) (node (lf 136905775456441) (lf 8560172052492199690288) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12013707411) (lf 13825064988) (lf 12013707411) (lf 12013707411)) (node (lf 1581121) (lf 1728700) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 747687708834709540) (lf 1990885) (lf 1990885)) (node (lf 3227913) (lf 127557308317776) (lf 3227913) (lf 3227913))) (node (node (lf 10805829777) (lf 9298239963929923944478) (lf 10805829777) (lf 10805829777)) (node (lf 7969930299079227113608) (lf 8707664918298619166728) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136905372803273) (lf 6789149506826970382372) (lf 136905372803273) (lf 136905372803273)) (lf 3391829))) (node (node (node (lf 2617319431) (lf 1008913529518686238) (lf 2617319431) (lf 2617319431)) (node (lf 2885984269) (lf 9372026958916594040896) (lf 2885984269) (lf 2885984269)) (node (lf 64327135043605) (lf 7231925394598193938444) (lf 64327135043605) (lf 64327135043605)) (node (lf 1085498367919390896) (lf 7010555475006696325162) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10671480971) (lf 92368640737296) (lf 10671480971) (lf 10671480971)) (node (lf 3825508373) (lf 950350791846445092) (lf 3825508373) (lf 3825508373)) (node (lf 2056413) (lf 6789140490831622602772) (lf 2056413) (lf 2056413)) (node (lf 17114833147) (lf 1098981675117740082) (lf 17114833147) (lf 17114833147))) (node (node (lf 1237127) (lf 1117002666804314140) (lf 1237127) (lf 1237127)) (node (lf 869299194305118384) (lf 7231754255613330292744) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7047258181) (lf 103365234393126) (lf 7047258181) (lf 7047258181)) (lf 3375389)) (node (node (lf 335909) (lf 9298023796645367906344) (lf 335909) (lf 335909)) (node (lf 15906513093) (lf 720654015100207116) (lf 15906513093) (lf 15906513093)) (node (lf 15906726059) (lf 6789194542823244169252) (lf 15906726059) (lf 15906726059)) (lf 3178857))) (node (node (node (lf 9740205152082650513412) (lf 16107044931) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16040583345) (lf 9298240000213807661152) (lf 16040583345) (lf 16040583345)) (node (lf 778263) (lf 8707745985290935238668) (lf 778263) (lf 778263)) (node (lf 8389566549) (lf 1062952877561839658) (lf 8389566549) (lf 8389566549))) (node (node (lf 44533509398537) (lf 7600923328666862616592) (lf 44533509398537) (lf 44533509398537)) (node (lf 12819341483) (lf 1004399485067329574) (lf 12819341483) (lf 12819341483)) (node (lf 8389369941) (lf 7231916391796985692180) (lf 8389369941) (lf 8389369941)) (node (lf 139105067245757) (lf 936852088934760504) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14563942537) (lf 1135043453861691420) (lf 14563942537) (lf 14563942537)) (node (lf 125908377215173) (lf 828750301493657608) (lf 125908377215173) (lf 125908377215173)) (node (lf 15369543845) (lf 1044931881311469616) (lf 15369543845) (lf 15369543845)) (lf 3162411)) (node (node (lf 57727112241189) (lf 116561655005256) (lf 57727112241189) (lf 57727112241189)) (node (lf 61028331806735) (lf 738678309214519308) (lf 61028331806735) (lf 61028331806735)) (node (lf 16980484325) (lf 8707691955289546227748) (lf 16980484325) (lf 16980484325)) (lf 3408249)))) (node (node (node (node (lf 1204363) (lf 3539327) (lf 1204363) (lf 1204363)) (node (lf 128104447402149) (lf 139653010145376) (lf 128104447402149) (lf 128104447402149)) (node (lf 62128917192777) (lf 8707601870102859120652) (lf 62128917192777) (lf 62128917192777)) (node (lf 9372026984762366017742) (lf 134151425392676) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 9597722763) (lf 1008922871206674499) (lf 9597722763) (lf 9597722763)) (node (lf 3288670225) (lf 14966423564) (lf 3288670225) (lf 3288670225)) (node (lf 1777753) (lf 93468018163726) (lf 1777753) (lf 1777753)) (node (lf 17114783987) (lf 8560118009296671146032) (lf 17114783987) (lf 17114783987))) (node (node (lf 114909770817673) (lf 1080950779503951900) (lf 114909770817673) (lf 114909770817673)) (node (lf 16913006781) (lf 1099000916571226162) (lf 16913006781) (lf 16913006781)) (node (lf 1585320401457348688) (lf 12617678868) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1148555360443547838) (lf 1044949475376562256) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1279072873654419468) (lf 8855301933377975222302) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 99135754527523827993837576) (lf 6789167505832317108232) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 108807456308923179341512744) (lf 134153036365940) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3293509))) (node (node (node (lf 9463472261) (lf 105564055535644) (lf 9463472261) (lf 9463472261)) (node (lf 8560118009301034123428) (lf 9150512907644345892928) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15101206673) (lf 9002776796880513089548) (lf 15101206673) (lf 15101206673)) (node (lf 132507192107241) (lf 1071960076548161574) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 79174300680324) (lf 1008885487810871312) (lf 79174300680324) (lf 79174300680324)) (node (lf 132504104607913) (lf 122607358967856) (lf 132504104607913) (lf 132504104607913)) (node (lf 2040025) (lf 747685509006147604) (lf 2040025) (lf 2040025)) (node (lf 1121531563521933528) (lf 114361021104176) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1220629) (lf 16643981340) (lf 1220629) (lf 1220629)) (node (lf 1441187619047669808) (lf 15839518828) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1990887) (lf 828752502127525924) (lf 1990887) (lf 1990887)) (node (lf 3195149) (lf 129757942218856) (lf 3195149) (lf 3195149))) (node (node (lf 12953329809) (lf 116559507521576) (lf 12953329809) (lf 12953329809)) (node (lf 8560262142083443753096) (lf 101164197019656) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9150666052579048063176) (lf 8707610890496253411364) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3424599))) (node (node (node (lf 13355786375) (lf 864783498371137576) (lf 13355786375) (lf 13355786375)) (node (lf 7315267621) (lf 9150512912042392404040) (lf 7315267621) (lf 7315267621)) (node (lf 134704738771141) (lf 97865930522636) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577896691) (lf 9002803834970951778346) (lf 16577896691) (lf 16577896691))) (node (node (lf 13892837519) (lf 9297915697060171284496) (lf 13892837519) (lf 13892837519)) (node (lf 1387172460662915092) (lf 1004399484933111844) (lf 1387172460662915092) (lf 1387172460662915092)) (node (lf 1826971) (lf 9002749779680795328532) (lf 1826971) (lf 1826971)) (node (lf 17114816755) (lf 8560172053591711318066) (lf 17114816755) (lf 17114816755))) (node (node (lf 10134659209) (lf 1080977167783411740) (lf 10134659209) (lf 10134659209)) (node (lf 869298094524989600) (lf 6493893499862860808200) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 7315693605) (lf 801734202898137130) (lf 7315693605) (lf 7315693605)) (lf 3490077)) (node (node (lf 1026913085091496068) (lf 9371954888128416448552) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15906513037) (lf 78074720927756) (lf 15906513037) (lf 15906513037)) (node (lf 15772246187) (lf 8707655926492527198244) (lf 15772246187) (lf 15772246187)) (lf 3342697))) (node (node (node (lf 92918464454791) (lf 16912449571) (lf 92918464454791) (lf 92918464454791)) (node (lf 16040419495) (lf 1004384089891045384) (lf 16040419495) (lf 16040419495)) (node (lf 103367511432038938879508502) (lf 8707908114877520871436) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 139104664576213) (lf 8707746001783609655338) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10035389090457605750792) (lf 9298023783451228373008) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 12685041819) (lf 1062972119015325738) (lf 12685041819) (lf 12685041819)) (node (lf 1843421) (lf 9002803822876323872788) (lf 1843421) (lf 1843421)) (node (lf 139104664395965) (lf 12617973816) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 972865490509791368) (lf 8855193846986918133790) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 8412670170696942895236) (lf 1062937482117349384) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040927463) (lf 828760198708920370) (lf 16040927463) (lf 16040927463)) (lf 3178801)) (node (node (lf 31338833174537) (lf 138551887888456) (lf 31338833174537) (lf 31338833174537)) (node (lf 100949364644900102929432590) (lf 103364831576076) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826438324303) (lf 936852087592583204) (lf 69826438324303) (lf 69826438324303)) (lf 3506553)))) (node (node (node (node (lf 1597587) (lf 878288798419763216) (lf 1597587) (lf 1597587)) (node (lf 128105521160359) (lf 138555109113976) (lf 128105521160359) (lf 128105521160359)) (node (lf 12396716465226540187664) (lf 6494001588452941152268) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 62129856946225) (lf 6789194543922755797030) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10403045515) (lf 1080987068958376032) (lf 10403045515) (lf 10403045515)) (node (lf 7583703057) (lf 122606285127700) (lf 7583703057) (lf 7583703057)) (node (lf 6510288969) (lf 8560090969007209201678) (lf 6510288969) (lf 6510288969)) (node (lf 66528306077753) (lf 101166881374256) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 7674566190327676371080) (lf 864783491727163420) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12953575583) (lf 122608164470840) (lf 12953575583) (lf 12953575583)) (node (lf 1013431976714764448) (lf 114359142055956) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3162371) (lf 1062977068025610344) (lf 3162371) (lf 3162371))) (node (node (lf 10551960982613777399822) (lf 7600959365160463040542) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 128106595147913) (lf 846773496096096264) (lf 128106595147913) (lf 128106595147913)) (node (lf 136905372803303) (lf 1062977066146562152) (lf 136905372803303) (lf 136905372803303)) (lf 3359055))) (node (node (node (lf 10000375941) (lf 123158389325852) (lf 10000375941) (lf 10000375941)) (node (lf 8560118009301034107016) (lf 8855392024062220468288) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 132506252353681) (lf 846773496364531724) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507191877809) (lf 8560226090190170095654) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 87420906365067) (lf 86871082516496) (lf 87420906365067) (lf 87420906365067)) (node (lf 1466419) (lf 14161510560) (lf 1466419) (lf 1466419)) (node (lf 680011) (lf 828750302298963988) (lf 680011) (lf 680011)) (node (lf 1121531562716496056) (lf 129754184122416) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 14295408787) (lf 1008911876090232860) (lf 14295408787) (lf 14295408787)) (node (lf 106115691421857) (lf 5460866824533992112136) (lf 106115691421857) (lf 106115691421857)) (node (lf 1925315) (lf 1062939682751217700) (lf 1925315) (lf 1925315)) (node (lf 3244303) (lf 134156257230956) (lf 3244303) (lf 3244303))) (node (node (lf 303139) (lf 138549740404776) (lf 303139) (lf 303139)) (node (lf 1663115) (lf 1062952875280138248) (lf 1663115) (lf 1663115)) (node (lf 9150666052579047833768) (lf 6789167521225479897124) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3440993))) (node (node (node (lf 11208417415) (lf 13423108168) (lf 11208417415) (lf 11208417415)) (node (lf 11879669927) (lf 9371954909019137376334) (lf 11879669927) (lf 11879669927)) (node (lf 9003002018649834406084) (lf 101164465455116) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2007157) (lf 8707664936990316838954) (lf 2007157) (lf 2007157))) (node (node (lf 26939175854093) (lf 113259361976336) (lf 26939175854093) (lf 26939175854093)) (node (lf 8120639529) (lf 122608164306980) (lf 8120639529) (lf 8120639529)) (node (lf 2056395) (lf 846770198366470164) (lf 2056395) (lf 2056395)) (node (lf 2056427) (lf 114361155321906) (lf 2056427) (lf 2056427))) (node (node (lf 12416376969) (lf 1117009263874179100) (lf 12416376969) (lf 12416376969)) (node (lf 1663171) (lf 6493920521460625080328) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 1044928582776586282) (lf 16443580645) (lf 16443580645)) (lf 3473695)) (node (node (lf 10847144904496058220550) (lf 113262583201856) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15906611341) (lf 6493920523659648335884) (lf 15906611341) (lf 15906611341)) (node (lf 8389533805) (lf 846774597486788644) (lf 8389533805) (lf 8389533805)) (lf 3342703))) (node (node (node (lf 9731907717) (lf 17047249022) (lf 9731907717) (lf 9731907717)) (node (lf 12819161231) (lf 1004399483054063624) (lf 12819161231) (lf 12819161231)) (node (lf 2023641) (lf 134149814779916) (lf 2023641) (lf 2023641)) (node (lf 139104664461525) (lf 9003074050948594499626) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 97316511015053) (lf 9150593946049359642640) (lf 97316511015053) (lf 97316511015053)) (node (lf 12819259563) (lf 116011094638640) (lf 12819259563) (lf 12819259563)) (node (lf 2072797) (lf 7674647256766074994708) (lf 2072797) (lf 2072797)) (node (lf 1139548161054572732) (lf 114361557975096) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 972878685320413320) (lf 109961766567966) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 13893181639) (lf 6493992579054663139336) (lf 13893181639) (lf 13893181639)) (node (lf 16040911047) (lf 1098976176351641650) (lf 16040911047) (lf 16040911047)) (lf 3522869)) (node (node (lf 26940786647049) (lf 131955220676686) (lf 26940786647049) (lf 26940786647049)) (node (lf 8781650092566125297862) (lf 1098966279404814348) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203907735787) (lf 1098981674178215972) (lf 140203907735787) (lf 140203907735787)) (lf 3391869))))) (node (node (node (node (node (lf 1138821) (lf 3539325) (lf 1138821) (lf 1138821)) (node (lf 31339370061833) (lf 131955623329876) (lf 31339370061833) (lf 31339370061833)) (node (lf 1712209) (lf 6567779557548658819084) (lf 1712209) (lf 1712209)) (node (lf 140203907735759) (lf 8560226089090658467876) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 110512261177481) (lf 1080969474624847936) (lf 110512261177481) (lf 110512261177481)) (node (lf 1071961176731369638) (lf 1004392886252634124) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1827015) (lf 10738581518) (lf 1827015) (lf 1827015)) (node (lf 1135041812513980628) (lf 8560090987698906873904) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 88520417976457) (lf 756691601501437980) (lf 88520417976457) (lf 88520417976457)) (node (lf 855787295240175770) (lf 1044957720908464176) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1843423) (lf 7674674278363839266836) (lf 1843423) (lf 1843423)) (node (lf 69827243663423) (lf 129754720993336) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 1302683) (lf 136350046027806) (lf 1302683) (lf 1302683)) (node (lf 8486430125394151096454) (lf 90169080578056) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500738601) (lf 1098979474886524984) (lf 66527500738601) (lf 66527500738601)) (lf 3473729))) (node (node (node (lf 2483101701) (lf 1008913528579162128) (lf 2483101701) (lf 2483101701)) (node (lf 101716168319113) (lf 8855337980866691924032) (lf 101716168319113) (lf 101716168319113)) (node (lf 123709085573321) (lf 6567806579146423091212) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129722695729) (lf 846777896155938854) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 15944059559947) (lf 1144046259834699888) (lf 15944059559947) (lf 15944059559947)) (node (lf 12953460905) (lf 1044957719029415956) (lf 12953460905) (lf 12953460905)) (node (lf 16711885013) (lf 1044938477173276686) (lf 16711885013) (lf 16711885013)) (node (lf 13872496542763149099064) (lf 12617908272) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 3422724115) (lf 1080956277062172700) (lf 3422724115) (lf 3422724115)) (node (lf 2089151) (lf 122609506680912) (lf 2089151) (lf 2089151)) (node (lf 106994141370981130044981282) (lf 129752305074196) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3514795) (lf 15973449838) (lf 3514795) (lf 3514795))) (node (node (lf 8191210140627843104910) (lf 9150539910550412492830) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 128107132035209) (lf 96766150443016) (lf 128107132035209) (lf 128107132035209)) (node (lf 136905372803301) (lf 16375873652) (lf 136905372803301) (lf 136905372803301)) (lf 3244369))) (node (node (node (lf 13221798021) (lf 10940039198) (lf 13221798021) (lf 13221798021)) (node (lf 3288686629) (lf 9150593972437638709312) (lf 3288686629) (lf 3288686629)) (node (lf 1990867) (lf 9002803818478277361676) (lf 1990867) (lf 1990867)) (node (lf 1085498367919587536) (lf 6567833617236861780010) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 113809185431687) (lf 9150296708473952649232) (lf 113809185431687) (lf 113809185431687)) (node (lf 3422855189) (lf 134155385176180) (lf 3422855189) (lf 3422855189)) (node (lf 1827037) (lf 6272631656766815633428) (lf 1827037) (lf 1827037)) (node (lf 8389615723) (lf 8707691962986127622194) (lf 8389615723) (lf 8389615723))) (node (node (lf 2080563207) (lf 954873077803057180) (lf 2080563207) (lf 2080563207)) (node (lf 106115557105825) (lf 6567671468958578475016) (lf 106115557105825) (lf 106115557105825)) (node (lf 8929278100447367282850) (lf 792724804620124198) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3457297)) (node (node (lf 1400995) (lf 8265006128515753967656) (lf 1400995) (lf 1400995)) (node (lf 15906463941) (lf 114358336749576) (lf 15906463941) (lf 15906463941)) (node (lf 16040960235) (lf 9002776810074652622884) (lf 16040960235) (lf 16040960235)) (lf 3195235))) (node (node (node (lf 9740061023700435124228) (lf 15033983072) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11879637135) (lf 9298239993616737894484) (lf 11879637135) (lf 11879637135)) (node (lf 729159) (lf 1071960074803331084) (lf 729159) (lf 729159)) (node (lf 8389599349) (lf 882808892466692138) (lf 8389599349) (lf 8389599349))) (node (node (lf 26939175837705) (lf 138548129792016) (lf 26939175837705) (lf 26939175837705)) (node (lf 16711622825) (lf 1099000915631702052) (lf 16711622825) (lf 16711622825)) (node (lf 6510321749) (lf 93468420816916) (lf 6510321749) (lf 6510321749)) (node (lf 1711436586065690716) (lf 129754318340146) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 14563844233) (lf 1144037459110920220) (lf 14563844233) (lf 14563844233)) (node (lf 11953940565910645915652) (lf 747685508200841224) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906676901) (lf 828759099197292592) (lf 15906676901) (lf 15906676901)) (lf 3227943)) (node (node (lf 26940786663461) (lf 138551351017536) (lf 26940786663461) (lf 26940786663461)) (node (lf 1062970471896088716) (lf 8707529812508821061644) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 139104396091621) (lf 846777896021721124) (lf 139104396091621) (lf 139104396091621)) (lf 3506545)))) (node (node (node (node (lf 1138823) (lf 3441023) (lf 1138823) (lf 1138823)) (node (lf 97318121824421) (lf 131956428636256) (lf 97318121824421) (lf 97318121824421)) (node (lf 62128917192783) (lf 7231862344203410636812) (lf 62128917192783) (lf 62128917192783)) (node (lf 17114718439) (lf 9003074047650059616292) (lf 17114718439) (lf 17114718439))) (node (node (lf 1006739467) (lf 1144019869408149568) (lf 1006739467) (lf 1006739467)) (node (lf 1071961176328683662) (lf 122608164110348) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 1630359) (lf 90169483231246) (lf 1630359) (lf 1630359)) (node (lf 16712130803) (lf 97868346441776) (lf 16712130803) (lf 16712130803))) (node (node (lf 114909770817677) (lf 927828389891653660) (lf 114909770817677) (lf 114909770817677)) (node (lf 1126003272882405530) (lf 1004403883919212594) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 1843297) (lf 882808890990297108) (lf 1843297) (lf 1843297)) (node (lf 14093884494345342271550) (lf 1044942878306795588) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 10478164980977407000588) (lf 7600923336363444011038) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 57729259970569) (lf 91268592222216) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500509225) (lf 127555966599272) (lf 66527500509225) (lf 66527500509225)) (lf 3178821))) (node (node (node (lf 4630618117) (lf 286748) (lf 4630618117) (lf 4630618117)) (node (lf 128105521225897) (lf 7822347334334842257472) (lf 128105521225897) (lf 128105521225897)) (node (lf 16174948553) (lf 7231889365801174908940) (lf 16174948553) (lf 16174948553)) (node (lf 13577312605488510795824) (lf 882808892198256678) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 9887580933094851559428) (lf 9663905808) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 16174817457) (lf 14966489108) (lf 16174817457) (lf 16174817457)) (node (lf 1843417) (lf 12617629710) (lf 1843417) (lf 1843417)) (node (lf 136905641238713) (lf 8707746005082144538672) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12013723795) (lf 14227767324) (lf 12013723795) (lf 12013723795)) (node (lf 35738356228145) (lf 1827004) (lf 35738356228145) (lf 35738356228145)) (node (lf 1876163) (lf 765702107344224292) (lf 1876163) (lf 1876163)) (node (lf 3293449) (lf 129756331606096) (lf 3293449) (lf 3293449))) (node (node (lf 12953329823) (lf 9298275992726942973982) (lf 12953329823) (lf 12953329823)) (node (lf 8560226109437932765320) (lf 8781451894593591590920) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136905372803241) (lf 846768000416923684) (lf 136905372803241) (lf 136905372803241)) (lf 3424597))) (node (node (node (lf 2617368583) (lf 1144003926154002462) (lf 2617368583) (lf 2617368583)) (node (lf 7315218469) (lf 9298276011418640646208) (lf 7315218469) (lf 7315218469)) (node (lf 102762974726248130400632900) (lf 8560090967907697573900) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1085498367650955440) (lf 7231916403891613597738) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 13892706443) (lf 7084306408210998558736) (lf 13892706443) (lf 13892706443)) (node (lf 7852204069) (lf 1004393987374891044) (lf 7852204069) (lf 7852204069)) (node (lf 1810587) (lf 846766899831537684) (lf 1810587) (lf 1810587)) (node (lf 16980599027) (lf 12617924658) (lf 16980599027) (lf 16980599027))) (node (node (lf 10671546515) (lf 1144024264971190300) (lf 10671546515) (lf 10671546515)) (node (lf 869299194305118368) (lf 8707493781512778776584) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7047258149) (lf 1062940782262845478) (lf 7047258149) (lf 7047258149)) (lf 3391773)) (node (node (lf 6778331173) (lf 9371810772940340330536) (lf 6778331173) (lf 6778331173)) (node (lf 14027366541) (lf 6493893502061884063756) (lf 14027366541) (lf 14027366541)) (node (lf 16846282987) (lf 846773497975144484) (lf 16846282987) (lf 16846282987)) (lf 3211625))) (node (node (node (lf 9740205152083120300038) (lf 16107724912) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 16040468623) (lf 9372026976508780085344) (lf 16040468623) (lf 16040468623)) (node (lf 974919) (lf 107761535320076) (lf 974919) (lf 974919)) (node (lf 7852564565) (lf 1071960076816597034) (lf 7852564565) (lf 7852564565))) (node (node (lf 10035244958226898321416) (lf 8265006115321614434320) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 12819341467) (lf 1044957720237375526) (lf 12819341467) (lf 12819341467)) (node (lf 6241820701) (lf 8560081965106489327636) (lf 6241820701) (lf 6241820701)) (node (lf 139105067180221) (lf 1044938479991849016) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14564139169) (lf 92369580261406) (lf 14564139169) (lf 14564139169)) (node (lf 117111478853765) (lf 103364831543304) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449944167) (lf 1062946279820984368) (lf 7449944167) (lf 7449944167)) (lf 3195179)) (node (node (lf 31339370061863) (lf 123158724870216) (lf 31339370061863) (lf 31339370061863)) (node (lf 100949364644900102929465414) (lf 747685508469276684) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1135039063399416036) (lf 9002839860469435924516) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3424633)))) (node (node (node (node (lf 1335435) (lf 1597475) (lf 1335435) (lf 1335435)) (node (lf 101716705222823) (lf 136355548954736) (lf 101716705222823) (lf 101716705222823)) (node (lf 53331750363153) (lf 9002749775282748817420) (lf 53331750363153) (lf 53331750363153)) (node (lf 1974385) (lf 6494019617145101828134) (lf 1974385) (lf 1974385))) (node (node (lf 10403029131) (lf 1008922877850550356) (lf 10403029131) (lf 10403029131)) (node (lf 7583703081) (lf 116011094360078) (lf 7583703081) (lf 7583703081)) (node (lf 6510288981) (lf 846773496498749454) (lf 6510288981) (lf 6510288981)) (node (lf 17114783975) (lf 8707691961886615994416) (lf 17114783975) (lf 17114783975))) (node (node (lf 114910844559497) (lf 1116979577059786780) (lf 114910844559497) (lf 114910844559497)) (node (lf 1564735) (lf 14161428530) (lf 1564735) (lf 1564735)) (node (lf 1585320401457315920) (lf 104463537258516) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 1148555359906676926) (lf 1062963873886077008) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1302559) (lf 9150449838557864919070) (lf 1302559) (lf 1302559)) (node (lf 99135754527527676485877768) (lf 846770197561163784) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 108807751456828358694338600) (lf 1540256) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3342661))) (node (node (node (lf 10000343173) (lf 107215269134364) (lf 10000343173) (lf 10000343173)) (node (lf 8560081976655523119240) (lf 9298086860234290741312) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 16174948497) (lf 93467883945996) (lf 16174948497) (lf 16174948497)) (node (lf 132507192107217) (lf 1098981674312433702) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1171471) (lf 1080943082922541072) (lf 1171471) (lf 1171471)) (node (lf 132503030800529) (lf 116010423418930) (lf 132503030800529) (lf 132503030800529)) (node (lf 761931) (lf 765699907515662356) (lf 761931) (lf 761931)) (node (lf 1121531563521933496) (lf 8707908134668730171440) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 5704425491) (lf 16912449564) (lf 5704425491) (lf 5704425491)) (node (lf 175926222979120) (lf 16376291444) (lf 175926222979120) (lf 175926222979120)) (node (lf 1892547) (lf 103365100175396) (lf 1892547) (lf 1892547)) (node (lf 3244301) (lf 130857453863016) (lf 3244301) (lf 3244301))) (node (node (lf 15100813457) (lf 123156577386536) (lf 15100813457) (lf 15100813457)) (node (lf 1663051) (lf 882808890184990728) (lf 1663051) (lf 1663051)) (node (lf 9150666052579048063144) (lf 91270471270436) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3318163))) (node (node (node (lf 10134610055) (lf 954855490918711336) (lf 10134610055) (lf 10134610055)) (node (lf 7315267597) (lf 9371873840927309676616) (lf 7315267597) (lf 7315267597)) (node (lf 134704738771093) (lf 846777894411108364) (lf 134704738771093) (lf 134704738771093)) (node (lf 16846332147) (lf 96768432144426) (lf 16846332147) (lf 16846332147))) (node (node (lf 7600770206283894702214) (lf 9371702673355143708688) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1515577) (lf 1004400584444756004) (lf 1515577) (lf 1515577)) (node (lf 1728715) (lf 90169885884436) (lf 1728715) (lf 1728715)) (node (lf 17114816747) (lf 8707746006181656166450) (lf 17114816747) (lf 17114816747))) (node (node (lf 12416376981) (lf 1117005965339246620) (lf 12416376981) (lf 12416376981)) (node (lf 565315) (lf 846754804398145544) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 828755800662409258) (lf 7852564549) (lf 7852564549)) (lf 3522845)) (node (node (lf 125355399856260) (lf 9298275998224501112872) (lf 125355399856260) (lf 125355399856260)) (node (lf 15906611397) (lf 720657313635139596) (lf 15906611397) (lf 15906611397)) (node (lf 9224444023324234301610) (lf 9002803831672416895012) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3195245))) (node (node (node (lf 11342520455) (lf 16912769148) (lf 11342520455) (lf 11342520455)) (node (lf 12819193999) (lf 950349690455752712) (lf 12819193999) (lf 12819193999)) (node (lf 1777875) (lf 127552744914956) (lf 1777875) (lf 1777875)) (node (lf 139104933028069) (lf 107763548586026) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10035389090457605734408) (lf 9371810759746200797200) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 16845873331) (lf 14161362986) (lf 16845873331) (lf 16845873331)) (node (lf 16980386013) (lf 96766955749396) (lf 16980386013) (lf 16980386013)) (node (lf 139104127525053) (lf 104465953177656) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 972878685320429716) (lf 9150341752166807830558) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 1630279) (lf 1098966279136378888) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 936846589766008882) (lf 16577798375) (lf 16577798375)) (lf 3244337)) (node (node (lf 57728185999399) (lf 139651399532616) (lf 57728185999399) (lf 57728185999399)) (node (lf 100949364644899552838074382) (lf 882793497290637324) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 69826438291535) (lf 1044938478649671716) (lf 69826438291535) (lf 69826438291535)) (lf 3187075)))) (node (node (node (node (lf 7158066364012550996100) (lf 10939924496) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128104447402121) (lf 139654620758136) (lf 128104447402121) (lf 128104447402121)) (node (lf 14027448521) (lf 846767998806310924) (lf 14027448521) (lf 14027448521)) (node (lf 62129856913489) (lf 846773498109362214) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 11476787339) (lf 1135030264486920288) (lf 11476787339) (lf 11476787339)) (node (lf 35737416572945) (lf 950356288330924052) (lf 35737416572945) (lf 35737416572945)) (node (lf 8120967257) (lf 8707664921597154050062) (lf 8120967257) (lf 8120967257)) (node (lf 13872496543863466164312) (lf 882808892869345328) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 7674638247921714299016) (lf 900812289282998300) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 17114341567) (lf 1099000916973879352) (lf 17114341567) (lf 17114341567)) (node (lf 1013431976714698912) (lf 8707908119275567382548) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3195139) (lf 1071984267280367720) (lf 3195139) (lf 3195139))) (node (node (lf 10551960982613777367054) (lf 8265042151815214858270) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 128107132035269) (lf 7231916385199915925512) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789404841) (lf 1099005863165591656) (lf 132506789404841) (lf 132506789404841)) (lf 3440975))) (node (node (node (lf 11074117765) (lf 131948911812636) (lf 11074117765) (lf 11074117765)) (node (lf 1400875) (lf 9150539929242110165056) (lf 1400875) (lf 1400875)) (node (lf 8855446076609906933904) (lf 7231916387398939181068) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 132507057856721) (lf 114360350015526) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 9731956875) (lf 7084261372214724771856) (lf 9731956875) (lf 9731956875)) (node (lf 133052920774802) (lf 14966816928) (lf 133052920774802) (lf 133052920774802)) (node (lf 1007699) (lf 1044923084413141012) (lf 1007699) (lf 1007699)) (node (lf 1121530463204868280) (lf 130853695766576) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 14295408773) (lf 1080969471201902620) (lf 14295408773) (lf 14295408773)) (node (lf 106115691389105) (lf 720652915320127496) (lf 106115691389105) (lf 106115691389105)) (node (lf 1925283) (lf 1071946882005975076) (lf 1925283) (lf 1925283)) (node (lf 3293455) (lf 134156391448686) (lf 3293455) (lf 3293455))) (node (node (lf 319523) (lf 139649252048936) (lf 319523) (lf 319523)) (node (lf 13893197963) (lf 1071960074534895624) (lf 13893197963) (lf 13893197963)) (node (lf 9150666052578913616040) (lf 846770199440212004) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3473761))) (node (node (node (lf 13356032135) (lf 13423370312) (lf 13356032135) (lf 13356032135)) (node (lf 12819243179) (lf 9372081009808703979598) (lf 12819243179) (lf 12819243179)) (node (lf 8117540287063797563540) (lf 882808890453426188) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 68727597867123) (lf 97867943788586) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 44531361898509) (lf 116557896908816) (lf 44531361898509) (lf 44531361898509)) (node (lf 66524816023593) (lf 950373881590972452) (lf 66524816023593) (lf 66524816023593)) (node (lf 1663131) (lf 7231889370199221420052) (lf 1663131) (lf 1663131)) (node (lf 2072701) (lf 8707908135768241799218) (lf 2072701) (lf 2072701))) (node (node (lf 10805747849) (lf 1135023662652096540) (lf 10805747849) (lf 10805747849)) (node (lf 1613893) (lf 846758102933078024) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 1062942981286101034) (lf 15638241477) (lf 15638241477)) (lf 3490079)) (node (node (lf 11342766215) (lf 116561118134336) (lf 11342766215) (lf 11342766215)) (node (lf 1062970472298791108) (lf 6567707499954620760076) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 13429788193594314408036) (lf 7674647265562168016932) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3375473))) (node (node (node (lf 11342520453) (lf 927847087293972544) (lf 11342520453) (lf 11342520453)) (node (lf 16040583335) (lf 1004400582565707784) (lf 16040583335) (lf 16040583335)) (node (lf 1777815) (lf 738678309348737038) (lf 1777815) (lf 1777815)) (node (lf 9298276040563618513108) (lf 129753781469226) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 114908697059469) (lf 9298167898639304491024) (lf 114908697059469) (lf 114908697059469)) (node (lf 12819194011) (lf 122608164405296) (lf 12819194011) (lf 12819194011)) (node (lf 794719) (lf 8707664924895688933396) (lf 794719) (lf 794719)) (node (lf 1139548160517701820) (lf 8707908139066776682552) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1269787) (lf 113260301500446) (lf 1269787) (lf 1269787)) (node (lf 13490512007) (lf 846766899026231304) (lf 13490512007) (lf 13490512007)) (node (lf 16040911015) (lf 11946688562) (lf 16040911015) (lf 16040911015)) (lf 3350935)) (node (node (lf 57727649128485) (lf 136353267253326) (lf 57727649128485) (lf 57727649128485)) (node (lf 8191291231262545068174) (lf 10738565132) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175194347) (lf 12617809956) (lf 16175194347) (lf 16175194347)) (lf 3416479))))))
set_option maxRecDepth 524288 in
private def p30132 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20123d6c6c30d1a110424d86650f59426633386e486130c240cd50778a1641da84bc4cd099e0c2a84ac5890c613f160cd8fc50669424e09a8190a12312a481d502b816e40aa7b1c0851ec541b6283906c8f5b114c3d687b10ffe1f0c3f6880d100a1a7c38486190dc1423e2cd87eca11b01f4039801ea1170ae41aa50898cd61a8a843c68d1fd1421627f849f09d23f5a841c60d21031a5434b8546a0ff402c19a4461895211823c5c78d0f1541f640887a18fca1e8283dc5eb086e0f9283cc4c3032541de3668714a0eb0a8c19b50738cce1a8a838c31f06260d42837c49f09d6144a803c70b200e144a836c43d0a3d3d3628683291e9941ae25090698b121a92833c44709c541962bd85b8a0c7303c00f506189ea10cc28c505f8b4e41742a3504b8626412a82ec5e10da21be27f2c56103a53ef60c88fbd1fc9416e0c88fbd1011415e2869056a0b3127420b8510a0af0c747a6505589f6118280fc0cb1eb51d663c0878910161f0c3ac87c1203e066a7d4c4431f511d863c68760a0a713d421a851aa0a3138437e504f8d261a3c2a3504d8ffe1ff4373504b8da61bf2824c7810f12202c3e187590f82066c25d85129f8f3f1c0cd50478a1a0c947a650458a1a410e1928fbaa02340443ac50418dae1b542a3503f8ab616e281ec50b0db20ca438d503b888613e423050398886118281bc36908b940d621283b907c140ce27484ff0f021ee43fd83330a2a18a437350318ab617ba817c0a5032540b60c9902b814a046a814c44308b9409e3e187c0a04b0c5c1994fd58b4e3f52811c759101640863c083328d7f15d42ad86bea03f11ac289501d9d9e37fc68a82c102c23bd280dc6730cf64066306860f0a8d405e3048712a02b1b043724fdb88823f6a300c55d0d0d17f62fe86010a8d404e25a81769ff7140c7fd501190161ee27f2c5031fc93fee28987b910163f963ac88091fc93fd62818ff49fcf13c47f341858a0e3fea05ec185017a068a807cf41201b0cc4805c7c10f861e22804c31b069d401e3dc900590162022801c5ad0ca1400636984fd0bd61bfa7ffc1391fd93ff612285469fcf0c647f34ffb894e13cc28e4ff98e162024405878106613fde18c85051feb13a47e18fe90ffa11a43ff87bb0a253f762838fdc9fe70df41d94ff18ffe1ff27f7c8010f5e114a3d1c6e50f463d023d7c7f10f5d3fb62778feb8882125c2298f611e813fa628186c31f861c2c3fe87ff10193f9e28186c31f861ff43ff875b101a3f960cd84730e153f8e19387149fc31b643488fdf8a160c7c38a4fdd895a3f327edc4530f5e1fc43a881909fb315d43894fd78dca144c3d1c7a30ff93f56348850b0b3a151c36b85fd0e251746221867b0ba2151a7e9c65d0dc93f4633886770a8d3f3e3ff874e9f9b13dc28e4fcb8d463f263e087c30fe93f1e1988fc58eb2202c3c04fc38d861b927e0c1911f7f1d647dec80b0e993eee0a58f4c9ee3141c7b84fb9894e1ae23b1c4f906d2117a2c1c06b0ec61fdc39445818b0616042494fb79f46196400e854680bf07142c1805e9f6b15a422d86889f67156c2db4fb18aba16da7d7c0fd01693eb6320855b0af6086c2db4fab8ad21a027d4c4f308c13e9e25885b30d750d9e1ab83669f4b0f242714fa38392196415f47958f6e1e527d0c3cb07ba138a7cfc6f306293e761bf801e9f370d5c2268364970307245c04f99894a124a7cbc55d0b713e56022845b02811afe31a85b880bf017c0f146b78d6e11f435f47d18fd21f427c9c5c70bdd3e460c58189003d3e3e18d83068e6b1fe439a4f8d89fa1bf238ec71d00051c7e38f80029f17159c2f74f899efa0a922abc3570aae11341b34f878386010c0eb470387ae0f1c27146fb8df613343814f8580b6124a7c1c05f09253e062ba85b69eff070c01f81d08ecf1fdc3b147218e421d9a1fdc35b00b60fec2be83868b9717242e584e29efb1d8c3fb87749ef719643404f79838619642b581d700120afa7bbc7650edf1fe43b7476d86b2011c2b6837487d31fdc3b643e387d2132c1f14f758e6e1e4e3f487929ee7070c023856d03a91f2639087c90a4d3dc627984a30a353cfe37785ee83b7070402781da9357202c3ac49a18aca1be24bbc9771e710ed602683b492ef3cf430c8f3e92eb08ec11985610b6925ce34686a50fe70cd43f787f10f0916fe2df89731346162c4d0479b8fe61f943cd44398a0e12ac21c851a8b7f16fc4bb858912e916fe2c6858f135516f62df85290b793dbe28384430946124a7b6c1f303ce2e0a7b5c507095a14727b4c50708420ee41ff44038a12100a1d0c09901690e661d0839909253d9e36e86db0a8d0ed62b881dc875f0ed423d83ae8ba317442e784e29ecb12cc0bc4f63896605ea7b0c7bb0b371ffc3d645998b36148c2cc4f5f89d6063c2888f5d8e9e1e8e3ff87ba8e4f1c9c3d1446d88e611b43854f5b8a120df41dc841f07fd100e1be84029eb31b6438b4f578a0e10b427a85188ebf09ec18643098e161d7c3e1881282fb1754271417382fa11fc0b94307861213841834f558ade17142fd4f538aba16d27a8c2db06613d3e2f285ed0a8d3d360c381a49e97123423e8f4981120ec27a3c61f0c363c727a2c17502ee3d0e04182e89e8313fc24b84e70a25303e04b809b09c52e0609682be969b2e04016802716992e0660780231701) (ReplayFast.packedGroup 6 0x17cc384846f07e945ae307860d1fa145a61af865d2051454e25284fb0bd610bc3b1836922a5459e2468404a2cb0fbc83e8708a2c713741f351558d861a348aa51618656457e36c8714a2bb1e843ae515b8da2138a8acc6c30e11455e23986a2a2ab17cc384515387be0f8c1de9151807a02d2853d0bf0cd6429a8a7cf4f229b0eec1ef514b89821c228a4c4c50e151f9625187e4a28f1a343845145860a138a8a1c18703554506346870aa1db1974876513f86fa0ffa89ec6d10df944ee1de83e0a2730de41f851378ac617ba89ac3bb09c544ce2568518a263032c200512f8196048a896c60b080144ae37784e2a25313ac28981810f7226ac0cc51279f7e0662889c087096216cc889512588a2166c3dd85108e4f0fbc31687270fcd448e0a7801ea2431b0c385511fa1861b9288ec32b222d1ffe3ff83b0a20f0ee41fe468986f20fd2341c6890a5a1a0a86bc4c307e141be2888f61088141660a78132a0930c5c0d54feb8d9a1c5a391c7230a4d3cfe3e38f3f1ebe0d7c32e84649f6f011c2b681d69edb3f242294f5f8b121a9a79fc7990f8e16241c9846f0d491ffe24686ba8ff31aec1af858507251fde1e184e28fe317cc1f74037806e00ec22f405580aa124a3f7c37120511fa609a84628fcb13cc28c46e18cba176437045d18ce617423eec4a9220d1f6627790d68f4713a43d144ff89fe41223acc4ff0eb11f5e27f8f5e8fab139c7f547c383923eda3c6c4ff20b1145e27f906e8a0b172479f450183e23db21dac1f907690676282819c83b306fc0ec445389fe145a120c1c104810d8e1ab836286cb0d5c1b2436186ae0d821f8c50107e111062208452889f1104227451589fe1452385c5030e1506662828198833f14140cf470d8a061c32384c5030e111c46281871087ef14041fb43f58a020fd21f7c50107dd0fce28083f28efb1e343be47498f861d223aac7c30ea91cb63f4872c8e4b1fe4392471f8ff21c7a3c8c7f90f211f2e3fc87d68e8f1f943a344758fe211d23e3c7f10fdd1dee3f8877a8ee71ffc3b9477f8efe1f723dbc77f0fa91eae3bf87aa8f2f1dfc3cb47a98f6e1ea239fc7b70e7d1cbe3db872e8e3b1fdc38e47b58fee1f6239cc7f70e71149e3e585268e4b1f1c29344758f6a11d2001c7250005446e2b881dd837e07720cdc5050335144627f8510825f196409782bea06f129427c9036a233052c0d2470f8a061c3a1b6c4fb06d93f662858fd8a0a7141c8294fbb8a1a3eea7e6c50b1f99155e01885569eb3142c7ac41d78386075a1bac35906e904ce224813283a7070c0e941d5838607520e8c1c303a1078e0e281e28a3f141c28f451d8a0e147228dc5070a351466283851888cb110c232445f8886117a231c44308c50ffe28483fe8a43141c290438786b60e1a200c50908010ff628483fc880b1424202471b8a161c6a389c50b0e251c5e2858716857f072415f41a98a1a06a20d1c50d0345069628681a4834f14340d347158a161c5238cc50b0e3144162559104a22f1b348554f5789563d5a88ac14902e9417e35c86b721621a3c82f41ab8a1a06aa889c37d08520eca888c0bd003d443e29a85b6a1eb13a4361868d21e90db6221867d06d93f6634b8fd8a21b14241be8492a2170b441698de6a21307e46d7510782ee05ec09e908c817b143405e4fef8cda3fba882c50709ea10b428d50fb8cda43ea7f7c44109e23fba3d8c7b1100941862839060a20706040c851018d223f8a87fc6c309e21b927ebc4ff1fad3fbe37281391fdd3f8e28586d91fc543f61d783ad0aba15e42db50fb89e2435a7a6c14b1e99144e27f8512a1eb127c87a50f98a0e06c47dd50f78d1a1b0c278866721eb1a8c3f687fd8ffe1ff437250f38fda1a7a7f2c1c31fc943b609a90388da31b4436785468f331fc43cc47578f1a1d5a867c6cd219d202e36690ec9013202c28188090e1543c62838fcca1db142c30490eca02f1a347e486a49ff7142c34890169fb713bc24c8fda86133fec2358469061143be0a5850d099e03240d150ed86561c5a875c50d099e0cac0d250e98166007a228c44108a1439e28684f7095e06c428e50e5829606b42868317019206a27e2c5051f89438e23986a4a1c33f3c3c150df8b8e420221cc1b7087141562539054a1bb1af42bc8492a1b71a4435c50d98272064286bc1391fb51c8e00187b70e45434636990d088c3110c27d8460a1ab0c6419850d3856210ec09150d1864e42e23a7c7bb0ffe1d3c0c950cf862e42e2866c2e902e5432e2478174a1933f3c3a247b18f861ec2863c5bd1b411d2e3c6874a8f3b202c3ce50c5806a02d2821c5070362410a85cc50b2171430e26284b9032143061658190a0ab110c82a50bf8882126c09c866b09de114a81bc443206d1d8e2218762a17b010405a50bb89fe41bc8058f50a173182438b47e38fca1f8a85bc47f09221ae285ac4fd216717ac37c50b18d26167435a50af89261ad42d68386a0ff13f437c445d89fe41fa1b6c36d08b942b63c28336a157142c3488714a0ab19e482a50a989fa1bfa3e0c7c10f861e2419b507fa0fe41ba7e3c5051f8d0c262818308a14f423c3514ff98a063fe2852c6c32147199c84250a18772138a84fc6750a8d3f2e24f8f410cd63f2a803c4ff09d21b0c80347ad89da1eb284ec13909de19ac7ed4d938be6364a84dc7550f86)) (q (ReplayFast.packedGroup 6 0x33466688d071bd20b1c7624cd199a233f41668dde99a30b041618cd0a51f33146a182cd1b1149f668e8e09059a3bf28bbc4a709f619e481446038c060e041fe515b89f20ee421185e906e20f7a1d1c4fd22b500ee1d1855f00760dd23ffc4b10ffd0276095809d003d3a9624e84529027103c2f988130e1211a4237851122ee0fba409c81110261e8481383ef08ce1442736c4a900fa04fc0ba494b987a373c12c8ea4814f13f436683130a1639b44a5835d20ee120c27180a724fa0c0c767527d8d9a0c4c736894b20ee1bf429e852f0d2e1f0c1834e6d838e0c4c0e4830692970c4c366928f1cd9247e4a5858b123d249e4938589123d2e265c481ff03e6082c5bc4b89a4fa08140f68b88a53f4a7c753527da4fa2df294fcdff04a631a2631cdf718c6094c751528f89fa17b437f5083a51e37fa838cdf5049a3182736d0770d9a420a615ce6d20e230ac1278c0aa0e309448384e6d98ca37e41268e6ca53b094478b529b8c6a3eca94cc039252f159c0ea506f892e41ba94ac74b0f894a4e0d781a4a403125c90040a7857a029a948c4210a314a3e634928d849a39c2945c1b921e147d62b581d28efb19ac3be5123a3ea16da84bcdf518c2094c750507184b236fa053c31320ee11f43668717222e0c1c84b81c72246029c1ac826308be41c40b0834c832b171c2b3819503ad4a266079150a50f3a3c74e82c505860b047608cf7243637624d0c4fb0cfa2684814477da17e04e43d9877d05a9383e6e38e0f0496375a942cc171c1e095c6eb5283859234aa940cdd91832095c708527f8582350a93ec1f91b553b2611181d09bc73a3c6f282551dcd34066808de31d12091c6f04de38496093c6e54dbb802a0502680ce5d1c8e09546dd4cf9981e494405a4ccb99f234046f182d11995340616782cd1a0133e67648cf905a6376a93dd27b180e091c61c527b849a09246e55279984e391c1298dbaa4ef159c0e95275807a05020cac00b001a42020c6c18d09760652939c5770d3149c624f85128bcf13ec2f3867d0df149be1f984b70a2149b638b87190d2e4102935c65d206d49a60218464a4cf010c023845ea4cb0da49125263862e17c47ac5069885e17ac3284f6d893e10547b69068a4c3128c279851ca4bf13041f7525d8cb2496e2b18680a4b31334267830ca4af10ec92ac5b10765494e21f8763894a1d8a928c03d0082117a03ac075018a046a927c55b046d493605f80c5003d492e82092498e2a420e8418716a48f3ad40738c729fbf1b647ef524589ba0f7a0d3c187034d490e23f848f0761490621883ae8e770d8c3c8873a818f0e0c06383fea47f09546e05225810e489291ec27b0355053e0c1814f034948ee33687d4a4731ef428952378876049282cc18320b10c7618e81a6800702ac00152358b2a01ac919c72f0fa5429e24d90a6a13b126c84e52318da60c2a8e7c189057d448e83b86cd0d2a1bf48e786fe82a3054489147f186f21fc2914c4f5245148be3368a1ca45b0c6c1a841a9864206a2903c4f5240d48ae3e386a4a45310d428f5227988e093472a52258b6210ec1d7521fa43e489c9128e4aa44f091c1298c2aa44b093461e521f9b9e487c6df5223848e09547365221849e3a9290fc2491815487612382531869486e02192198ad6075a90bc4b90a250e6e1d2839b092548562bc85770925484e2738440a423184420051f58aba47d2907cf291d9e0b246ff520d8ace075a905c68d11d11ec63d88fc2a4131a3450652078866147a902c38f1b352f365e68b5301ce320a901c41b0a29440e2759102a3db13ac8f685169ec33d8485f5201a02247728ffc4fd0bd60f7a8fec4ef23da3d028fdc6650dc9437e21b811e814f1b34189831f21be412a001c0a706c61e5c00151f9807e02d28fbc09f003d47d62ad86faa3e7035420251f18d863fba8f7c5cd1f1547b63dd8fcf220547ae1ae84e2a3d3199484251e780c60eba8f2c6090e31478e3048f5880cb019407a51e1855e477e18d834ca3bb139c28851db8c0e0ff28ecc5752081475e2b391d5807e075a8e9c68d0d4547462d285ab0a8d437e37f856320ee437c38b51cf8ac61a128e6c5c70a8d149e293879506c545be05c916f07e5472e2d986bca39302e40cc51c783aa15ec00281e2a38b07f474e51c39d62113467b51c18b5e1ada8ddc7130e2a17c418b91bb07e946fe2f986c3200a45b438680b7062e06a28dec18103350e1e1c38492a353423c34f44758f8e1e6423a86a5072e050c16b91a8a3771e943b0819ca2e745cc0cc4f698706034c7b451b98aba3d4c8dbc5350d0146d61de83e6a367440c7aecf5d0a2546c68138512a35f195c34051ad829a022a8d5c095016946a6031817a86fb0df41fe4f4f9e9e469e36886f8a34b01dc0a68174a23f3f3c7f8911ea34711f42488174a34317ac21b8650a33f12d41739199233b12440bb519b808215a41ba5199896a16bc17386bca32f16bc17386b6a32b0dd42b283e4a32706ac066c0cd01a2007a896c423077244b28c8c38b071e2f1a8c7c1df00c146368088510a317020c0b951898d9a461e3488712a30b0fd40708630a30711ec2478178a30316a42a3517f877210128bec143033145ee25a82e702f145e6248817aa2ef1e843df5175829605ea8b9c47107e145c62f983f507e611c48b7c4c3033145b6802879d0d86) (ReplayFast.packedGroup 6 0x108428d53a5844e3dfa9d1cf9109c54e862a385e3273f0eec12285d6a7371a0c26e84cd235e0dc49cd539d89ba133481b8369235e4e6e2b183dea733130425b9098a72f13a4289539589ea4a9a9c9c6e3066e189c350515788d6455a317c29b0c5d4df69be8fc6a15b4e4415190aca45711cc9154fab88be3eac81c537d8f0a11ac9be53918b1212843e3839308de41aa9c7c13502e94e361508336a71710f42905387893619ac9c353898d06369a9c3c1810fb11fce1748f62866b0c6419a437f829a0dfa19ac68d066a11ac3f9537b816e4dea9c2c39500c605ca68bced11a2e0b1c70153838cce19ac53153818e421cda213c4ab084e14623f9c7f30d454dfe7b384e2a6fb1f1c8ab537b8522046a8f1c32723c53ea62518fa89f3b0d6c7ce53799fe21b8a8b4c74301e91a9e39a872a87271f1c3cc86a722d20e4a9bbc5b10c954dd61238dfea6e7156c2da5371863228529b7c3b5009a160a9b6c293066d4dae33e9038a6d3021c1d953678a624d962a18680a36f14a48db53638a5e15043404a678cce19ac53353618b02078a34cc5370a821a64493535f8a5e14dc2da523784463c0a891c085246d3f667ec9122a6bb010c0ea535b874e16f2897c429225d4d66021920ca6af16f46c14f998caa1a04294869886ff0dfc7cc533b8b123cb228ec31f267614729aac52b0a761a029a9c0b907e14b3634689be9e0715ac9664eff9d2e3bfc3108f02a6a311e4271534f8ac61594232534d8cba41ba9a5c2b906a54d262b581d487070e0c20253479e120d146d35345863e3d629a1c1cd1bfd4d061238d428bfb17f48f2533f8d1a286a99ec86b10de007a99dc47d22bd4ce601b81749fe712ac2138ff292e70c6419a846b12e54cde14c8336a66b0c647e384c51ff10cd63468319066a3f143c084c510114cce4d59005033a13148a053318b12278a997c6670cd62902493c35b088a124a48fc91f0b1e249a996c50b088613ec3668c0ea22b12a409e9114a65709a4132871a9c1f383c9958255048e39f2995cebb049e3952994cc47089a2f72727ce4f04ae092473a4e4f9d5e09447275327829204ca8cec47d23394c960a68060a31f03141bf918ea64749dc0e9856b0df1432e23d90caa6430dfc030531f80a200d40455089896605d40bb808905d120ee24d9088907320e441d801e80e320cc418801e80df01bc00080708d431a8423486a6a63b211c424801ea637053403c8174834f0c940d3513f885244fa98cc6cd0e2a492423e89a0a62f1a5415f531588f6146a981c6a70f360e4a03ac2a900e93d7e24e8f5e8f4719b43d152f785c64bda962c117258941be273906ea5470b449515221848e48827f3c1811fcd15a6285930288b715a422d529b8aea4a6a948c4f525214a4e0a592929d9300e47645313895a436a3d6c5030f59449624b84e7224941060a59040a303128c8c0528b895e4a2a899c4f722650db6252836ca623126c98451fd827247f2184c6c306320c22987d02303394c360dc9260a08306bc82b45fd8d2e1a5482085fd0e2d3e662218f98a61710241bc83eea61343ec2628feea60f061c28686d309fa138a982c1ad029605ec05e908ca60711141ad84b50d22124a053c323014d4c06156812486ab0ab41aa52ff8912138a97ec4a309e640a2975c4ad25c713d428e4d0b88624baa66ac3590a8214bc254868120512e366658d0b058233525c4c22303a914065c492e30a0236cc0fe8b8ca0e341c473452fb8e164be6239819aa5ef0ad42d7823aa5eb003400c80b523ff10dc8ff42ff85fe138a979c2c125e34bbc73182551c914bbe123824f1d2d4bb636986fea3ff0d641ae91fea5d70d641ad808509660eb2974c42b23b54b9e1ac835d09fa17ac1f352e5987631641258c28a3b70d741ad91daa5c72e245d18dd303d63882970c4e70e9e477296fc225259d4b76253845ea5b70b948095201a402066a96cccbb059232ca1dfc0c1077e0ffa8c0c4f308bd116e22d83748dd3168c8c045cf8aea173c2a346e38dc612e4374462f8bba18ba7e6c4af1f994b5e13a8234a0231454808819ca5a30dd41ef4af395fe4b4457952d58c0a17fc2a352c784fe08ea1dac1bf0769134e26a84d3258e0c2a969c10b01694b461238adc96572cac57f825515b94a5e01f9296a59f1584966c03f03a92bd63e08f4095872bac57c824716192ad65598ac304aa2ad2548caf51512093c5484af5849a096457a4ae5950e2b441288ae4a5972be41268a94a5932bac54a825316192a3e5478add04a62bfa53ec561045600e40ea421f843e29f2963c25f061d4b16118864505753d5632082ba95db15fc0f14acf8af6078a53ec57b14f7014c0f14a7994f22bb453e81eb15a929e653d81e703e229e253dca7b03fa2b3a577c3ed1ea92b869628ae1159e07fc5774ae183e6079c57052c595aa2c1c0f68aeca587013495852c18a0e143408981baa57f01340ee52bd8c424aee2b78594a573013c95852b7809e077295ac76703b14ace2ba85090a16171c31a8614a56315cc0ee511b809e446a0c7c18109d6063a957c51508a612dc23383f0a3bb125c8ee52ad8a0e14340dd52ab83ba1654954c7b70ed54a9e257851ca54b12d435e52a3859a37f27bac02f06c63dd405752a180d63b163cb87309bd312bc6efc1b720a5341e1bc840907e10d2e15681b50695))) (q (q (ReplayFast.packedGroup 6 0x12140a6906287030e042494f619ec23d028d2c58f05ba1a928c7c4eb236545e623e91788d3f1a9434f914f85a20642897c0a50319438e03a89daa1a70a0411d502f87124f827e2c65d23a53d7e27e8431010e40dc1b48675075e16948a791d09ab30ee406349b3845e40ba22ec40914650e5e03a892886db093c6ac407588ba26cc871845d06da3d7c4d98083024a142c3668fcd05b60e5c4338865225e110c27d84a9222a0aa47e29141026a04fc8698075018a0294091818d080e4e443a851418952469422f8373003d3d7e22e89b31ebe438e6f4808303020b6c8718fc70662050c2398789204e145c8978a1509524e3c86750e383020c649b884eb0a2e47b49c387b90f761f1409a8a0d13563f3c3c584a926f5433e7fc93e3066140b60968f6d808605027afc9b3055226cc22e81251f9a020c7af8a0f23da4e1c09a8a0709f612a488a932d234a117c1b9933c9ebf049416d90cf08ba06041b684a1024a40ac2c291a0872f3db43458589030212842758517082a3db43dc87bb0f7a1efc871847308de26ac7e787990fc60c5c0cc83970e3602dc03185f1205a18c222ecde912620b6c22e836d0942049449985891eda10543fa846f0f7a1f1c8a08f5f0cd624ba8a0c4a109f612a41c9445b808a116a836c29b06650e161c280609e7f105425084fb1e7d1fd620a845288bb0b6c092906d1262049486893cd08ba24e23f5c7eb22821fd2891c56d06e93df67be81d8a18f1dfc3b549b3a24626cc1b690c70b1226e2863c36d07121a6c8639123a246049483689b3136d448e89181811366049427585170f721eec3e28fcf0f1643444df8319266602dc21b8193066602949dd51239366246a871c7b90f7a26ac3e390e3033540ae8158330a12746c43c4502b9f8e48ac3c249b385be1a6c1748d888faf010c0e8445da73a0cc21b6cde9024a1b4c4d9845d21260db43eb912f10ca219c0428125088613ec88a803715960aa4815801f1f8b02fc607811a86db24c41b6912e93ab1e0c19b436d83021a6c04290cd026a0b6c092836d09f600dc0ea937105d227547b18b6d1a6a050c0fe8fc493ab4fcc4ea509388ba26cc09287d721260aa4815912f10ce21948915093936611743eb8125212644be9c38a04a1271b4c1b69093136d448e04284fb222a00dc869d32d003d40ae042918e8faf24c422ec9b3225e4fd428b902b0f721eec3e289ab1f9e1e2c86985170f7226ac8158181093e12cc042845d033a066c14880b70286048c08d8175080e029409a87d6a1a70c6486980491435434e0c084b3010a434c1589123016e02940cc818f02864e3a9fad3cd12724e747a853cd863224e29cec49f27f544be4d9912f273a40ae042902aa73b145c3e2878b0f763f3c3dc89ab09d64eac0c084b3010a4dee0ba814326f544be16d912f1b114cb699693cca25f26cc09290d10d3644bc1744037896604fc01b512f893e0214154912f126624b4207845326574e743e25093810a1a6c0f282df05d22db47b18173092204fc0ea8d3503d607f46a5932b1acd26ce4d989eea01b424c81c49b3a7ea020c9fb892b13ee26cc18c82df20194fee3c08789228340148139140a7ef4fd404181251256145c3e2878b13660b7c86893f6a7eb4fd49fd500da01a145a9fdc92b13ee0c6485d53f98d1a3f2a9fac12521a24fd40b982d71256145c3e2878b27ef01244f853f5826a47b4495518f829a463a9f9cf510d1a3fe49f1c7831f9e430a815c2d7205647b29cec78b00914e262f584370c9941b627b906ca6cb06047e3533183e24b0a8dcc1c9038e0c1a816c291205940be05b8122824b4ec409289e6a05704d40b941258d360494332844b271104969d889df27621a6c092902b13b64ec434d86671b4e46e49988da0a05710c49b241259bd24ec44f093b10d3610dc9b293e313b612842788181272e40ac3dd82e91f9e020c15b902f02494e163cc87c709421a8434f82d708de4e129b2c763027e40dc920939d0aba4d929e8c0c71f214e7625484f908861d8c1b48085273a04f41d684871f3a303c1de93d0a7e319749f2903aa7df127c9cb93ed8f763f3c88153eb80b2078a9f4d115003d45f62b28563205140ae0c093b1093e4e5c3dc87bb0f7a26ac7e787c722fa12a404182b7231605ec09a8143031e40ac0cc53e5826a440a8bec4f103021a6c17493e9010a3d8c8be93e4a7d3199c4d893b313b545f605b917c8f4b1e943b08198a7cf15942f75369891a11f42d89368a7cb10ec817811ca7c74ec449453e18d3616f46d093df8b12163c4e453dd85ba26da9edc5330bdd4f5e04193d6a7670b749d953d9856204929ebc2b702494f5629f85eea7a71764972825104ae39229e8c43106d20f82028c051003d4f3e21b8124a1c30ccc87081929eef3ddc1205141a42e45029e6c0bf023546568ca83e0a79712dc0c953c9886a3dc29e3c65d20754df69be8330a78b0dc42325379a6f21eea9c5c4af27154f0e3c58332a78313d4219851aa77f0a4c14c829b11a54ef614c8332a7770a4409053b9815a064a9dbc4c10dc90dbe2ee86e280930a6c19b403786de00dc92892670091408e811819aa76b127c9cb537b8326066419b80a526f54ece2c786a0a4830da40429240a7630cb49d7c3151b2d4eb624084e2a75704d48f6531589ea108498a9106a7530a8c05c930ea74f) (ReplayFast.packedGroup 6 0x42fc09c87b322971d5c0c6494b9296452a3afc1870db21d7c81e54158eae201c7e154139d9a37f41608ef2a82348e458b48098d860c640c09023066611cc404540f893e114aa06c79d200a0fcaa05c4a909f23eaa8d9c6930d1e151c7e891b2a78b17342e4830ca73b12d435c4deb8d0e4b7434047e79a621f9c69e4ccd9b9a37ac0f98dac98cb33341658dee92974e744a5825318c94e7612c82551879452e6fc939d12951f9e12b8bec8b0316041c341258f3a26ac09244678fbe1f9c3ce90270a2a114c25b846707dd3fce27d86cd0df11e966958f09059a3852388c443088e1a1a237c5b301123fca1f9c3f507e611bc8a543f788224fdc3dc93c50f49067e0cf819d08e211cc26184c507ee41f438854098eca1e441b1540780461524a02c38f06c5500e06c90a1144a1064522540185ca4a929ffc4fb0cf2412a982c18326094ff62348fe8870713ac28940d381a60e0a9fdc42f0b5a17ac32353f78f3a26ac3cd4065853e019208ec75d023a1e8423383f48f4b145422984b70f494fd62748514a7e710448aed0d70f7245723f7c67b094e1fba800c313200142e619190b8a427125c9095067892e419a9b4c43b26d14c7e07c931ea63712cc98d4475894211d2857d0b1215d4616209918499f3110c67c430989d20c222e8c5d1206d4f9e9f383e0a7db0c8c85c8609055e479436b864d0bd242029f1c64f079a1922308c611220d4f861dd85d6a7bf19e481b53d98cb21a1a9ebc3190be61c3a9d6c327222d4d4e18c8a0ca2bb02e420893ad08a612ec25b8467033a45749a947a588d61e929e2c4bb0a291e9605c87a507e54f0e3099216a7774f0c3e253b38b4e1aea752c4171d494eb6208851521ae1ee290bc3270e311ff63fe8782901320243c0470f93564014386870f098a4be227fc56b0d0d11b618c87810f1213fc8029027242e11b29cec25718154e3e34986bca70b19b41b7537f8f7214529bdc5611f0d4d5e0f0823a8b43168435e532d8b9a17ba380d21b26b21c02992c5630d0d49be9218ea6a4cb48649e281d699331b0c3734bd397a6039c64c524384aa37fa91cc449088e0afa915c48107fd028e12180a29ebf3d6c137841e87070ee41c1445d9ebe11745134f5f882a3d7a8f5c4a7207546ce2d386b6a1af1e744d580b9033e067423890d6a36314241dc8423275a441a3f5c49f0fd546a6259924302f1463e05b8d06a2e711148f5517182be08ea8b7c41b08a5456e47591418822288a850d0a111d6106c51350fd87ce0f8c1dc843ea1c7372470882511831433620b840911d9428620b841511e1423e2748fc2a113111c342507b81961094200c3b9080141ce333866b1415419e273844ea05f0ee49d684049f9317743734f5d8bba3c9279fc41b082227f271ec1df2649381e16d90728c07018c0bc4395888614241dc84230c060e52668c5092141222e3ce89ab098a13048b9488386e6117a43fc0b922e120de1b188358f221f3a3cdc0b922de11c41fa474f8c26107e1dc841f06f90e5e1939248872b456c9bf436b8a8e3d9c8334125817245ca08ec75d13561e843dc926e8183043c086865080eb1a6c09280751bd213f41b583890182018c041811d110a220c4e3858f05ba0e5c1ca815502ca24f43a780830fba0ef44459356872b37a44e382dd0b1e24f41ca874f94760efe33590bf211e1a821cacde9138e163c27e84a92076117c32e835f072a0de451883b9111640ba1cbc0831bd2271c16e858f1106221403180b1021603e449e908d039a1df451d84a9027a40ec22f865d06be0f241ca837706f2422208ec0c101061e6c1b58075072e047420a83bf10690e5e0608083072e1e6c1b5812500ea10dc2f583e300763dcc3a7858f138a3d8448e474f894224a43a78d3b04b236721cbc36b09420e5a41ace3d12391e6e1b580751eba01d409284fd06d6128406080830d360ba441a84a900fa05dc81d845f029219749a48fa306b20d7c41b93df0f3624a241bc43711160ee41de8836906b21fc09a8155106921fe03e808303a203e408580b1095205dc81d845f091e05247d1835907920ffc41bd08d10fe10246684835814a02c44d98837106a1f72445c4fd20f51e6e9c284eb24710e5625086a10f360e52443c1cd1c19030603a8de913c2030403a8929077f3d844ef411da19a24fa060c075125201d41b584a11c0e44540928fc9077e04d409f80c109d64fb428840c1880e105422e893f1116221c1dc89b3018e029400f80c102390efe88a84fd2316432c16b83bf1e7e13ac4944f3f894214443de8f3f13c50efe254845f06b2101c20a845d110e0efc8a050cd9ec228f27e4c36b00ea1a6c17481731ebb04d47ae892888bb105422e4e3d927619ac8ee8fc92765381e1b584a1086e381c9eb8397814a1d3c1cb4e07886e0dac03a869b05d205cc09a93d9094202944d98928978b2f1470381eb1c791d3e0c084eb0e9e144a844c3ff14613d76250918e936713ac7ae818e8fe746a4220436b9bd201d44f090e308621fcc03a869b093e24a41b5818109d6144c3dc87bb13563f3c9f284b3010a42248c590cb02860ecc4d981989ebf103c511436b8966021417490cd1ec6123c0a483ad06d605023f9c075024a1a6c25487f321c602146858431206e0da487e88591ebd1fce254869b086e438c0428369075a123c93287f2a0c7)) (q (ReplayFast.packedGroup 6 0x4f940bc400393720b744dc817711c624cc8208985093e16ac50d80b7285a13ac28987bd0f8e40440a3814502864cfc35291570b0a161c2c7865d13e212cc001813502f201e4040886921ee2862434c86f10d63e444dc831b0da60c4c186827304c207440e68ccc800727c449984eb0a261eec2cd886d10d2063c001903708a2281a808c5ab267e0b5c17086a522ae26e432e866b0b1e281c81b89f082ef02dc49984eb0b56524c0bb8a17093e4cfc9f7851113e21ef43e380c9130a404418b868905ae0b84352858f13711a2615681b506a505dea4980b70d1224cc27585151266060425a82e5036a1ee43dd89ab1f9e06640a193e502ed524e203949313e2102406589fca92706d4435886f096602149f78a1705ca3d8c0b9848f02920eb4022924ca7df021425981b5016e24cc24f9041130a50b41c181430f7652540ba4689819226122d5d3ef0b5641044f145aba7de052c4999493141e528c4718187065245840d58f590d2202dc2f88a170a2e1ee43ce85ab13e2105c06a868913f916ae4999493141e4fbc8b08691142e529c2d594a5137116ae9f7916102960ca40c381ab1eb20a04435886f01121b641cb826f0b5608dc2b68f4aa94f528c14c88e2a94b145c16f87c0a933526450354a39e9a4fbaa15d42b0a29528619b80f505ae180aa4ec0ad1265526e05b80dd204a06aaa49d0eb27df24cc4c293ef141e12bc435886f0db2524c50c8fe3072e1a444d08a17270e281aa49d49b130a4fbc50784af0db252744fe832729255276a4e8407293f13d428c549d926613c447186d903020c9c38b85f127ee1d349dc549ba936278c9f78a0f036e3f349d8549ba7de525e507939583724e52a49c6130e2d51e624b87d8a2d745ac8c453ef9fc6143c4c2893308fa1a2c3488a17093e524c503947927de278c0dd8517275646743de82d70f8e1a8c32e903909f64ec29f7c6910d2a4fbca4b80a7143152663b189f0a92f1b7ca0553ef8d22285c9f78932a8f31a4450b868b08fa24cca4b89e328f24fbe09a80a727de2862a3cc47d09221a2c3488a17292e278c0da8933233a05d41708085137227c42c79478a92f127c49985170f7a1f1c16d86a30cba40ec9d5d3ab126552567e793e4a9271a4450b8f61126552469dc88e2a91f461c4fe548d8192069aa45c2ad06a152260a49012a90f12c41d9535d8ad64d721cec493073a05eaa02c54d280952160c386d906520c32243c48708f6123c240921504620e742dc4db1845e16e25e2d4851b6207e45e25485839608145e2548383ba4aa42c94b4d80522d32a40c4f906d20f7a9edd26102c23ea232dd2391702196c27153bfa472138a997d037087d488e1608ee4a44307240e38310a21708c40b949afa77e26bc4e4829d119d26be14a829711e126a616d88e4934f26a44d7866d134d26a6333866b1351418e5f980db16d501560a6805494e729cc6984db984a236e27ecc52927b529ce6a9824d17e5299e9978a4f0cda28fa532ca6714e619b45324fc78292418a7a3c68d10753c8e18c81810d863fe4779c4731f8d392e7258f471e2a186478b4e4b9e323c7c3128f229bf337e491192211c9537e66e78df9049636fa761cef51bfe07a471c4de789fa303a366c6cd1fb134167798d049bbb379c16282cf1bb9379e6f382c91d853bce8858ef2a8ff08947f2438780e602140ae8386a1b313bc86c547d88264fda7a6c1ad1e99472e25a82e7239551ee10e8ace82b705bc0ad8492863b06cc18e509f8be6427c8aa53a789ea4e9a7e4c4f11f9151e624f818109d6144c3dd87bd1f9e1f1c34f5093a1260ccaa3bc5f3204143ae0d8814b21d64a9aa3ad1350a8d461e21084009fab3f5436a9186a71b0b649c6547385ce3e9a8a4d40d0f7111b63c0846d0eb240142349148a8e31bf435b86b90aee1b42a37cecf1bfe0b041728ef4a8db3c94a35cdff28d3093c738502186321c3c8105467a04e145aa32c5e90a8d518e2ad86b68a4f0d5c29354618d221c62a2fc3db08c951761c683628a4312bc290545b86063e82a2cc61b07da1072a2bc47f00b9515616382cb1a81514e6a18d63049a2ffa02fc5330b71017602f81e300ba124aa28c24f1ac5513e6b1824f1a851f9e6b98bff04a61f9a766ca25081a28c26fec00f000e022a67dccfb199e37f41658ddc99f73b3467d82c91a253b3616982c71d99513600c80b4a8970424a24c03507410e9635983a50b791dc605d873f0ee1511e2af85baa88b12ac28c5443836e4a9aa20c4b31f3a007c03c83aca87f06e495340c3829a06b406181a2a277021425984f906d21d8c2188037075a04f47ce80b1227546b60bb91ad02e550f6a1e82cd058e3b2aa1ecd0d0582340aa1dc1eb03fa3892a1cccc5058e35faa1bcdff1a2a0b1c767543597820e3c78954338aba1aa434054318c42189c79d531b800a00440a0931aa24f17cca06418f936611ac0c09127031d50be7e787bb0a2950b624f9128a0230604808542ba52a03ca91ec329030e457c7ac8491247950a62a6838f00de3b167628362a84f15840ea54258892110c0a0512b8dee44aaa11d4231d72187c75a54238c46188479641a9829606bc0d45339895204fc99c509fa0fa0fd22f3c4fb0bce427c37c54218096008c06d806aa83f15242b883910c4a1652a0ec54d28120ed2a0dc7910ec9506620893f4a82f) (ReplayFast.packedGroup 6 0xafc6aa455189f24322012d4511a5e17648a29139007e0744a288d2f0bb2451489c803f1aa648646b085510b262da40f280251f0e15842b68d5d1ab60e3c31381c10f2a1f4c64092950b3107060149404804b514469785d9228a44e401f859316d232dc0128d5b22460f649324025804a0794a288d2f0bb2451489c803f0aae1e5c39881c1071e35746bdc56123a932060f28211045235146ae8571071e189c2ca4557a8a234bc2ec9145227200fc90c85571ac1164ea288d2f0bb200e453e8d5d0a9235ec8a28d532272189c90c8d611b32079410982271a8a355c2b8869d0b261f343b392b71902367607c91aa9b3300e40e84d7ba8a23b246974d4f821233066fe80b497ef07b42b8804f25552dd610d90648e3b02547d741c180da01bc02580d923563202093d1f5243615ac90c91d503ca0084023803917ee45145ba947f041e501c6af8cc11b3236746a781c101220d5c026806d0e521c740938f791af5501e1288d5b1aba35141c79407009a1e5c398806c97ef079489c8bfb17ee2cfca3f820f0aa62fe45f7838f009a3b140365499889a366a1b6c36d1b21520e2b8948296eb2dd41288b68971300e45c454979ac609346a15495868608bc7aa5493844249daa48d2a90b2d523e394948d8ece0ed29e5c8370b2d4cbe11086b69b3b36741c78d98a52b1a746ab52699b4e368434e8d8897e349a45f8824717d949a612982491a5d47765ff8d730492358a8a4c8350b3111567c392190d0e37ac22a9266a28b451412b82511aa545166af82491add44e65f98bfb04962fc240ac0b9030202b414c80f30e861d140928fcf27951d860db80748ebb3dcc231470f86321c3a1f9c761102a1d743d080b90be60fca864c04724d1408e0dd8fe98296450a7d3c4b51f4d0fd61bc840d07e93eee8a491dc9f4f0b9c0bd4065a52a019279fc18120460ccc23987810f0640147e790c30e1521b627580ad10d9286e27d84430cf245dc38186f894331a448af4a17886a1f92507c3032289281e0c093b893fb13d421083e093e31a447d34985a1920632499c1b321e1238e20691388b571a448b0417789f6138a03cc9330b56286c0bb8079143227c45078fc1130a0cb436187a3140e428c50b8fbb035a238c0a584f11fd2450c06a89fd1e7e50643dd8ff11f86197499793ab862a3c6a7f4c9330b56286c0bb8079143227c45078fc1064a26127ddc4a91b2e3eec18b82eb1fea35fc32e82cb05920b146628d43219e362409f868b05ce509c35a4fc183020c224f8c9f1140e498403c8a1902ee16ac50d8933036e06c4471858f130927c62d58a1b00f228643618177126613c47f7866d08d23f9c7f48985062e43e24dcd09b21fd163e278819d863206044048f231fce063c06e82d11f82067203cc9b900f2283c2c7948e80f324cc03c88e309d64eac503948d0a2e1e3450b93df13e152369d58a07126626e43dd87c51f9e1e2ca469055026a440ca47d045130952360bb807911c6285c9f7c2db266d26e60bb893300f2238c4dc81b1141e4fbc50b82db0a2e50b63e2878b266d4fbe4dc81b1141e4eac5039055026a19e427d844302ee24cc275814b00f2238c81b89f10f1a1ee43dd87c50f3a3f3c3c58191031a05fc261949b0da6341c66889fca75724cc03c88e3267f3d04938c13924b31eec7e791a7815a06324dcc17700f20cb44c2858f037521a625784f70a3219e48bb93db273a1adc349855f079a469a2c7c1770b56286c18c807911c6163c499818102ee16ac50d831900f221a44714079926605dc2d58a1b00f2469450784eb137206b44c28319030247f45039055026a440c3a68fcf13561eec0cd846b0a2526e6499817700f2469450785ab143613ac25a948d130a0c6423691fd0662281c16b82d920aa26e409a8083220605ec3a68143248326ac8de51a5836e3f7203cca1700f205dc2d58a1b126642ec18b8319130a43860c3814b035a0692808c0ad01e540263ed85fa93c7052c192914290db0a64a15486b835a5232290c1b70a4121a64d5870f033a17c405b80b9291d163e3c093bc8b0f0a64870418f83020c640c9874d135640148de8473224105de4f18003292d03c61d392a480f337a45074003800601e44f14081855a0d4a03cc0811f9e166c0788ff102ee285c24f893309d649c43de87c7031e06d46c48a17036a01e44998191026a462c16e89b8831f16ac99f893305ae0b8435289b90b0a42fc8d28a07248227c20bbc4b505ca06d449984eb00f216ac50d817714321b0c37381930322423c12b8259026a19740b9919d0d760ab453e8d3082ef0b94189900881e302047e7893309d601e4a484081926613ac3dd808111c61e344f885151eb63cfa040c1b50f7624cc27585130a2a127420389f1010a0ab409140799266060482089848007278c0bb88e3016e24cc820898500060b9425a8081143202b42d58a1b0d8624cc0c7813500f24e5c89487b90f8a050c23990050e9605e438480630be203c420b8f3f083e27c2040c31b0da60c4c1a68261060e496418686fd03123e8a03cc49d092e5262001c93313c641044c2817711c602dc2758a17093e144ca1687bb0f7a1f140a18fcf0f8e1d2c808800300f227c420b93ab02ee238c8208985016e0204499949d01e2018c0bc84a90272281a040c933015a063a03cc933016e50b40a184b30112)))) (q (q (q (ReplayFast.packedGroup 6 0x425299cc0b910594bd67088c7b049a39fa949c359001a0d7400c9292a5cf093c57c52bf9ce23a9c1258f2499ab13e466a52ab895e1a6294ad18124364bf2879c6e51fe243ca949c4f50866332e05a83e098cb129c27c845e971b2e3466582c505923192933c1e3050937766ee9412a31b46348de5173859a35d241cc839107a13c427791729a17342c42f483989d220e2190c3212525497e97a92e6a46f003400e801900264c7241cc4eb09ce20e2902c14b0ad147662569060a35b48146d0517386b2227c8bb889690730d64006801d0032004c41c9177108544b6006801d0032004c03851238da6422a87dc2931d2143c609a90c98952117a845c50d030e45ca6f7c4f319a92e366658b8d05860b1c6f7436d86da34da832c49921f530a66048c29049e31627fec4fb20513f5627b8518811b17040464fbf8b9640c27ddc56b27b13e6e13b834c967f037459f4c3b987630241238c289f1b409c9fa4f83a72e11a489046e18d6e1b843244e298be6369270ec4a121ed367e0fd8e249b3b13f46684d9b881e17cc7dd4933926611fc82b4d83864e4c626bcc4af21e135c61bc840b0be6497c8a34d6781aa44b26b2c1e91d29358634682db219d357626f83de833f104c18c819e9ab7052c06481a2833f17cc1f980b9033d355e93392188b033e0c2c0419b8302440c7df819a82fb05f41884d55a33216bc15591b30bc217fc3244d5386360d4a660c4ed1981354632c8b809a9f1a4c2ce86bc9a973ff414546cf8d9e3e326a4c4172699351e0da908a9a8b129c35e4d2f9c5207fc70e4cc18932110265fc1b5269532e60cc87b908d6144265ac69128c2476438a4c818d223f54952439589f20e520d4c4a90a1a052c0d493390d3203325fec18121f52fe629a85ba97e749dc8fa86fa97df10cc3f24bd78ab618d42f74b5985de0bc47d045918a9a0e2c30f8363106a16423b8c09307da1dc41204025a8a2350c0128fb71b3520de01f921916b10d861b0941e843315c410c477f8ade16541b0d48d0f9908662ca92a903b5023630d857307da02ec2fd877f0e81014e0208315016a0f643698c0e804b0094128824b28a2014c0468d4304322fcc6bd8d6c84330884a3f8f7f17f1042e322811105750236a288d4300a60094128808d17f2360c01f92191b3e042c7c3852d17020b146bc410b807e48646cf8d8305a232fa046c02504a217646bd947f2271014e1af802504a2170c125945106c20e241c7838b011a014c08582191efe074401c8b3e843308841138b6a821734c45f68b65106e08b401a8cc0811b042c6988bed16ca20dc01e80b5235602346fe8c7f03ca08645bbc04f0ae23ddc0ee4b6d8ede0902085c04324362db45f98b6b1ad6042c05a83d3002a05040b3902896db486c0218ec9167e2dc441b8b59816a0f4c00a8141024f12a4814405386c20e3c1c4802504a2092ca28812719662d6465e8bd71972088c01c92370212022c8d68cc300a612d434e8cb503ee26ea093d451024e350a5b4d19d2549049e1b0838f004a092c2ec812716d22db41688d6696db2da476482d116d92da66b88ec916ed2d9e11180391a9d20de084811116e10d860128251049651441b088371a623dfc5f9483786c2513c7bf802506c2513c2a982510bb2049c0e88ec903a62ff40028043167e14a45eb8d550f1e1d9c1da81e317dd0d862a9802504a251440f28837004200a40188b67043215c45b48bed16ca32cc08480b52356005463f81db0eca1e441b0844b02812da65b382190ae207942a9825104960884111921916da2da45bb81db0d3a52425b3c1e50aa609441258d3116d648641098c81044e35c46a38d670d3a15c4a4881da906f0094128824b28a220dc2b88b671a622fcc6a3803f042248646b38d7105a20b148ea8cb91a5e35925b3c8370ae200941288b670442083c6a58bef007e48646a882d1058a475465a8d491a5f14b45c04b67a8a220dc2b8856f1aa520de0f28553004a09441259451106e34bc5b38d3117e632046a3803f16d2084490c8d67219235c25b3c8371a5e07942a9802504a235145b393ca9a8b514441b8d2f18fe099c696483783ca35142a9802504a2092ca2881db106e07942a985970b2a18646ab8d3117e6351c01f82112432359c34e8d709aaf2d9c6a9cd2d04d234fa5b3c221041e352c5f7869d007e48646a8421984322d9c1078b64843308641118d2c9a8b154ca044d2f8aae0094128824b28a22da4640822317da31fc65bc035021246aa640cd3117e6320c01c8d9c96d32d945b58b3f16a600fc38e45938ece4afa2abc38f00525072012c0251aae164c6ad855328a234bc2ec81270aae089c110822916d2354c6ae8faf1901155e6b081d103a60024021852d0aae32da012d4511a5e176401281271ac2074402182d1196d00960f285931ab6154c012838928a234bc2ec8f9b024e51fc764820f1ac235745b48d450d3a15c48324f9ba8a234bc2c98d5b004a0e240f285d9228a354c89c803f243235848ea85611aba189c34e85990f9e1e440e0808916d135560188f9a8b2751447db8d2e804b514469780251f6e356a012c02528a234bc6aa82251aba083c6a285710b26152411081e50bb22da41c78d57024e3584864c69d20cb165c7d7c7cf0f2207026aad4511a5e1f5ca288d2f196e074400491f503a6358429685578596) (ReplayFast.packedGroup 6 0x30ec5f88dcd049236f25f8c253049a3922539cbf114e5346e14e901086cb0e3c1b2446d863211b2685c49128ad0e5e36c83968ebf0ca43af4ccd98224fb2665c0292851321e2788c9880ef01dc71e49338aa651721b3c55906cd06ce0d9893297af171c5eb4b4d80c62d32639c655286531c636f93b08fdf13e43f74c11a3b600c25f4d2e900610e4e250839297bf00c4857487f882621fa3f9c49b0fe522a627c9264914f142481747f5893a1fd2043c08724ad0d9e019836687eb1c2483e83f491471a4c2bd92a4913f14a429a86930b463514343489d885e400a44dc4eb23190196032878c913300d48d54897806a0264969488d84524d223aed1f50eb9220e16382cb1c29220627c888290f3470c760486fa5c610fa431c259189121864318861199a07bc0fb8dd290c7218c69781fb04063882431cdad1b5608246d9486183ce07b46b24843976a07ac6f8482da506335a415cedb1a360b0c77d482997c22fa41628bde90333104608825518e1203e6398f2f04b238220ecc72103b11fa616391728f7f4f2427a910525a11c1e296910e8cff020c8bd4471836e4e2a229c0b701aa237c6d289f8889f125c7f740758282007c0a687dc806301d443c912d10c200c403a8471089e216c7e0887d0db20c9c229446785265292229c7170be2182403c840f08cd113e433844f006201d4238876110f24a4c03c87612526150434d852f1bde19fc665935f10c6217c332845288e344b403a844f08e21c1c43c87e90d364d8c28b87bb1f9e0d647b090a30d86430c3df889a8fd31a6c44f931119aa225a1aac1b506a91efe25487e88e0f1c1c0188861268a17c41fb88211fbe1a2c227912d0e0e145c3de87c70f763f3c275849f063e00c40c08541003a06d404082d70d460afc8608d7e8e0f11c443345378636522a238c54100ea14bc227869b0d0214da1f9c0b9213e0fcc23891c88a6f0d6497e886300ea21e4a0e844e88a7162479c4197895e3f5203ad25f00f2065c053885b032e029c0188453089e01d443088210826003400e80190026205403841978f7e114c0188197089e218429e80190a6e004c30a880f065a01d406b8707190e38a499c4707913a229c41494050e0d203e03c853d0a6e18542298861101e38a4448480f90c2114c29e85370c2a0c4c6c9887c8f7f114c29e85370f7e185443788611c5221f23dfcfcd08a700c42278861101e114c3df886710de20cc3b08821082620523dfc80f10b5114e03c8819101e143c0188197089e06ec430887d10b60c9c7ac85f1093e103c22987bf0fc60a6c84a8d0a9033203c018844f093e2184437840f08a61ee49eb885a901f00c42278861065a206424f882b036a501422987b913561e74407482b814e21f240cc53d0a6e029c30a882b10324a2c451482ba516227240cc8610be60c4c793480fa80a000c43f8820806348dc286844f0d36052c40792ab0062219a407d23700620ca487c88668f3f1e7c4078d70806348dc8208030902f11345f54031a46e00c440b850d089e1a6c0a584a90d31139627d9122806300c484586c1224621e443191e9089d00c641684e5102e061c22788611a5200c4440882b1032210a415c47f1056206444c482b8a2e1eec7f88187111a0c94435882b0355223633290fe910321842278187102e1394694803111022234422c6c323d120b640b844f0a1a1a6c9a648198d864f2c84240318a821a6c297867f1122206444d88a9280e21140a58da7006206b4416482b816e20aa40bc833102e34a4227869b19aa218a40bc85b0db2422c69484e5089e0ca40c3886102963d340d580b71056199440b8031104120ae4158da5882221b2694c35d088a4c1a227c44f246e457427a8da51a52216a6d2d43f22b934a6439915d10c2003429e801d003214dc00991d9267a34a443e86150be636940cf81b71041481620983f2889f113c43381b125d621ca8aec44f10cd34a68808872907350349bf470b810a0ec2383c31922b91b8619281a7a046069a317c1e3050d113e439844f0c5e2082227c8730c5e143c2278d29240a21f43178d290a1e113c38581bb1072004c00c80d710c24b8480083f70be20b9420885370026457428a83170e0e1eec43c8ff1055e0a340f185af0dc14b8643083f70be601e2902cfe1037534a62278861001a007400c80131a5202e498e51ff855e354a694c0130c5e006422780d7190d1c2e0098019089e003400e931c889f18bc430904506ba111498388790e16481443e4031892e104428a87c50f161eec7f8859b0f721e74227906f0dca1b8c01884c509821b1c362855325c2526c68383f106f70dec293470ba082104428788390a2a1ee4802850d096a052c493868b0d861c2c18b9023016e1044006801d0032004c038886d10b5180e09a86028c5f003400e8019002601c488088610a7a14dc694887d10f247fc30a8359001a007403c88790be645dc43181410c5d34a6694850f1072440443093f710fa1b0c03c840f0a2a1eec7f88fc8a7ef21f47e0885b05720c6c65c4d2990d648da317c1391a51119e233807910f218bc42d4cb9836a0b941a9431d830e0c7208ec4eb0302104405c811d27ee32e2a0ec6650372369aa09c2830245501e44d866511515016208840f1051332e1ac800d06ba006427a842d19954f2e3328862a69b052c34c50958816)) (q (ReplayFast.packedGroup 6 0xab465c46e7a0822604a1484eb03020c6c1578cb911be282c36193b91f9e1d5c3dd88071d4a1b9c4f685d9113950a6172831306360d341538bf3268626d26a3c2e51a8d50763dd8382a1d302c4874523da77213147e444bfa47a521225ec4bf09791f0615187c0a7af0b9c6aa516589ee147a25ec4bd22c94c7625781b1029605d2968c4f519a13e3e0e381c91f1d4a161e787e484e309c49ba5109a2122dfa93dc1c9038633ea91fcbc11bfe0814790521f98d23c94765c2511ce12ece1288bb29d073f4482f4ded99d63a6c1658e8298534b447318c29049a37b2187c4cf061d37867608e1503fa2f2a6a2d3d71be90e1e07f921e82e305c41c34c079bc2301c12a8d449bc30b0416292849b8337047658de5059e3ba26e5cbd9247e3322603cc071b96095c6f04bf98a5a2fe2621cc431a013c266d382d3198937066e08df105923c2293cd27b24f1310e6de82c3263930fe5f892ab05820b1460b4c1d968a307461f85571885501e63c82cb18a1501690692190df548d602685712469446e7c4911aa7ef1b4c18753ed871e4a4a9b1cea7238b4d8c7384d9f8af64faa0fdd36f050d07be0f781fb043e367c74e81e71c59367e0f48d9e83df37c46ec820703de2e1c10f8db6976b07ec6f88dd9040e2e1a0fdd1c5176a07ec5d351c584024712292c5250bf54f5e73482471d414dd673893751d4d0ff61ad835d07fa00c29e9c229259d4f3e29a859d0d094b5e96b8648a5db0c4c97653cba6de19229e4c64d0aea19423b8c5c50ee14dfe3358960a6df182c01892d4a6d709ec3265363849231a298ed2f9263a334e6698cc882ef110c0bb535f9efe074401c811a9c03395c12a8e7e803737246dc8dd88017002c00d81409b7b36f470051b3896a353c7e891b327394bc600880050281392660a80990fcd376e7418ddb04aa3b1a6c2c0251b0938067248dcc9b7712a47544d6f9c0236ea6afd04f0d7130560128d5f182a35ba6afc0251abd30561238d3c980b30546025029807229f490c86b69d5313ec7db8d571ff9395627d84649ba3095c7234d9399b2095c5ed4c359caa30d412b8e7c97bb2f74124825119e12f765ee824b17cd35966c98d649b8f355c8144db9848e092c7084c45848e094c61b4c259d523762602cc45180a09646dc4c05980a093c6124dbb9b7637426ded2f11b79305e60b82491b8d04c60988fa09b7b36f41258dec99a74be41258cd2a3d350f48f48cd6a6a348542dd534d802a002405a4ea99cae09346244e4d90c63af26ddcea9049e3932003c0071b754d1e60c8dd90492372298ec23f048e4c7299ec2571bd948fe1248cc69ce70b4c675824719b51e963d28d0d9a1a0b3c1688cd69a1b34341698df09c0348fc70082471ce548fe125923ea67315ac8ea5329842a3f92923d247178d4c7672482cd19b24bbe1278cf09c934bbc72452f999c6336412a8cc6a5d302b4a0b52e5852203b40708bd2a5c70a44940825504a631ea34bcda3068e3af2307c60f0d2e485a970c65d20fd42160048fa29b0320143aa818c9aef34e46c082c11aed321e27c84a72051063e2788809210a063c3ad8ff104ae321a842c181210946d627c91b4a5a70ae49e7504989d64ee49de886d02fe02dc8244dd585ce37548bd4e5382f237560b9814b0375311660a8dd51ca60934622514586661e043c48f83a00a409c7c1513998aa37941268e5e9b830b041628e148e17123423e870a98d7451489c4c2d82560502606cc6b185a37041288c0c985b09641278c2c98d731ac700824d1ce50b7e48d82df12694b46614825104b236f2955d2ab25a23a341608dd6a5a30b3c1628dcaa5573a6c6e682c91d054a9e27d936a8dd30b8c37486b6a23f13c488f4c83868a35ca5a9cc8301ca03b45a94c8396d6038c64152a3849a2b6a949c1f92507008c9b74bfb804a2fec6af824d1a79499627c8cd0a4af129c249524f8ac208942db524b89fa0f8238cc0312496185236bc4eb285e063236ac6d50dae420438c4ed19c060b047685241a26e17bc2b38ddca46f07140e38286a4471d342359240a3d337c41618de4a223030c88850c194ce43028edd3471e5143b623f90ed216d47368be86492387157c2ae9028a31b1ee41c1518b86b215a40a992dca2e70024045515d83624a9a891d06100f1443e1318e70a1db157435e50c18d063ca2857d08d02e93eae2548faa8ffb1ff483a46c189e21b042668fcf1fe2064487686e48e33406438c50a38086509a84fc567249d425604182a90479422e14d8078a10b0c6497c9120a0fb06dc8c5502f8c3a321a808c3252325400e37991369fdf07cc88d407780ee007a7b6c8350b293ce62218449090a11dc0a081789df7110c2248f6c9db7153c0f685710b2939162ad863f0b7111162ba84449c7b0c941884445888e11142ad91cc9c53012c070806a9c4300f4a124d138de6344a028c035088a112404a80509ba711dc9a84d2981c634a2046c0df011937162b992b91b67431c2fd4dad84963e1c5ed4d93a7a64b941248e629acb4f4c74b4c15982a094c12b82491b8930566018c15048e30ca601c24b04aa300a6a2c2cf2445344e2b187109a0b391479c81f91795333e68292a3199e0b3c68943018aba1a1217fc30105fd34be01180e900d50236027808c9a5324cc1c687930f4e5162046c08f011930ee9948c3e97e3) (ReplayFast.packedGroup 6 0x1d343a98fcf0f3a40143a387831a360cdc9c680b705ae25bc3f884c309820edc5fe848d0d161c242f885f3080a25fa5fed39d239619747ed897c8fe3101c948842d12fe1fc44be4985a266439c453c407131620542108a0290db459c3cd88a710da50fc1518bfc90db278c05b80d510da261252ec413289d26164fd8139015a104c2f9818d281a1d32453d25913c602dc06a886d0546297405681390826261407940cf8da613f40698f91003e033c453544f9a3617cca068742a87f106c904c13924114ff620d920897fb2ff44c1486d883621b2904c0ad0dad459e343879b22ce439c8d288e9287e22f28b3c79b0d0e459c9fe920911c14ff63cd925927fa50fe14d8bfca7fb13bc4c184971e821eec7e7859b02724364861818d08a2130c052835f102640d44bf5259931647f450a516790d6278c05b80d522ce23a281ac4fd2069459e4708d9b11b9330618c8f3e8e1b1b0c3a687570e192ff618c81391e7d1a1e3cd8cc10d0e2ff451088e7208613bc4c4858783020c642c350658842441a4ead167053e0b644ea4bfd80f21a1c6608bfd24b24192237c419082625f4237897ea0cb410c14d880911792ff63438cc10f3623a4821898b03022ff48b3906508d61d6c3c189f723924e34501846f137d496636181391b0302b46c08fc8a2cf04e4a1f468780f233043cd868722ce13bc5098f410f763f3c09c91fd21b2430c83b89e3098603544098a00a45f03544f151678f36330451086878d0e01e48b382a3245e202483b522f8296281c19281390cda4c248a1911f08d2035440691590be627ea8b3d1bb11c140be1308e708d0f01e450a8f410f761a1c474470da00a201c817870c9f2f1ae47cb86bca1f707140e182328f6313bc33693fd23e111063d88440a0db156c5ba4cc19bd21e6c66091fd21f628543368fe6998321ac83b49019f8243ea47ec46d20d91e6e48088fd220233040cb840722ce060486c88e50e9a26ac3ce83271eb217c4309879b13fd33068b3818121b21d443d7874d135604e44809101245e239450e87d9198211ac4f9874f239227fa8b3d10111fa43ac4c349019bd223f6480910111fa26a68fe898691fb04e447e890124b23d02480d101142123f67a69167220223f47a087c50f16202c48089a9009150fe336911e94e319b45385167a20248bc7ff8a10a247448c14d90eb130e37a447286870e8a459c20c841313e61d3c4ff5167815a03cc40a80b722ce27fa785cf0b065e3bd2343cfcf1fe21a1aa19c3291eb14e2e26585d6a63b4584194849122854c56194818706214c3e16c896e863b060418e52e1878a0f4c27145918ade164291ec6d91ff5488e0c090d924461f6280cc61300624062904d1fd1179481e98488c8a377281c4735025a04a28628b2d11f0f0543ee8fe8a12a0ef260c82bc989140f04e491d49f98bd64b824f6c6d32169254603c851d9412503c28e8951208626024a8c1b30ec2237c1518951141a4d4c0cf895f93f20604810930f0be202dc8c3495183661d8446f82db12a1256e2788a0692a30c9c15183370f061e147e78ff10f8e254483b8f570d1641ac4f649518d0e282a4a3c083055206dc0a580c9263a068c08d818324e9227619481a68d0f13c491e451d8366277a23fc1b527150fd618d889c87e71adc3478686863b02e41bc840d237506ce1f9943f281e13d418e81b30da60c4c914916512221bfc46f83d521f50c76a07943f063a4bac504431d87e6503ca1f9207220a13d428e898120ae0c7423f80b720a6146c46f84211416283490486c313da01e4a1989f887e7503c945940f287e481c88292eb09ea14746f484af11be146c21083f312b6257c4ae8961128e254498a86c30d1a02e41fa43f391be28245068a0b030201e41f989f8a62b17c42f9931512a143ce278866721e550fe0dc940ea82b13c4503866728290fce20983f2a87b15d435e53c1895e06e49e08078a86717cc1fa509b89e23f2484d93b8a81f000c502520389d6480a2c3c0ad0b0d4eee26684dd07c143ee0568bfe8007000c4974607a016503a0f7c2a32776480a05fc1ef10c1028e05883bd031602fc051445385b243ea001c0030c0e114aa15c7c50e96346aa14c29d2855114e28789df13024114435832508a6408a9bbc5e328c94d1698b8261269a30f2995c4c3277132fe16d833690af093c75e46078006277c30388570dce3f8c3458a091416127c28b87bd0f8e381a42bc60710ae434450480790a2e0b6c9954857a6a642ec50446078c0e4404373ca0d1f82282a303d3ad030213ac9a987590c0e4d4c0c084eb0eb241b403c46078da617ac92f90b50cee19c41998291277a0a4c46f91a1086e16bc326885725a9162e0dd8d96823b10140184003a0821b9c2c589810dce0cb45068a090a2e1eec7f8811d000628340538a0b141241cc1b7411d8a2e1ef43e3849f014e3f7c9a2868b0be2181c4fc811d11be32fc16b90730d45459e1dc861322ce485a65fc31f197d162e820858b13011a7e21793768b17162c50590a51411162e0c08705065a13ac80083130006282424f92090a2e1eec3de8fcf0f8e0c6c34f858b136a0b841a593b911bd1b9e7f08a0d208226043739429065a13ac0c0800314161b0ca1988df08364fd43dd8fcf140d50ce27581b51f922014813875527ea1fd40c9840713da02940429300913b))) (q (q (ReplayFast.packedGroup 6 0x28c00f40778b32018c316884b220201e42758077109a28844de846d2719213604182e7055243ec5108319109a44ec4fa484d893a10543fa889b0f76050c7e793e50cfd01de7e0807710f626fc89d938d109a27da03bcfc101060b9c15490fb10fa44ec05189f700ee1fd432e87bb1fe20dba44fc1430cfd212e03c84eb113e25bc9c68789204e14543fa840f1096407c4be489f9202032c21283b9113e0d6c1ff49018062227e1738083055243ec253832d0fde13e405180770ce6227c2a38245062a355c9ba407785ce020c15490fb094e1ae481d848d027a04fc03b48cd827e2202452c307239e0c32063c44309f210941dc8c8719a2031c1ac8f90909b402c3fa484b933a212c89d472789f2355a316c0630c5a260c393884d14d91c9e031862d130606049b88a1309e228547918fe710120b4438681908c5b01e403185991306284c34892170c2600c40c084f110ca406c31689b7271a1e0c7e78191026a47aa316c691242e184c0188865203627ec2f884a705ce51cc35d89ef0b0a102c1bc85dd0c5a1c9c3f084c1209921360c78a6e8fb3211c80d46e78ce619ec80c92168337440c0cd8fcf08d650720c7c4f103023c8c7f3818f05a2416a2ccc06300ca440450286e7130106160d8818480c7410c03140f5815a31a2077cfa9026a3602031c06500c61b4c0a5940f09ca415409e813f1141018e43580650fb2503c03180ef11ce278c05b922f0b3103be0778325065a03d414fc315237103d6917803113c613ac25380cd20761d8c32e90ff100a409c3c6941913d503be40f84f90fde278c05b922f0062052c2538443030e1434066884f11ba1d8c24988db06ee10244264063a81e219450989e3016e48bc01888e1019a018c07a89b70bea0a7c19b87831fe203bc87f40f5a45e00c44f180cd11c20cb41558dd5062a226414c80f480c7018c4fd8079136e104c8b687812719018e1968dd513f601e40318413054645b48b448a1830e0c944664851894e1ad23ecc86b00ca1f644289055029604f445084eb223a1b4c272917720aa01144748187114e22940f78317119b48848c948a78cf227b2452c187114a4042450d055027a052c8bb804509ca44740c388a120212146032886b0fb2229c2d589e3016e23a40a581870a1a129c221887d144221ec3f784f90702213c501849308222142453c5ab142921d622187ef09f221b67b39474819b04f409f80cc90a30ddc426c4eb0a2a1ee442687ba909f1a4c8278f67226921363ce83f10d83110c26183b70d82138a1c0ccd10dba3d9c82783808ba313e42e847d98b5628323bdc65d21fe201c3c5936c8c07133c0bf900c8b9706b46ad458787fe00c216ac50d030e1b4c50d41a3838a071c14240ef8cba47aa055c5cb0bdd01963bd84ef0156161c16a80650345032630180ee8017052c0db84af0192002c7a247b1a1de146a3cdc03124991dee03288e51bd20b520d1d043130d0326257814b128e0324174930503451a7e27e91b085ab0b5434f806513511a7e16a8f410f763f3c032886b0272063405688e48d0f133c828466f8632261a2ebc32d11ca0c940d380b701aa36944ff42d580ca2842055c79b143e019634391d901561a1c03285d70da60b5418c89f92445175e16a890106321ec450942d585aa260c7a082938f8a1e2c14982d9066d0f96042843b290d0b5616a898912de112c19682e72332470432e83e50376467409a800b1fda21346aa43e585ce47048cc8491096a16bc15b8083047a486c0bc42d58dbe41da07ac0ad187902ae3cd868700ca03d40558a15234a261447440ab81ea02ac0c084970da627e43ec40ab85aa03d43698139109e02aa16ac0f505aa469489988a711d10b5607a8a1505aa060424b86d3096a1f6443e887b0cba46cc82f85e1048a17fc9c542d581ea1b4c4278851236604e42f084fd05aa42d41dd84070cba0f945fe921281eb47645108a07142901de926807680cb1a1c03280f50bad0b5624b84ef0a2241bc89287bb0cba0d7c7e7886c81eb0b5c07a82d5285a3d0216ac2e705ae03d436990e7015a04e40c687510ef626dc0e689f905a9175e34385d700c917de16c89be8beb0b644db45d7830e1b4c192922f244200c48d985e10bfe4e7a293d36f06ba47cc01840f590d603d417382d721ce23847a087c50f164db446640f5830e1b4c87384b5064a48bc9108031236617842ff82450bae132c82f865d1ffe2382055c5eb216a197433b86710d5e41bc9b784070c8d0196821886b0d0e1e6c03280f5140e46ec7a087bb0b363f3c3dc879d092e13bc4f1922f016e280443a813921b210447f6818d08a2130ca06866f0cc602ac68385f50bee149a07ac8e1142603d44ea89b681eb0b9c2d7814b096a278c1559309093227bc044869f02f24d6411e4065942a296c5038f4b13b20a7c09c849709de278c91780b714be1044288912500ca1f141af8a590e9616b421791e701e93d2e2d782e70272125c25a84ef13c648bc05b8a5f0822144483791250f721eec32e835f0f3a3f3c35d90d91e96130c6838a588d3f0224869869e94b7281c48245999b4a2802037c599246601ba52cca5b140e29627a7c315061521b627e85eb10da42d25fec7b3014a452a436c4dd225e0f9a3f8c4fd1e9d1a1e03c91670d0e1e6c43689852266439c20384b5054613bc2c38139234e) (ReplayFast.packedGroup 6 0xdc49b38396873306c40db8f570946233436c80650d3637bc2838443065a0e6409a8fa928164d9c34a8659091a3e440a680551ede460c16b80ef09850e661cc88bc8987019434d91811f52502c1af865d0d2a3dbc1bb88db11ba1624250840b26050e660c08086861f3edc94a419189e6128c2059390810f019433382db09e2064488f87570f061fb4403939280cb0194043858f094641841cc86d30986110c03188cd20860c3c438887300f2261c077819f13fd05460a888a08733163c369808709462684307832723c63d64309860d07321c622c7c0872086018c4c38063098628742c78a1f010e128c891450b817213c40c090750f021e0c092888b1f9e1b043fe865d0c05130e03188e5142e021a246c6d9064e3d3a229c3151de9050e5e28bc681a713c40c083191fce1b0c32e8fa9026a3ef2067c5eb085e1664a4040c7a0b21232043c0630986050c337808700ca12a406780c7130e21c4472887327e627fc0cd860b072a034c09a88811f21050e0318a110bae021e03184c308a619bc03284a9019e031c275898708da066c198813505ae0b644dd808302f2460c0a18087237a142c4f9445389861c1403284a900c60cb4286814b030e06b405e84530d32030c736813d10e2007a2ccc3bd0ec60da4217813d288115067c687888a4f0ac43048327246e1a543078be90db213e421b9377273e192c8e190808987018c2618a1e8a1726ac24e918c8987478c067448d829606b405e90ae80cb018c0328a0888c714bc2a08526819f01e40318463019e0c3c33780c709d623f44c3411d86b60d7408e4463819e018c43589e3245e02dc50f88e514ba27fa195c32b2631114e0a581ad1e890ca636a9248819f01e4032806312a2118c19484fb0952033c22f8359064e0e6498c40cf818e04f409f81350732018c229861310e6033a231c07900ca018c4a884f91fc6118c34a8faa88c70c9c7ac8613026a0ca4063845380c613ac4c389ff2206103ca17439980c621c2194c3290db2061c910806500c625449178031263201940318951245e0ca436c81872442052c8a18031019a3f8c34a940a861f018c50f40c780c6284203bd1790d75018e03b91d900c502767b3817d0a8d018e03b80c700c6027403c8453061e0e641518463033e12b4660813520aa11be9488a0088c721f4510887b10d10e66279944311ce207c4108868861f13cc34883990db23dac8c5830f0e2621dc80d445389e612b488087e52886101c0ce82a310124a4440a8a0288573e4443a419d91d213c40c08fe71e4606748a740ef9ed23e44968409d80f2211c424809d10d2262204ec42b131612b427886c3142e22f415180ef0cba3f0c3fe87fb100a200c40382d7261e40143a487e30f1611bc04e87090c621a2c2c286bc813b1fbc1518849108e13cc22184ad0a0e17c42f9897f1ed2461c83280b7091e52841c0813f013903be215898b142e22f436180ee885713cc34886d91ed6462c38987d9061f4f6c989419d86321c3440440c780ee031c0318065130201e488091a511be4d4c15181812752257c50640c780ee018c032898122024d4c0c08a0b00f228342788f2310120674386819105ae0a8446f813520fa26d203bc06300ee031c1879055026a10ac246839908c621ec229448d908e114e8bb867906b2129c85884fb20ba114a215d055026a19e48cb83990bea260c9b8842b1429114e2f586d30bcd0c3e032940e818f018c03b8065281e0c3c0639055026a114c231c3190335114e275839920aa04d403c91031f9e1e0c3dd938d240614543fa89bf11d2103c4fb91131405031e2298079108e1b4c275905522ee011409a867927be25f420a87f50dae1eec0568fcf117a064486180c70986204c4bf44538732262a187c399061d10ae0c08ef3219d0e668bb90550cf2129c221850b0d2246247f990db0d6a0b9c0ab83990d7d0c3e4c1937120aa04d403c8a1505363cfa149cfcf1fe24fc4372407780c601dc19681bb275d01de9d88293085601dc18783190302114c2758fc10eb21232187c4910cfe04d418c819b0d160c640c08a1309e2416c8904077852610ac03b8599065a0c3c18c846309d63f04236848d86620b644de4463865a0c3c229c5f51e46284a215c2930b3201dc91e84a70c5a114c349868f091a169c35581610d5a118c7b982b1065a10ac2b280c1062a252a2d3c077247a0a4c2fb848d89224da433f8135220627dc7e7849d2839114e2cc8077052618b491e82b1065a0c3c2d384530ef619cc357842b0c0a10dc327442b891a0cb418b887b08551dee0b091ea88a70ac4196830f08a517de1588452891b13ac0c0848c88574dbc215884a891b1d642fb833088a70cb44df831508a50c3e15884a701060b9c2d7823d21f608ec24686bb03c219cc9b7842b1ece151c12283151ef20c3c6ab442b806210ac1fe462da47a28522d3c4a70cf6169c35a448d894e19ec9d943e5a6de352a149c0630b3201dc91e8983131618b44c4896f261e2134149877b10a10a4e4b784eb091a0f94149484d92de13ac2d6829392fa127414985128c5b129c173898b0c5a26242d78ff50cba1aec3459369200e12744be462d8b5e0adc1738083047643ec196831703c2212431686730cf6212e7b38547048a0c54452462d8b5e0adc17380830476077c87d84a70d7612440bc813d027e)) (q (ReplayFast.packedGroup 6 0x18e15481ba8057422c19b400b8016018c01583190cdd00ae015800b028a1832015c0c90016018c28581350c1a00ac3de87c700ca127c86882ab10fa21ec16d866f0d320c5c9a984a908c24a9c32e867522ae4dbc89480b7051a07841f2414580f21f143c5847100c9032600580630a1604d430687bd0f8e019424f82db01923f8c23e868b0d46197481d907281930194005860d0f8a1e2c65f87bb1f9e13ac0c081931fe2288433382570dc5018e005860d0f8a1e2c3de87c70f76166c7e787b9200a019424f80c905b60cdc14880630d1a474c352865d0b0a42fc87b89811312118409a90c30e124cdc02485f1117a126c03c406380ca002c30687c50f16032416d8331062e1eec2cd8063028a051c4c58849108e42fc98c8950828f051406490d113150516005860d00ca032416d87bd0f8e1eec7e784eb093e018c196898b1fc611f434586950d4619744d38603091a2e0481d402b8056002c03280c90cde0c64233896e8057002c3d8802b211601948688467137d021e3458e068057002c19687b10cde0cbc03182e908a5002e03282db010e11040c7831903020194346800b1ff20cc499a90cf26fa12e436586c90f021e0c2358145028e04d432e870f26663f3c815856f0326152c015808f08c21a6444988950e45063e18c818f0302019400586991ac24df453181350f65021e25f808682eb0434084817486573a3c1638dd8810f0cac064800b1002110428e85271426018c0058fe30d2a060403c80870d3204d4a058a048a4f002c7f1847d0d32149c502451d865a06ec63888fe86570cac25fc00b08822854193886710ca1a6498c8a048883002c06489828657002c064832d01b206ec9d840c981920cac25f84410c1a1ef43e38065093e0b6c19281870da6488443580650d1a474c32e90a71006237a25fc44100ca127c03282db00ca21ac87b88e6888318343e2878b27de0192195c0c910d60194346800b05b6061c91789e3016e23844fd80ad0532429c99b8a5d140a1e1c03c87470a3a03cc206915313dd032619580c90c1a1f143c5806505b60124220832d097d032606488e921ca19ba064c60d0f8a1d2c3c587bb1f9e13ac0a5904905324ee49de8411082e0cdc0bf831705ae06ac05b80d5019212cc52b432b801620047a688e11002018c05682990ebe202c195863112a11d7e19683151e9a061c4f1848d290a4d143af432b864a061c36c9221245e00c41954803a45e00c44f184a909f6033481c48018016285228ec7810f3a1e0c005851d1425032605680c9031917e62b981dd218e17e23fece6d27d11fb6749844d1d3512fe18a84be8fcb13e467c47df8de61bdc85947b38cba42423d8c60d0f8a1e2c65f80648ccb05848b8464ba38616da318d41700c91476005886510ce3fc42cd8065217e199c9cc8a05223e04d41ca876313f6238c4f7449b886e17ac325447185b60122220c80b00f110ce2198196887b02b41dfc3d518d10e4e20581918b1206421b8c49b0cca1102069d37707bd002e069806300161a641b8400b80ca0b6c0698063072610f4238851d077e429c2c4800b0c6206c40db88bc8c6313dc7e6920b087227da005c065087a11c403180d30a3a42fc3d7880105b6429c345849b0726002c6f49206801712bc283832d0296249c005938511cd10f61c9806505b6034c031868d214e237c4a8843d130212bc0db87b088e311c427b84af0726439ca218fd508662312238c3930c620e4c069806500c61ecc27790bf213a1ebc26288012132232423889ac8f67237c23889508c6312bc0698065029606c487590f9062e18c485f87b30f161f92318c06500c60cb446f8a691e8a199c09a91650fc90e4e03280d300c64ba41b8c4af20c225420c8c5f30c621f7c3ce90051ae1034e1b8819101a6019419683710ec20e4c4748821103e360a1c9c0650fda034c16d83931eae27dc42f885d1b050dc68218de9117a1fb4032904306e11fb65f78078872710641c945fb8ae617ea3f2cf5100c91f6636e939e8f7f14a49e7477f8686320a3bdc0291a511d7612b8c0286cb15341b2474f8fae1d723a4c61f15dd1c4e2428d0a8e1b07e4a0f446386b6118a36bc6d9262903e607c88988dab124487646c1805224ca34cd38700c919be85d80648c5b06cc49d460f89522332306c51700c9018e34d8062835306bc0d445f7804650221cec4b3073917d621a87be8baf07e43bf45a789163f1a22ac56b08a9163e2a78bf68a1747b403244c3979a418c0708b3e81a7034c930446f8cb23eaa213cf6725aa4e821ccc1891f2249340ef828c872f0fb46e2419d83160ef41b540d397de034a0c8c31900ca0b6c6b08f5126ca04d43c2846b1f521f1c7e240d380f206c40db84a30322034c47389891442067c23740d3832206c40db87e5080e019427984a3033a0e5c9488f5705b6034a1cbc06506e31f942038f5705b60e4c4be419d833a0dc2069c0d309e6128c28383930a16295a1c9c06509e6128c856437189e2019446582db0cce43dc7e184a10ff62304802842722aa230a0c8c37100ca06dc47382a3072e060416d8cbf0f021e144d5819114021d3c309906513ea0ddc1c941918f8e06448e489f524d6455a1cbc1b113110e4e27984a30b1210641c9437187320a8c0328371026a0b6c03283370f06199c88f437180ca1a6c6f791811f52) (q (ReplayFast.packedGroup 6 0x50d40e08835096d12f65e0850b253e3a9c6ff81fd004e0f541ed8f1b1e2603b42ac838d06c64dd43cb87311c5201ac657804d0979152e3a484a0891b188424645278202365a28ecc6908663c9228dcc691e4a095c75341038206365a285cea724863c9223ac4751c71140e315911a89e70e5c65744f197823c4ca1a84ef805215347149233257912fe99890c70bf512f61398e38896f186495d44a38ace2e22220c08f01be1102250c267195d126e1c58362891b082c07382491ce2008c1c7854d257a48d43e98e390e5e508423ac273195d11061c5844088e309bc65744418a9a3dd2048c091011e1102237c0fb1b2d114e0898d9688a304646cb4441a05e32ba219c2591bfd10b6356805c88433edc78943f5a6e227821dec24d1bfd0e06a1a8f2086970934634433b84d238e2197c2691d850c86296853b0bdd0bc666992f9048e4bba177c10d1b2d072e6b48bf504a634da0dbc5cd226d06a61799286830b45f4055418383e236da07bc253267903be00589b081930b941aa40819b320744021817280ef47d46cc8fe500ed019603280ef07ea03da032c0f701de032403280810306072c6dd81b314220c4c3be82d706a9060e1899001030606cc0c2813909de1a3433587f3214e161416b93dd01060acc11e4183862640040c1818594d60d5417082ad13a6073414b8dce830713ec36983132002183c1aa82e1063646e489d886700f226dc4f78185052e0e4c4fd40818102019406480ef01ee219419781b322760c6c0d4834a8103019406480ef01ee219419781b3010213e489d830f03061a240d4c2d71426284470e89ee8307335430784f9088606d419c82eb05de0bc48f48dc1027a4d9c03a8473077a2a54271408181de03dc0da853700ca032407780f709f20c3c04082d71426284443290f7227612844f74081836a060c040418f82921f720c1c0a505da0bac19d928704a64d1a07bc0ef01ee060c9ff81b302720c4c3698d1509fa412c3808671170251ba0c1c1a901ee03bc06486d30626063c80088e1142201e49c3829d036612a40db8331095206dc0c182dd054e26da0dbcaff0fca30f20c7c0ad11c1060e58e87e518ad03de0648a13019223840d4818100ca1b0c077818305ca12d40c780c9015a03dc84d83210cba2194221860f09f21fbc643835908e201e20d4c0ef019241044c14183819223840648a13019201940d480c90305063e06488e1019203bc0c781b714260c86032818101de0e040d941b78192284c0db87ef0c1e02b407782e5096a0194064818f030213c436180f712b6426c32e875710ca321c403835908de01e20dbc0c911c20324077818f036e284a187c4a903c33edc6e341b7819201940d4d4151421063e0d78982830b10941dc80cb2456051e21283b927a23342077c1e101930194064928b01de06e497593c1037212bc27a851b080e4e9c8828de9028e061448188fb064223e20c2c1b9095e13d428d8407274e04945004147837244146f486c31f9220143aa895b0d8623940c788da81df4a2c98681b9095e13d428d8407274e441497581b3278203bc09c81b9220a4bac2778a1d13ea1a340d440ef827247c40a387ad09321fec4d18a55029646fa064c065019203bc0c29133080e12b48ec8ddf0842002c0cbc07911b2002c09289dc830b03bc0c2843308a506166f480ef08661104056818518d2128c28386d30fc9061618784a30a0e002c36987e52522065c0c284a3252223cc47888ed1eae23ac9718392832f1bcc97e83cd032d0616005807913ba104c09240ef9bd203bc0c2418d825a49d2077c00b11b2476407741859bd20c5400590c1095e527c18a830f0c1e11046ff80ad18d20f5405a8f25013251a207bc9b912b50326032800b019206140db8fdd226646940d88407117e264405684ef027206343a687510ea61e743d787470fc647644ca829d01ee10b4210898d131e12641bc85f308a20e3c8c241b7830a002c821899913221b0c8f8814708d212643fd898d200a1c242f891d9132a17cc20f898e830b002c0c2897a8193019423a80c91af2002c0d881b7132e22fc974899088eb0324005831514ce1a0c6ca800b0362265c4cc931113210c2e6fd8c67049a39ba064d261095e002c0d881b7132e22fc05680c9001622fc2198f57252226544c6898f053a0e4a064c00b132e13cc18a899909e21b0c06486670dca0c5c4028755031a064c09a817f08ce3eac7d48657061511ce05887dd0292053487444719a9e2ffc56580b51ece303a237c1d71a9e11bc6ff8b2f18d23bd43f282cf202911be0eb83471ece11bc05a809915861f92237cc1918ba312416782550dc504960c080b91a361d0c3a281251f9e12dc9dc4065942a4e540324467895211bc81c445392a20604005909d13c911060058440831f1a340c7444193ca1d8446c40ef8302002c42c885b13ce01e422089dd01de277c1c0c66d13724362077cf69084213d425685070886183c3f780ef1f220e047b3848f0c21110690285f3239221fc23987a1102245621b8c5a702f50cc61a48d9686431a342f9832106f212f2190c68d0a0616243cf837908e906a633585890fe5060e0f089830642133c0c18865035206cc50a832f942613c409c83711421078600589e0831f12842c490f2828f19b487f4145801625ea064c66709e2421a032c00b13d1) (ReplayFast.packedGroup 6 0x2f0409b8f21037a38e40fc81d918d20244011855725863c4c3b283cd0e6a3c6c07480ae83b315bc5e083d507b63c6c78994350c3e15347b681c0837b04dc790802f021600b42518bc1041e4a5c7b98c691e2650d4048854d1eea036c2504137805e51fc016c10b1e4e00bc6ff821f1e42076471c802d195e0984738824d18d20f541ed80331e363c4c3ca861f07161f4c76d402d9bfe087c79081d91c7207b40de810b1e4e00bc02792b90eca1cd43c8803318d2024401683a5015e037c78d8d97079a3c4c1ab83670e3e04dc0af8d148067153c1ea83db1e363c4c019849a83b33c9c10f8f211bfe153c085802f03b239c41268c6907aa0f6c78d8f1300660e2c1b1878f0f6a152a1d2cf21178248fc06d8689072250d41e68f1a843f37fc0858f27005e19042ad821f1c720e94738824d18d20f541ed8f1b1e260e9c5e084870462441c19f8ec3196e32bc1f68920874f156401981eb009a0e34a0492b0874b00bc0858dff043e38e43208f2704c232bc027840118d2024401684bd015e1cdc39987210e724ae405d81e51d8607ac1f583ed17823c6c08b83a7258a0e941a4886e897b19045968b2f01b6037c5e08f1b1b2e08c41d38e45258a4d6c0b681590aee0d2486e4401805e042c1308caf1e4e0f5478d840107da24b210fc55b0c823c9c1338b75195e0e2412e8e71049a024c63483d507b63c6c78983ed006615641b1878f0e72112c10f8bc08897012c07180ba867f042415d8cb7067e0a3a085c02f1e4a042c2258e71049e3b246ff44b79e260d5c7928f271e423ca453d8e39037e013c65b8cae88973b2422541bf837e18642b785c12562520c3b287cb0e4a197c2ef444b9e4a37fc12c944b18d10e5e02785550b824ac43b2844b1e260e5c1e7861b1e35112e3c88573037a0d5c1b387250896198c32986011e51042e7938f25005e2f0408584b71ce20944634803f25be3c842a48619097a0774279c1e503a112f696f8f211ee60f3c1078f1b1c720e442eb44b797823c942e0802f04ba38e425b8f210a9218640fc81dd072e31a401184bd195e036c0478708896f51fc017410b97823c9c79285c1005e37fc2aa8259049e31a473884b71c7207ac0858f210c320f4e0ee8397879e09842798f1a82173c9c2b981eb1e4a093c738825918d2170401784bd195e4ae43b2858f02163c4c1e78f1b0c360e5a085c7911e4a09646348555037a17041ab877b06ce1c9478d844b0cc6194c08583d31e524bb4300458f813208bc77a82cd1a2a0aa48a844bd84c200ba25bcf251bfe093c0ec8e7083bb2f042fd8f1283b30974017cea703b212f40178f1b096e163c01c85670d323c8431581d503ca084c1138e3900023c4c1ed8c69238a03ac13d8caf1fde1d9c3ba82a504f23c2a000c5710c5615341c585950f9a1f3c3b3879103ba00041b146998d32163e25b802f1e3612f47538dff0e023c84315929f26ea09d413d83db1c7232bc789838b0b1d1c0625e84b70b8e00bc5968b2f0ab615d431a929f26ea2f5c13d83cb07ba071c17f86d30e321bf47ad83ff1ea60d6c7e844b7805e3c6c25e81d91d4e3c9c25b8a7d0c9e1b963118078896f3c9c7538b2d165e37fc94f937507b63c4c0198559096e3c840ff838b06c620d495e44b787ba0f2c17f821f01f20a32017c4bd03b23a9c1e683d51e2631a401786e50072159c8e28a7d03aa3c841098e39096e3c9c13d8caf011e03743808fee896f076437284bd0ace00e40ea82131c7207941ea8c69079a3c4c0178ea7096e32bc04780dd0e134ae4380d381015d12de0ec86e5097a159c01c81d5044e0f5475391c51f3609dc25b46e5897a1b261ea929e897b3a9c79284bf0dca3c6c79286c91e42152475386270a16076425e87011c7207cc2b892bf04f632bc13c80e51fde1dac3b387b70eea1654152838b1e163c4c1138f728e0309d495f44bd8d921b943288f1b1d4e3c94790862703b23c9c2e092bf097a38e40f9839701f232ba25ecf271e3609cc25e46e59e4a3a9c0ec84bf0dc7225c95f46c98a161a6653e81d8897b32bc20083ed12a9123612c8c6888eb095475341d99d4e2f0425e8475091a3c6c076861118d247140ec8f2104160e443448caf04e64a0c71c46898046023ca1086a7015d07665e08ea7097a11d42468f1b0c2231a401191c501da4ca471c804d03e21a24793827b195e023c05781d90e6d1a260f8804d0c2231a401180ed0c464cc43b287690ece1cd43978775015e34bc152808f071a32bc78982771ee608a4785461181da0f6c94b8f1303ca0e343088ccb1e4112362b381c3079a0f547898c69238a00a407385cd091a3c9c31b827b195e012c04780af0e6e1ccc3c9873903823c842ba80bb07d609e438c448d87aa31a407383cd1e2600a42468f21265238e4337c04d03e24cc4318c7690e5e019a308c02903ca085471c804d0c0701ac394872b0ece1e441b1852303b911d67538f2508ea12fe12b8c6888eb3c9425e8bc11d4e4afc3088f1b08ea09d471c8d7b1e420ed4954870c896f3c2c49444759782184478d80ed0c523c9c2e086031ee6079425f8f210a920e4425b87cd0fa61d9c3d4933128b211d225fc1e501da4f4c10a8e39266212fc3b383ed0eea32bc15282771e1518465e083cf1e26180c79382751c72155c306cd7b1e41180e7898553178235ec790820b0bf7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4de7928001026e31a410c82230865086609b8c691c72013c7908f25000208647658f211e4a18641318f2684332f0401681e5015a0d8478d82ab08a2011a09bc04f1e4a000409b8109044600d41d0946a826f3c842a48e3903ca04dc01f871d195e0f4c10c8619074a3c9a10cc5710432165473887cd04c61d9c95c8f2687a72f04a1a8391079e3c6a09bcf211c7237fc1e98619026e3c9a1e9c54903ca093c1d28e711e4e17041e9404f9e4a123475384bf1e4a1234753804f0c523c6c30e8f27000210142d485a30b5e142c95f85df0ba610942438614809f12347538001080a16bc79284b7097e16cc016800b0b5e289c7538e391e4a0794027850b195e08ac5e092bf0bbe09ec07f8f271e3617042048032880b3c942468ea7097e12347538e391e4a00040f2846f0c2e18743148f271e3615d41e78f130aa6142c1158229178225d4026802907121012237cea71c723c940278caf0a164afc23785de809f00b400581e5009e09546ff822b178203847be82a4891b3c9400082251bfe163c2464653882a23ba2c7c001044a37fc792824f0b1e39c2300cca90496324a2fdcf892661177e04c91f88937126c7504577871e45240e044019cd24a7463041f38e721ca2023c8b7001623c2000c0471c72100479085771d4e07cc792850b04ae3dcc6348f130dc6000478d45779782142c229cf7306cd10060238400880b0d8c95a878e88033a9c1ab8f24872f1954939435784ae095463492cf1bfd077601c934882b74c9c8464101899e3572023c1dd18d20404023815b055a3c9412c8dff005a002c4e48bf30bba27320adc047020207746348f25005a0d5c0ad4047820207746348f2504b237fc6cc804686af3dcc05688d30bba0bbc85488d482b7077428e40478c2e31a471c8f25005a2f0401180471e4215247b980ad286a48d2023c645284e011c1f1410183ba31a471c8f2502b610040808bc106ae114c2bb8f2518d204041cb8bc086af3c9471c81dd18d210040808bc1080a3b0a080c1f51dea365c2bb811902023c6c657808d06ae3c9a2bbcd9706920aea200c1dd1c7217ec2008bc11b3217ea200c1f91e4219147db83e282b707746348e391e4a10040ad8e390bf615dc5e085fb0ca638e22bbc1c303f23c84322863b0ac23c6c6088f2724da02341358cae880307746348e391e4a18040adc15b0802114c5e0440183d607e46ff8f2108023c9c6cb811902023c6c0468cae82b738e40ad8bc1057615dc2ef8f2103ee197e1988ef48bbf15845c445778bbe0aea0adcb2f165a07ac0fc81f51bfe3c8477a924f0af215dc0ad8d968c03077463482b10bf638e43008bc10ca729f479081f7080a3bd2300c02d001607e40fa8f211dea191478d80e91b2e0d2447988f711de127c80b85168bf738e46ff8ec303d62f04202c16b1b2d0e5e5c48a7d0ad61ada19fc405087d0bbe26691628357052c0d541dd83ba0cfc17782ad1e4a0bbc1318f271c7202641d091f9008200d413085fb1bfe3c4c5e08caf0aae07ac1cb8f2085df0bbc15d44b7948a002c4b1433f83ba51b471c8f2525be00fc7818f731e42075478985490aae0e942948bc1096e0cfc0fb8ef48bf713f49764555a31209b488b41dd8bf638e415882631e4e3c9404c91f9016a37fc02080350aaa3c4c5e081eb03ba3c8432283a71e3517eea368e3905623dcc78992df1e423c948fc83a50aae191c5e0842f1bf9177e1988ec28baf175c7878391176d175e1c5838d1775152e2a58f1c8b272dfc5de824f172d12f625e8f168ae71cb43ed454f99522f4412c8c8a8a9737dc1278e6a89e7322c1278c9289df110c92b44bd9cd2093c6fa44a184f20ca21d4c21304220ea224dc0e3192d05b60b681590925121e3098031038e09e465a442d8ce63ee2197c229069908261978208880315847c043a9a58e0d32197c0ed01ce3182057c0af177203945ab421f807e011c1f3405781ae015c7c24209969603ac5e3405780ae035a0edc1db1776081c77741db841608245d841bd8af61acc216410b871e13ba057c0ed01c23292019c5731b664b0a017c1c71ecd00b6017802d037a00cc2518bc128fe3c8405781f9067502be017802d037a00cca3f8f2109462f040858c690122008c1348e39009a076c1e68f1b01d20e4405786a700d5076e017802d037a00cc2518bc128fe3c8413483671c71042e2518bc107b64b7c94b8f131e42083c0e08e390f1e15c42c94033805a00bc0de8639165a2cbc6ff803303ca0cbc0858bc104d238e40f68f210ab6121c35f929b07521ab40ae8492821737fc0f5833a806737fc0de802d005e042c5e08401043e39c41a582691c7237fc1e5810904de32bc24d8f210ae200cca0d81da8937171c31c855b0aea08c47aa8bd7090e029c1ff861488e3098c946410b9bfe00b401781bd021638e424d8f1b043e39c41a5804d004e0f6c7898559071a0d8c3cb873100d6038c238449b9bfe10060de83d518d2087c94641bd805e00b479281bd1e420e941ab8c68874b04dc6ff803f09e6098c73885c3074a2f041348e390ae209a471c82631ce232dc65780931eee076a1d2c2691c720e941b08f1a874b0f3c1b3c5571e2506f6792802d005e06f4634802f005a0d5e1318eca843f00bc131802c837b3c9496f8dff026f098ca34410b805a09a4017402d805e3c9c085802d0946) (ReplayFast.packedGroup 6 0x4f8c278427d8096000431f8f1b07da12dc05d838d011e197a138c0e10096185c016800b000218dc31a8f1b1e420e4425b872f0ef20a9210cc09104fa07940ec8ea70122000465782711e420864793864f06a30f34278421984e20d820eccea701222f0400082191e42082c29281d905020d447938621036a165446941d98a4a3a9c5e082191e42082c0488001195e03842918f270c4213c446981d9079a047a2dbce7126ea092494b8c688a4709d49ba8001252e148a292c0910a4a09f6139827d069a08449ba45259d4e2f0410c8f21041600b40058caf01c216dc793856f0c4213c415287770eea1f443da85c11e360e441f68525257917061e680008b6f08641b0809087533a9c1b1c00107aa47121b0c27507524dd210ccea701222f045978b2d000215ec2ad821903ca081c2db832f837a3bd210cc0910af60864197836327d60d8404843639d4e3c9c78d86230002156c2bd8caf07da09c44e884030b710d8610e827d06990cbe00085d704e3085410e827106990866000821906c1024604882af0122185c71c8bc1005a002c0008ea703e20cbc79083631e4e4cc43b38775054a1656073861086c738e45e080911d4e0cbc79081f10c2e00b400580010c6e3c6c076911b0b8232ba197c1f1005a002c00086350c7e3c9c2ca8f1a812338e45e08001065e0d8c0488f2103f217e479385fb195e098473884530c2307646344453849a114c6ff45fb83f2013495c83eb0ed23c6c39780e3072212da2fcc26f178207e40268caf0afe3c6c0718391291e12da2bfc00107aa31a45e080db03f215fc000409186c60cbc5e08e390bf60984738826f1e4e17142fc8f1b0c2231a40488b6d1b2e1d941a492c303ea3bd2308c001252e1c746ff8041074e3c4a2fcc00104c239c41ea8c69049a17e22fdc00106c60cbc71c8bc1195e184479385fb1e36198c0f581f51bfe524c77a466387da038c026800125861da4397873f096e02ec1c680910cbf3c4c309c3db18d117ee2fd83eb80020f5463480db0122013496187690e5e1cfca1080bb07120fac6cb8119087d1846000832f0d7e3d6c2ba85c70c2a029c5eb45fb83d617e6a3f8dfe86c70cbc71c8bc1005a002c75381f106c63c9c2ca8f1b0002175e1ea85238a4600021b1ce39065e0d8c75380010b8309ec2c7d37523ae471225bc0011a5e01ac6348027252e37fa1b1cbc11d4e07c4016800b000232bc25b8f2106c63c9c2ca8f1b07aa148e93b929e896f3a9c5e080e103e200b400580011fde140c1cfc7691e361cbc1ea8bc118d24a7ca108f7328690d8e00085c70d7e15d47ad84b680530e240f8839f0b1e3c4c394872b00521d9c3c892b70a460d8a197c2a7065d121e1c8804d00020ed42ab87691e261cbc1ed8d2f18d10cbe24381e5178238e4016800b1d4e0cbc78d85878b2a161c793459581da16ca2c3cea7000209ec9ba861123890cbe0008ea7090e079471c8bc1005a002c1978f21046e475c63480e70b0e3c9c99886211f11161e13d9362865f3a9c00083d5253e0cbc8e244b7896e1852243c2a7090d0d9e1e68366890f00b40058e3903ca32bc7538bc101c2161c78d85031e4216cc7938001213e121c2ca45b38c4617ea2c7c389073e38a40148f128b0f32bc2c38001213e121c2c785958b8e12dc2ba85b51eb618522c7c31b0519161e71c8ea7178203840f280011e4208dc8eb8c690aff4a0c2aac3cd2869121e17191de86a309f41a844458bae121a214c47d23990d8656780130af63ecc2ad85b9096207142e3844525660d821abc5c70ab62f5c284857f038a4a6c35f83570e2615521abc429227e12c41ad84cb06ad15567d986bf088a1ab4359910c8aa7324c1268c8a88eb11d45a5436580520d922a4c61305061c6225fd2a1038112863098031038e128225bc32306a20d343098031014e156c1948fe126ce058493d449b8b8e070c2b38718891b3f446af43f587ea264a243cf1517720e3c7864475972e09345bf40dd88ea0374243435b86b60d742c3447588ea2f42243cc9701be3a8223acc3d01ca3182237c5af24ed037607580dd19490bfe17f828c886716bc2d6808a841308245ce8c3d01d23a82210c5af05c608d2204c48502f1101657b92a315190f4e33886ce874b158ca3143579fa251c2106cfd1227906fe2aa86cc800300040df8275041a00041ab82151e423c940df825d0c923a9c313807886af00040df82751e4a00040df825d1d4e3c9c30e80791e4a097475383570c910d86827805c841b37fc7928475037e097400041db841a197a0dfc001037e076a10cc21d04fe0d320edd46d1e4a39c41288f7f18d106fea36820f257d04de0ed8ea31d2208345ce40af8052008c62f404f815e126c5ce400f800a003c05a400180023c9402781371d4e06fc10c84be865f08a47cd42199e4a08640f28e391d4e3c84313832f195e095407c8dff1782155c210432f805a002c88d80e101ca2f0444b8f1a84333c94753825506360cbc6ff41bfa57e04de02782a70001013e79281371d4e12fc0278f211e4a04dc7538627005a002c71c800103ca06fc10c92bf0bbe03e406c911b195d0866792813724dd06fe0278f211e4a04dc75386270a9200b40058e39000207945e0823b046e013416b803f257e177ca0280d9223632bc13d86491e4e222425b8a4b0b8217e40df90f52905)) (q (ReplayFast.packedGroup 6 0x146420381910d3602bc4b540b98172253a13cc4f522ba24220c8c279122a0a8c0c8432f92da002c52742a58a1e01920c8c919121e06444864283837e279213ec9910016244213cc8bf001622aa138c8af0433002c46c4215a8aa35f41698d32841b2dac6b682051a610616221818480d73fc40354207801624aa081c00b020507ce00582a1054622b20f8c00b279902e63e3858908324e449bf86a0815f0c64005832d108220fc4b480470d1a0b6c14c9337066a25cc7fc90210f02198433486cb0ade02bc3e480b92011076e209912681d703940758b3a83b303a45e740bb81762d220dfc00b1269040e18c890881772ecc5ca40af86324cca035c4ed23f500b65a08b4f049e2d0a014c00b1235009e0258770800302445e08029004e00b41308e7100023c8415d826701fa38e42298c68800300a4000802d004e02442938f54805b00a40488bc1005a002c65780af1e3601ac790839101763c9c1f6861f03b102ee1348e3903f2121a035c0af1e362f04657806b012200b400580bb1e4e0fb408188ef11da100c8504103815e3c6c65780bb1e4e0fb4048802d001641ec4ee40bb8052009c00085750d7e171c5eb8f5f037e1852057c029004e024415d84510051009e0488bc1005a002c0008027017602bc78d940301d2184c1d740af800202bc01340bb978200a4013806b195e0364048802d001608bc05d8f1b280603a46cb8c690376068404a91511ec902ee00080af887a00b2035c2710001009e01480af04ce02bc0148091005a002c71c80bb1e36076c79380271bfe0894790861f0a4e23c2013cbc103ca00a405782611c72076c79392c30ed21cbc05d8f1b009a39c4048802d0016009c081806b0ca623c20edc0af04de00a2081c0fd069502ee5e08029000202bc1308e7107aa31a405d8f210aaa4a4a05dc00107aa31a411283bc815f00a40488bc1005a002c65780af1c72086c79080bb1e4e040c78d861f07220fb40ecca27080628ca081c029015e38e410d8f21041e37fc5e0802703ca076205dc029067602be0f280af1e422f0405d84871e3502ee2bf8cae815f2f04657804b03ca00a41128dff004e02bc7938631257102be6578029221e02bc78d8bc1005208946ff80270002012c0f2824d18d20f6c789838d0c0502be01482251bfe00040f28bc107aa0fac63484711e4d00a65e080011d4e02bc0148ea701222f04016800b0176040c71c82811e4e076c790820b0c4227220edc0bb0052040c6cf8e3882070244016800b00522f0475381f1119e271c4e480bb02063c6c20780cb1385040e016800b0206233a05dc0291d4e02445e0802d0016000405d81db1e42082c4e486211e4e09d42db41db817600a47538bc1165e2cb4000857b1f6607cc0ed8f1b017600a47538091005a002c00089c9138e233c311840f1e4e0d5c4e141db805200042ad80bb0af616e47d98b2d165e3a9c5e081db03e7081c19741db80520244016800b0862233a05dcbc1195e00a47538091005a002c0008e3903e2272405d8f211fde18ac1cf40bb97823a9c71c81f1012200b4005802910aa00042ad81db0b8e15d435f80bb04f23d6c38c40299d4e2f040008029015f039c0768218805300a40f98273041a02bc78d8ea71e4218ac048802d00162f041c88a27075e00041ed91c4841b00a40f9821504e64dd20f9c0af1e3600a40f28ea7178200b400585871c7102be0148ea7012200b400580af05023c9c0f98f210c42040c47841f3805202bc13980af042a4dd2057cbc1000238e405783671e4102be5e08e39009a000484f802903ca3a9c048802d001607cc79393310ed21cbc1ea83cd015e019a0f9c5c70aea0fe413d86150506152424d8387104500a67538091178200b40058001195e03840148f2103e63c6c315839111e2289c08f83db075d07ce0148f211d4e32bc0f2800103e60d4479341f383e609d41d441f380523c847538bc1195e03840f2802d0016000471c850306ce3c6a014c1e51d4e00a479381db042a07cc3728f1a83e71b2400041db9d4e32bc793800117820384016800b165e2cb471c85b31e360d8c2e6903109fa0f0c17f4029805238e410a827526e900a62ba80010b8e156c657802906b602ec0e3854717ae1b3c1e98f531eb6128430a40bb8002163c75340299d4e15d400085c70ab62f040708091005a002c01485b50752071c5eb84fd07aa0f341068031206a2092048c0bb055e02ec0488267178200046578271012202ec12e8e7103e602ec5e0827d03b63c8213ec27d017602445e08b2f165a00042ad8fad238e37fc100832e83e72f0404880bb04fa32bc1528f2703e63c8402583611e360e443a48573096d0d8613e80bb1782024465782a51e4e07cc790800107aa31a401181d883e7012c000855b16ea0e2412e8e7101260d8478d83ed096e07cc225436181260e2400083d518d2508439585c516d90a9605d8269012109f615380ba84e3038c06d8219877e3c6a0eccbc1195e012c00083cd1e2650d425f40bb81222f040008ea703b2086413881fd041637fc79092970af618d431f8c691e4e3c6c10480bb195e09cc8e240bb8ace185c025808f07da02ec3a087ab08de10741c485ba84e308640ec809104e232bc1408d9f0c9e09cc1d442718432076430b8ea7178200b400580e104e23c9c15287770eea1cb439c827d1e42) (ReplayFast.packedGroup 6 0x410400580c301e616ac447806b0da6229c5218139019a42d46a48a2c81e7061c06180d902964104286850f01e6076c2b48691113a0a8c81e84ef07f615f42e841db81e6030c01b90410016223c52681db20aa04d49fe40f3a082002c079911d080603cc820850f0186036444e80b7083650ac90140f3818600dc82084eb0016290c5268497083649c428840c3806e410400580f3030e030c8bb905509ca4474022813d111e09e447b40c38b56030a079c0372082002c079911d064503ce820800b01863d3446f8a0711e9030e01b90410016223c06140cd81e6278a01bc0cd07820ddc27d803709ca1b4c0a588a1027a1d8a1e0c003267e0cd21cac139234d03ce9fd85ad04de41a2066d22f066a03640c390410a1a13ac005803108e214543e2874b06ee1b4c1ca83e1095213ec0bb89e3064a3aa43f280b7244202b407980cd0522117c2f583c110310f8619a800b20820364238837709d614543e2874b015a278c05b80f3052a1ee43ce8003064a0e543dd859b1f9e00c40c383e107ca41e468343e58da6488400589c127ae42fc51443e1866a002c82080d908e20ddc27585150f8a1d2c05689e3016e03cc14a8003030e1b4c1929221072a1eec2cd803113864f5c85f8a34872b0cd482080d9001611c427585150f8a1d2c3dd8fcf0f721e744f180b71a3628cc24d8a2686ef1c1414fd04100d60c9414f432fa31e278a13cc14b035a4442035d041001627a4061904104f21434005806b030e278c91780b7006203341bb832f146e145c3dc879d072a1d8c51543958886341c1db84f928161b6c271437793c648bc01880cd09521142035d04104f2002c4f3904100160ddc03589de86ef41040058a3f092e47c2061c2792082002c1bb80c3112202f605e88f68187410413c800b10d623cc85288f4817b061c0a581ad017a1f740618f430ff90dde820827900160ddc191406b8d8601aa1bbd041001621ac47988f5108a237a13cc1db096a41040a5850d09d6002c13c83e11122294c0c38a0714860e5427c87ef147210a420884ef0a2a0ddc3dc87bb13c61e747f880b7019a0fc481d84c11fa50f8613c81db208213ac00583e513c648bc1f080cd090e28dc20885150f721eec3ce8fcf0ec64104917800b146e278c05b84eb1456126e9958d06890f0f944f183e1019a48bc25a8451a0821d8c06c84eb001611c428a87bb1fe24f1c84743e1a082002c1f0933f14810f86503800284f3076c820800b06460f94820800b13c621ac47a8a0711be0334361886b096a410400582790ec623aa13cc49d278e09e219ac00b208221ac46c41db896a4104275800b07c2278c91780b70062076c5268a531472480c50387b90f76290c3ce8ff1019a1d8c81d8a2d0cba4edc47141dba45e00c44f180b701b24104287800b066a033492981db146610449d541db93c602dc91780d92082002c90181db0f710cd600584030016480c20d83350f72449c361844f145d100e51e8a0714950f86820800b09d6061c4f1922f0b9602dc47688f708a223c2067c4b3019e10bc27c8369206e100c1f0939b0fc911c6866915a86631dfc198446fa4fe35fa236c29106860cc203ac005002201d2231c44324c901ae28b806b0f75114e253842d1a9e21d2228c5f3081e20e20edc8d900f2076c4ee433186623a9a21ec0db0d1106f610e81bc88070d7420140cfa4be033a1f5c25707d506461578190804f038c013410b8416042a13ec1b304f910b6347842c87cb151423141a383460f921ccd237073110a6241884e833b005c0ce441d8522301a201c60f0b31033e30780ce82fb1b740be43f9859e39ca1f5cdad0eb90f4e34990dc877f487460b42df80160b7a1dec3c5260d0cee18c833a87534ddc602439f907a002c442431d863a27821bcc9190016266a10cc37904310e4e05f8a7b17690e1e94092e310c61a5a1b3d2e31c9a4a021abc35719310d8e6128c45268d0d8621b864d0c9e16749bb43578ff63e0c4024351986e09646e4434b9326002c489433b8f0211b44d59005097612e497d43359482366c51b432390d623da18ec00b12610a966788eaf089a3aea151c1c9038e1b5a13cc4e91fad086625387f9190d067e1a38da6832f00946d141918c120c8c91b860921720c8c8f28329099a10a20a2c323199a182491b41259d7a36e473f40b998ba3a7412b8f06815f08b435e4047998a52646d3402b89ea510c9ca802b0432011a015c04700164e54257929113ba00ac02384af09ea146420380b8805702bc023802b095e4a4427a906122ba4e547ab86d9001629244ca8a2714661a4418e40b9824a4e5427a915d028a011a057c2a5008f4e544948047005613d4a2180af220222e2057c047005612bc94880af2202255a057c04704f200ac27a84af0a32101c830807901721e0415190251269011e9ca892904f213d4257929120c24e54a2180af008e22cc45d829b28ed02be03c892d033e24e2015c02b015e002c27a84af0a32101c9489061272a510c0cb40afa72a13d48ae814500574e5449484f5095e1464203929120c24574a2180af00f2242416d802b0f0222bc49680b9a1ae498ca3e40af89ea12bc28c8407252241848ae939528863d5c0c880af053602e445888b3072622ea05cc2db00921e143e380b90d1a067c8358944815f3d5c27a9443272a457425790612522))) (q (q (ReplayFast.packedGroup 6 0x2be47d04587885601d41b1857f85e637022becb0b048e2ba2226c42b00ea08fc1b183db07ba113424d9275269a15be0da8d52889b08fc1b1945f036621e41238e151c0a113466b442b80ea0c847db91ef23ae4d6421581b310f215bc124857398fa205c637456f9d02339c2268e768ad32bdc5858249152501d603a82a724ed01d61908075264a37040cfcb810f49061670a824d18f901d619084f900ea06149a7842b0bde3edc2e68568830b01d427c93590ade061422b83471b12067c1678d42830b45f40c285ef0b9a12ea2b7d35900ea0be42b4c34728a5155663b85059c1a093473d442b89f2319492d846480eb0f6c190807524b6126a03ac3db09f2110c1a38fd906420e9496e85051596003401e84f9023a10ac9448c0f00e915261248ad488072e0415f8cdb19ca0024167920d198d07a6201884303ea07a22a2ca8915a2094c57843f9980a2fc4379823507f20b446e5454384922f622a0c2cb1b0d14fe29f8c3506b211346c9453f8496094461d43eb8a7e150416183eb19b115066e88c268a7f2f741258251058630e229ecceb04ae2f8229bcb5104ae2e9a27dcd650a5e0b0c27d4425884a14dc76382cb1e0914de21282d105863b92297ce8918a2092472e441d883a349a0d4c25104ae06a472b45278586314227dcbdd19c510966928cff058a3422211d38314e110869bd8d2705e610761618ee687fb0b447074019803230121dfcd0125e6006a1cfc3450fcd0e1e1a18dc081ef4aac20e8ddb01ee316c1648c0886bb30fc93c435b9c2e095c60d43599c9e30ba142ce231d5e155c75b4235877e489c6eb41c9849a37c20e2cd431afe0b246d341b98f8245ba0d8c1f916f5047608e80bf10b10496441882c823b002c41840bf9f1e0c4c0928f8f03620ce408e81c3038a02fc429412583863e3c0d88339023a071411a853f0a6206e42d78124836304740e181c50362072421081b990ee150c2988681037221c20e4c1c703860714429828506c603e40c141b9838e070c3338ec11d02091c70a41b1823a14fc29881258bde071c0e1887700f21774092411d9f1e14fc0e1853103920d0c43b82af0bde01e42ee8ee71e0e0b0470840f5899a4912018c00d038e47da00ece9d1cca092c7834013836a0c4c29b400d9066004c00684fb06b212a422f8135003a03d401b8848803b03d400e849f001a00c41ac89b3014a02b481a882081eb0034211928b10cd0036009800d19a901c61c38347094100760068872802720cc005885b106600ac0618866801b004c01884250a8a003400e848f06b500661a38bfa8027108c1ac801322ee44b4053829e8027006421182e5002647fa00cc0130a4e003429e852f0bde075c5fd811d0fcd004e006801d0032004c03881b1035e0e7a038c3fd06ba06e4293831300e2209c07a883c80e30d648bb800d003a0064009807087fb0d74293800d0a7a14bc0eb83fd0bde1502038c0c300e115062a08347070d0d761ae81ba8a8330ac08e894a86bb149c018835906ba27f21cfc39f006e01c2293c00d2899108e006801d0032004c42d800b00e10ff601884230c160ff2292c3d5293d148e247811a8a330cec18c8f508a2b0cec86a4513a872350a19bc40f0a820cda288c6c30f45140e121815089eb1e043c4879d204e4aba278c413081a289a277caeb1662081454244ed92e213ae005890689cb508c75f8f370c563cc225fca9115c912ee9658aea89730b2469a4495a4ee125225bc44309f202cc9d144b384a2395a252c94b074237e224acf7f18d5064e36f84e91b2e12dc24a84a5272e16f43dd8da11f9e16fc0c0819304ae094c2598da2896f2b2c3a78d4304a609541238bff1b46358c1ee82f9030912ce93b8d42896313e48be411d84c6098408e44a19a86368c12c8bfe893713e4093448f81961e6a243c079082a24aa23dc5a326ad11c6349943c88a34c9ca2044039c5a2e3c1008db687f74e0c5388a6087e7189475143f18b464e3a1f2c3f30d7904ce09e813287c3057ca0543c18d2612c42d041e983d22e1a03bc4b500ed0ede23d848f02f50dde6c6862b1b1d0cd617289ba86030b844db429f81860192106c03700c9082e71f81f91e5907f6383830083cf08340fe8b65041634ea0c1c1e7053e50ec0c1432f818626da191c63f0a010a8e5e58bc3089a2d8a0f3c29f170e079c5c7429f974e50ec6ec4279a102457a0ffc52d057d07f610681ff03fa2dca0edcde10ac23412079c40f083622ca066cf9d0c960ec2064cd33058634d2061c1b3092e01ac27592710a2502f6008917280d706cc03580bd23fa00dc7b088c6817b06cc8fe81b3006e01ac09c8fe11196206c40e849723e2232418984b505ca0c6c3ea865d0df61a1c35c93c5074a413a035c1b323fa06cc035803702721f54335898680d701ac18980c880d706cc82b8037a45e0f0428684eb017a03cc20885150f721e74820850f01b200dc44e80b703b6030c00582a300d6033c06641db878200dc36c8187088614341db84f909c5033668389da806f02f406c81870782030c035803720821434005888f14a20a7c51c85170da605dc3dc83b70f3a0cbc0678a2c817b00c41e0806b006e410400580cd111e02f2079c00b20822772061c3352082030c2878f4d113a02dc27580ad00f2106ca1440cd9e9a2362061d041001600dc4f4406b806e) (ReplayFast.packedGroup 6 0x16bc35d84890d1e1a4c2114087809200ac196831d001604749d6893903e20cec28a83330b1e0a6c19a807880930124005832d00560c7449c851912690126005832d0056021c18e893505b60ab434590d1278601e44968049081e181a156c00b00560cb418e82db1f9624bc08e83270559021e005832d00560c7449b8935093e4ed43de8fe30f8e021a1abd153129d0c66274831906ad0dee985837b07dd175e09e801e851b1634319428985120bb414643318c120cc22e9d0330c3a1c3a2e8d2e517a6036c62045cf8ace3e4a2e0c2a903a916fe0c386f31f464fda2dcc5b912a6102c4a445b9882a103c4a245b7986a3aec1288c468a7f391c297825118710a9629f82a483cf14cc1dd81e68b6b3edc1ef45b398aa2fac1658c7c8b4f33dc74782cb1d8115be7a0866d26f1151e8a88e21000e13e46074531885601c228bcaf715fa091c56d4503821243121b2c365291a1e3a25bcb2f1f4112c65a88c6f1846155c63b415b9ee649dc7bf815a892b009469e448f91a200dc456448d9b2234dc12a8d6888ff19cc33d81a288e7174c090400d801a140a233c00d096d1146006845082a300340a840c7801a031a13cc00d04f1114e006845286c300341b04191801a0642230c00d091900be006802e828f00340a3444d801a21b2069c00d01a5068e00681a2833b00340ce409d801a02721ccc00d0731109e0068426885300342144423801a21d21d4c00d21d10e8e0068e82872700349bb4371801a46ca1b7c00d209d0dae00686e886ab00342fe4329801a0ca21a8c00d0fe10cd600693d6866300346404323801a406a18fc00d0b4d0c060069440857300342f342b3801a0daa156c00d26310a2e00685ce83cf00341d141db801a3e420dac00d23a1064e006916a831f00343684171801a42320aec00d1fa105160069080826700347b34121801a151a00fc00d003d01d61a18074813f4bd4871824f06a101ae5dc861f1775004e00982e1036a0acc6a9405980ca2592009c059123601ac03c80590242027c00980c3014e0cd4966849f006e0b5c28b83310f721eec3de90051f9e1f1c35186a50cba188423081352206430c8a389788243027c00982e500d601640da90411236030c09089d703260cc2090c06b00f201644de809f00b2246c333836f28ce201204fcde90026016418040138026027c006806b017e079c0da8473055a0d5421587e6813f027c14f81da813f0ab40da831f06a501ae15c8437028a016423f809f01b2063c035891a813f02fc006860f086e0ae40da809f08e602c40909115091e048a090c00d05ca13e4800816502ba423423381890265027e00684f90c1e12a4221843720020ae40da92d3024201cc145809f02ca1d3c81d84671f324e6c8db8f91028e4c9c0b88031151e0ce4188409f836a4b4c03984370572048430781e7013e29ca0c7c0651249027e006809f031e00c2145c00d09520ae40da8d4705ca353c9a5842d01020bb41d4428185da0bac62141e7836a02020edc91b00b30ab402c41318a624f5208dc4b522f205cc0bd939d02923e5203bc00d021202cc1b840598b660c4c2b781e5026249dc02c811d05ca0c8492d807707b6126c08d800d016202cc0da86d91fbe11340c4908d0282468a03bc07700b215bc17281310642496c0f2927706c617342f785650936046e14f81cd0646385203bc00d026215bc17280590642496c0f29277036a16cc01583390236047416b86d90e2e1c542e3847d21021594258870b036607340ed80771c19076e0e680c30efa108c53582971bad04c60988367036a01642b782e50262079c08d81e51ee647d49af8d9903a6126c29493eb03b6299414b8ba71c4a07e475c41e783ca13f43f38f7302b70bbc9914131801a079409880730b6602c40598f7f0ade04747c881cd02b60bcc00d4131836a15bc02c81e51efe0b940f3811b823a07947f285bd010a44ec98d947b030501de0f2891f12d216344a6405982360ae424a9375057207940da843700ee048c098828100b22b3c3274131857201dc24a818280ef0e4c24a811b023a01dc15c81e5036a01cc042931f051604c4144929b182904c600680b1211a112405980731f2210dc15c886115c2056c32882f702610a2e576831b05150e4e24a811b0725125608d82b903ca06d424a411b82360ae42d9c1b52459046e15c81b505da046c1a94323836619b449b411b85f60bcc17c811d057207940da824302b6046c7bf8323086e048a191c00d01fe09cc062827b14f219347d0844921d1046e15c81b52602046c139827b0b66079493b83228b6707943248fe506cd056e006816502b50e4e0da82b914e501de15c81b503ca0b9403b84b51a9e0e4a16ec2dd13c916ae61582631295117622e8a251462102c52240c98b561fa406445ab997632f41608cb28b4703bc48d45a18ac64f622cec42b062916663ea89248a9300ac0058549138d16565c08dc08b0f06ec2c38d888b1f24a416c891a8b13376474e82c11d1d161e0dd846e8a93002c00191fd12e1150e5918aeb05822c62201ce09059e3cca1fdc549150d0d7601583fa846b2fc411a835d05a20b3c5c084030a863322226c48309123e82215c075064210ac689856324b6400c99284a70b9a13e4393836307b637ac56185c916b232e4944442b885611342c38dc10f4a0bd417b82f31c42)) (q (ReplayFast.packedGroup 6 0x29d420e85da84ff1a6c0f28cf105c6185c2d785268173486c8fa828506b6132c7dd84ff0a7602e416b921900724ce413f900309f601e4210823b04ea131213fc3eb23ea16bc30b810b0d360a140f28fb7243609fc68c85771a3d09fe1f591f50b5e185c085835b099613fc32b806f0ad61c4434d81e51f6e4ce490d827f0aee2a945f18249083a337a13fc10b06b6132c27f865700de15ac388933924361754553841c82170d6c26584ff0a763eec1f58285017247d40f28fb72672486c161843d0b22042c80184cd0a5e3b5c0738ccb08423b7a085d1f5243200e405c82d707d616bc11d861724363edc142835b09963eec27f82c3087a164432b806f0d36079499c856b0be609242f382f904ea09cc085827f1ba60f922c8c69b03ca3a2474282e30c2e16bc2bb8e86887b0d6c2658fbb243200e421e8b9a89970fac7db921b18c910f6037856b06b61c44142921900724ce47dd84ff175a29fc5a3865704922e4c20ec2f904fe138a037c35b07d61a6c05c82d723ea079490c803900423edc99c921b0ad6132c19a92dd083a0b8c2d783c304761774161806f178e2e6c5d58ba9168e16441248baf04ea2e4a037c2c30c2e01bc74385771d0901be30b85f30492039c2f3827321be237c09c806f1daa3b6464e838d087901be2bb806f07223b4a2f9cc4f0aee31322f3ce5b0aee39622eed1f5243200e405c82d707d6486c7db841d05c616bc11d83c30c2e1a6c0f293390c9e09d429385d50bb615dc66f824917c5176e5ad824916791756670824917c9149e6778b5d0aee33b220ec35b099615ac90d8fb7066a0a1420e80b882173b7c5d68ed71d123b8c0858c9e86b70fac14280b905ae486401c933923ea486c0e186f30a4e3de427d85d506b5149e37a86ed0de60a1405c933924363de416b84fb0a4e0be42718b1305862aaa293cb1105862aa21f5d21907d6183c34144cd8a4e2f9a1f5c02b0cba176c18981bf148e13344a089971b760604a3c8a3e850b0a141f545db81720b6c01583130b7224a46dd897b270e277a1f5c5d901724ce490d856b1ef20faa266c941006e291a142c2f301724ce490d84cd04ae0a12266c2d7250d0a1662a82c317d5087e1428ba48173177499c9219007247d410f80b9042208a42ed8fb71d72133475845dda672486401c91f5043e02e41088229174e176e2ed85371791176e7db85db18f6039c7218f3527da3caa2edc25718ee31bc12b85d18aae308a29ecb05160e138a266c5571c4911ee61b824b18f5115605c83452672087c204cbff1b46095c6b940b9a672087c05c435b88f60572190c53d1a110c3e23b8408843f087c7db921b0de60b8c187827fa4363edc1719219007247d4190827e81d74b9407543218de60c5419e921b1f6e0b8c26686f3243200e48fa84f907a23eec34183110b5e4bdc13a864e85c71bcc2e8832118ca4c9213fc6f309f20f4434183150b5e0b8c97b864f04fe0d4a10fc4cf043e1bcc22a8321061f115432a91f5061e4664341435984960d6c1ac8c310aae2d0a2e9c379020625ea10fd219099e137c10f44738aea11ca2e8c6f326aa400a113c2271b310fe6089810707f116e64f080371251166e0dd8d408b1f163c16782c11629163e57382c515ad0b2658f82c915b113a62ae9350852713a414945199da23bda28acfa31aa25222237c46f1b11144628886230c523cea288cf2f0c3a3cc2262c4c50a223a5c74482c319e114462888515058633cc30c8cee8a2b3a5430c8e988a233a2c30c8e86898b131430e86271a423b841618f00898b3bfc26282c31a3e188469144c59dbe188477144c1896a1ad225cc6b108ae1a0a072c0e501be2d1224bc0e30ba107665e980ed03b1121e379812488bb372467382d31d01053e175814f057d069609782f505d6069210ac21525b2330a211c9070092247220ad41115d20b2459b440f9b0e12e46ba440b843235da1f7c00b000628ea1bdc20d0a910cee58c8aeb05922ce219bc3d10fed0cd632c8dea86570cac67b433382660c42196c125063305840e24125824a379418c8ee8864f3c246a143239c1234741638edc863b382479982d31a390c661698d0286130c24518841311dd0c2620d840f11d90ab68fe80028543117400585b8843300ac22e804900f200ac15082190816267a150c415081e267210cc02b134a0124518417f82fe3dfc01282f30a2507c65588a9b058e2ada0f7cab3153a0b1c55c417f8552009417985df0a2504ee09d8dc304b230c209dc24f04a2304a043c2a905d101260058049096a021c49b81f10db23fec02484b50016021c49b81f10d221b64015832d063a20bc03c817f062e1c6c9e185f1125a103c9fa87b90f761f143ce859b0f164e3448d82e703de24bc3d1856f0cda48ec26086c70d8a176c833813b06f507be015832d063a0474191821882ff01e402484b50016021c49b81f10db200ac196831d09d207bc48d858f05424e3480783370eb224bc496817f08c507be005807900560cb418e8087126e13a40f788af009212d40f882e7055a24bc24b87a30ade48ec84984c5026a18a444f9200855b1a44015832d063a0474373821980f21a4400589f11256121c24e87f50f7a1e649e18219125907c6015832d063a002c08e893903e214542888ff706120c64361914505ae163c497865d02fe0ab42e98078855b) (q (ReplayFast.packedGroup 6 0x12d417383f0855f0a7414d88d8830b061474042ab842629ea149c49108fa43148a8817884170a8403c41f989e228cc20c8a228363353c09041459eb21c542e38144834315242114061a64201842bc9446828707340fc40df80560abc15881a1004a050c06f85e928da097c13081a682870aac01280df0ad6050a014c0290119050e0ff87d702850686015802505620abc2c5416f994e32445ab85571945050e7678f290596345209dcf211e2638e42ab8bc081bf009415581d326860abc15585a281ab009428e40d1860a51b205cc30528b5014e16f80b8804b0abc155811d004a014c16b831501720dc42f085ff0fb102e616e89b0816f009401582b1055e16e40dd4081811a06ea029c02500560abc155808108d202340e68df105560abc01580250102023419282b1034e098406a826f04ce11a428680b705b241140b5816f01a202e424e80530b5a0ba2029c1cd062a1b4c1d983af0902014c3ef802c81a30734321864508ee00b205cc2ab055e020482282b1005605bc19281a7034205ac012808d039a0354068826708d2143456f814305d21abc3568bde811b02e44e34081855e0ac401280b705b20aac04085f10c72098c134826f0c7a182c31d808d039a04ec10580df03623dcc6cc8f7f0961082e704820b1b322f1a09dccb1191e32541288f7f17a9023601589c712e20fdc4e14081816e009401582af05560a4c0468081039a271c4e589cf27f22712040c081055e0ac40d8408d8822023432e89ec811b0aac15782b1004a02dc0408293081e0e540e6802b05620abc0dd859b02761bcc0464395938a0b641ca802b0bb217ac4e3856f13990e5601589c709ce191c2d689c10f1a1eec7e783951239103e1498081055e0ac401280b705b200ac15584070376350c0e689c7138a482421141f99c1a36dc0fc8b8685270abc2078292893b3b3420b9140881f229c18a429381020abc1588025016e00ac1558293081e12740dd85eb1b0912760158df1039a271c4e589cf214a2732207c02b062a06ec12182f30192103c8a884978de61282149c2af05560ba2040c2930101123e77382cb1a4d11ae72f8ce705963a02149c2ab05620abc14987d71b3200ac0dd91a285b3060447b4293a3ea51fc26082e881030aac01582b1055e06ec04040b7a1a21042046cbfb17da34f469f8d3904c2097463f808d1a59009615782b1016e11a401281cd0363350c01581ba82ff04741b784c0827700ac18a81bb0da62acc2f5854702fe34f2012c469016e0b640e6802b05620abc0c383150da60c940d3826104ce09bc188813b196e1c742f581b108d60a4c0128477839a191c1c1888714ee07e4566446b8bd641fc35786590aba183c34241b1839a37c209dc469016e0b640e68df1055e0ac401580b7039a11a419281a704c2099c09d8315030e06c488c816b0bd60a4a0d8d495013d04ee2ec809e805b0a4c016813b04a206c46d4446985561044227c4fd02b510461578314877b00ac23b40b7801600ac15589250016047401582b1055e0aac1de80b704de113c06a8315091e248420884f5266e17ac16b82df0fb20dc2227c2ab009213aa1dec00b05620abc15583bc883f060446b43bd80561b84211438380560c541de81ba83db140415882af0c72098c304826f04da18f40a181ed0a9607346468b8301c60d920f6c1cd03da07e4015902316c907b65bc8c8901c607b41b2c18111ee002c45d41eda21208140f68b8a852736d470581f9170900b66098c0103f200b20ccc347062902ee6b28c2918b23b247db80bb1df20e3c2a681991e0a47d41078e2b0bee0ed20cccfb71df2153432e81990fae07fc2124199871e07941078e2b0ae23ebc2cb866b06c902be11880ae83030604138831311cd060645786c3092e113c46f84a9006e22f40c082930eb61eec406838327ea11ac234849d0332456446d83ed0be2107c46e449780561c1423bc06511690eb61728497085a04748cb867b084d0c3e0da830f16ce0c3c01f83ad1e710c3e0da84430eda0c3c26b84c907cd0c3e9ac83ad09460c3a1d8c24502410eb61d682211efd0eb61108443036a1db426b84c924ee0f9a1d5c44708920afc1d541b59f6e06d21d5caa916660b2c58841b5890211dc0da8f7f23aa15847a441b5875610bc0e184d7088e1204264847707ce483493b8039076251fc0da85e523de15a21d5c48108ee0eb453e83aa8a77039c9f641f183e2475c29d41f195622af4710831503e22a6c17982d3004a2b143798ac08a77177c0128ac08a5f0d1453943fb8a8a0fec12682471515149e93b806f238113fe5748aeb09c513ee2bf929e89e7333c0968ddc899b48342da44858ac646bc7d040f3890a03cc2098952890b03cc45a42e3890a120422482e2899713cc65444c58aa62f4224bc4b51a9d07fe0e881d3001207fa239c035007a05ca19ac56307b60cd221ecfe524ee1922214c6d3277e48c20f3c52b03cd00360e3800c837f0b6c0df4019803230aa210c227205110760e3847287330aa41cc43e5891210a2171c061003d0a1660791f884ff3dcc7bf927707c5076656d8b2904aa2bf2085caf71652093c56d40eb96a635ac64280e116e103960858bc701ca03ac5aa410b892e076205cc037123901be90d856b243247d499c8fb700720a141f5835b0e2201bc26584ff0cae042c13f80b916c2) (ReplayFast.packedGroup 6 0xbcc16f4251807248320d0c1a104a2330c1618d7c84a30b141688cba844f076c199402d839a00b20c0c3bd030215bc482421f80562272032c06504f908767db82ef043a0b7c1138287043e30741288e4f1c2e39442ab8b90850b2bdc1428efb055a092c1d542ad9df62a7c58482cb24722bea142caf7180a383c71082f105a62b8c1258ad280cb01940df427d8056019406680490696245c1bc827d0ba61fac7a34257861e0a12066c257128101960058065055a0332177c21d0b6e14fc16582ee834335d42a08cbc81df03bc211418d824e30b206ac1270319028618a86ed0dea1bcc2ae817d0642028406a81a106020c441aec10d032d0c46379801b1b7a4bcc1668de31aa20bc2180c32103420bcc17c82a909c6020c2c48233078a09d428881fd8c9a01e20d0c2a906cd02860c58c0f09c6028404f417d8886422206ac35d23d20c5437983210dda1bd406a81a11f2a04ac7d240d58aba04741b3809f05da0be40be827901aa0e5c0fe85bd06fe0c420d0c35d23d20c5437983210dda1bd42ae811d007a0c7c18086850caa2fe41ce8085021a2ed40d0435d862a1bcc19086ed0dea157408e82f505e6196404f868508863e94180c443219212a409e813f063e0c02190c543166a2bac17992e6860348542748fb108760c02188c13f0bad04b609682eb262e1c5212bc02b0c5a095c4a143098a1a0c22164c2c91b790c2601581bb158e2acc1678aba837f06fc4944257a7f224f2108c4250422095c1b58dec85bf01bc6b2821d06b90b261fe82f084230b7c41441df8b1e077a0f0c95d001628fa0efc2c9161d075e0bc8113202501de003811d22a2043403b41d185ae20ac16882c519f9010e14892e3008611ec634806f1f6e31f40f081df18de075c2b082f318ee31541628c5d044e08442e88b5080870a4412b82491e4a39fc0378f3d03a2010c179848e83a3095c7928fb71e560a440378f3d049239fc0eb81d10ac20bcc79a8ee7058a3c1c1138211179214ec72141df8086077a0f0c7d703bf0bcc2d940f381e6002c184419985360c22038c31503c202ec0ef8199068a47a41df81df017601c4152c0990477004c8a841e1835202ec0ef819905e60c546028013269a3e8a0d4c0bb062a0d142bf8315068a02ec0ef81991c1e36f4167801a8177077c0cc806f1f6e0c541a2823b062207840d981a9054a02ec12b82f3084906a60cc81df062a08ec18881e1068a01bc9bd86b703510a9615282f306d61fb4190436b86d60b441618e8c86d733d41628ce886bb16dc16882ef97ba33620d4c0c303523cf20f0c23b06223edc0ef831505de0cf41a2819900de13e40f083e708ca11f41dc83bb1f0e4dec38a85290c2a01e40d4869728623cd211dc3151f6e0664037811d1efe4754295852d06d608ec19cc49b018706cc1ae866d0cd6030c4b641e189f2078211dd1d5062a3dfc0cc806f0ac20d140ef835904760ce479e423b8bbe09d4083823a86b325dc03c433980de3b041258e80862306640ef831108f63122188c315068a066403782f318fa31741628c5485bf0b7c62982c318b50b7e16882cb1895054682c8150843b3edc03780bb043a2f74125940718da31e41688d65044e2d3c1438c210aae31d416ec2291fc90a1e10881fe843b01bc05d8fb7186630d45ed82cb05a2309c6b2822703fe08a410883588177092412b80ba83bf0c541a2842a82d3138c27f82d31559035e10c8322819b00ac4c9899712163d8413e40bb9cfa035c6718f870a5a1f5c9bd8e79019a02ec1628b811cb903367db8e75044e03345cc40d79f6e39d416882cb1cc639741138b9903fe033611482111cf2155c70d405d830222ea02dc05b0dea1bcc08e92ed243605940b48161208a033406b81930d5e0b9c02e84a08323037c9e5405da4ea0644277805d0285035e066800702c241140b2805b24361bcc37a92ed092e388401e9151185a035c0cb86f30dea4bb437682ed0242098c12e82a91fd607f40a1819186f6108a090c0ff25c2048c13d80790a223af475f861b1d6903fe59a8b0d04aa2baa06bc05b01be035c9c4843704f6048a066c16100b6486c37984a100b61bcc37a92ed0cf20ba408e867d027e04f433a816102ae05940cb8099048a007c8a8812103be03141c2405b80b61aac357940106290176008844902524d8202dc68308b246dc7da9355097204740b2813d027e016c80180cd062a0ce41a1805c819b00ac18a801305c246d406690fc80b70c547da8683027a064402d855d0d0231cc09f888d01be04740b08443236e12e419c82e117f203fc121801f06020dfc31f8ab48323037c341813f236e0c5419c805d80260b848a8800f2356090c933405b862a1a0c09f80df023a05940b0852302ae110c8db84b905ae0ce40c8845505c23e6407f8243003e4b24249805d00b61404261841e81ff037c1fd8c0500ba0b7414340d781be1bb437982df0c921abc06b811d05d2037c324859f27c20ae206bc6f301be0b7c324855d0d5e19343768e21000e4bc493a87bf025603fc34f92e1085e14342dd80d7043a0a2207fc0ff28f60a2216fc6f30dda047430285ff057205940b092750256001c0c680df22a20c4421b941285bb17fc302811d0de6158c9b787c30cae0b7418a833906221354009854685bb4d6406f852f1f3d0b664e3800b12490aee06f82ba8563))))) (q (q (q (ReplayFast.packedGroup 6 0x68402482a70fad0126001804880bb468c8af404980920bec02e935920fe0c5202ec31500923edc17d82ed023a395483f90b50ace0ca403c806505f20bcc176886b03560abc13085a680930bcc016c07f024900a68f493d90f49005658b8ae9058e2ab2008d1d71af60302004c225265d000e0148003002a018c25a8d511f4648e417982eb002200240a48a192692017433c86f30626012404081d70d5e05d460684bf01de4d844d881cd005a044c24a4081805635bc17880ef125204e41f7405d80ba004c18a405d802a000c7d18149001200446a884b500ba1abc28a8179086601c202ec01500c6000c7d18009269205241798d510cb2047418a92db280201c49a683470d260e4c60240298052410418a40298052000c00a81ad034900a60318015000600a4024c3130de63e8c17982bb269a3012014d0852691000e00a80030ad6018c0e940038006005401486af05ca018c08e805d0de619dc338808102c206440244081802a0174379806300520b9400182bb0fce005402e86f300c600a41728003057639248a8851280bb00a4172831480930aec4d7832a800700a41728315002a00a4357811d0de619dc3388191002a1bcc33c80290d5e0b9403184b500ba01e48fa805b0056047406380031a2e0bb404081cd05b213b4211804923fa2712040ce0d1c22006c30c826d1c25000e01580ef12520fd44d881cd19ae04e4001405d802a04740c94029a20200a4009801500c612d408e886b23ea0c5433c86f50de619dc338854323d2032402e8367013e0be412f825d013a14641e980ef02aa07a44d8405d896a047493a8149025600c61e9844c8053023404584b50052353c00a806301be0c6c01881e327d605340bc847f25e100c604680290636037c00a806323ea022c04084b51a9e197408e8031029a05e402e86730cf60ec40fd4031811a00a400a806323ea022c04091e90636037c00a806323ea12d46a7865d023a0174339867b027a04fc0d1803103f5017609a802b03660a7c02e8599052a07346e681f516f9023604584b50052353c00a8063023a00ac72980df062a19e437a86770ce20e8c05792f126de0914192862e8117005403181dd23d2005403181dd005200ac0aa815f208e47fc2c34081805204741984029811600a425a8063062601c48bc817b09164a9436a83b702e600548fa842b023a00ac08d808d08e646ac05a85470136195c099828b01ea0f0419f4029802a018c01584b50116394c9ae858722ea02044f1826703d200a2064cae9162e0b045904081805601e45da858903e60202057c0150de619e4031802b096a394c9ae81bb02f604a493a82bb0fcd022e031808b057626bc943408b80c60c4c038801503ba032400a8063062610ac04581dd011b0c4c298408b802a018c08e8035269a003c86281db0116026c93a867b08b252041f280f0802b005403182e50d6e3f949ce868f033e1adc7f28dc080ff0c646e04027805606ec1934015862a018c22789ed002a018c1898415011a073457580af05d60bb4092815702ca01fc013836316b2006a013c1cd170e372457582bb04ca09ac1368143191e384c35680271c1204441cd903f013d02be04681cd13da018c189802b1432380c03c82971bb20aec87080ef07ea02bc49440ef8092040c1bc40af8626002c05780ef23fa277a077c00b00c60c4c04681cd13da01e414b8dd9057643844bd40af811a073400a905502c2350a046c9ed002a0b5c0318313015e03bc50c8063062600ac16c82d5041a43840468923135e2bd2057c2eb065901fe25a85290a6648540bf407781be0d9a00ac063096a4e7435b90b70d1e00548518594802b0c4c8ce817914fa2e3417982bf07f2005414982bb046a0b22031c4b505ce01dc03186b7216e05e411587a480c701dc173815d0352018c03f8083062a108437986ed050242ac03c8365053a0d9c1908b0b1bce431203fc06300ee0b9c8bd81491f4601bc8f44063835201dc01581e700fe45ec0a5806280ff01dc0f381a9056212d40158083015e4b040dd848300fd079e17381e6835301dc17381a9068e079e8858b688353057403b82e700de0c4c2ce807105020d4a0aec07705ce467c8cc85af09221a3c33f815d06260d1c03783ad264a4b5c6028dbd05e24d3416182bf1a01057615891990906122403b84910cfe00ac8cf81bb00ff047418a818703ce057203bc07f054e06a403b8314835301fc173939d0d6e1a3c112859480ef01fc17384b50cf21bd437986ed00ee06a426f812b1f2a0f9a0d4c07f0dea0b9c33c84b50dda01dc37982b1023a05741dd83e708b601148e5942525fd01fe17382ef035201fc18886a906b608f2188c1a905de1a3c15882e7023a0cca03fc1a905de1a3c15882e7023a01fc18883338d6e16a41a843118912120c08e867902ba050409581e683530b9c0d4815f062106a617782e722f20ccc8cb81a886670b9c17786a9243608f2177d19905de01c417782e70623354c18a42efa39612d417386b908b64664158811d22ee1bd40ae86f30dda0bbc93a8e21007a0c7c09583111f4e0c4c199810f22990cce95681e68623020c0af8cd1077621bc1ef42ef896a0b9c35c86f3056204740ae835b048a3012145c55d05150b7e16f862907e50b7e78a86271d410b2e882876c83eb07d46d542ad8936001a143c06f0422) (ReplayFast.packedGroup 6 0x20400d8109062a140c190818b0da6026c6f384fd0a8e13fc1668aac8103007400c80810212041c0524081803a0064003807f01020c5402986f30611020600e800700fe0202053c01d0032001c03f8011164639946f8824f048e3c1c74e810900a602067cf87a480a70c543778546803b006403f80111d92475c00e8a7d0022029c0408053049639ea040c01923ae3b2499c800700fe020494340a78032475c7649339011a0b140038ee701030c5417b907e80a700648eb8ec92672023416882c523aa14ac294800700220474125862719ce397c18a82f7205a0ae403c40198102014c03f8c5d18320b345f5815f17fd001e03f8053002204740038a9518ba029c60c8019059e0b0463e91390de60bd492e85a108a610aa053c081000f00d400393391d92475c2108fb7011a029c8fc82ad11520c4c06140a7800e475c0088107032d02360088e811e7a092c7604007800e01d6008801b068e065a003c07f07ba0f6c00380298f4a03546e0400787aa01fc08e85631a261bcc21585e3005201d42a18b59011a151c8a884e12736114c003408d820e4d2a03fc08d274a029c1a183450149006e008801b00fe3802052c0110149029e00182e9011a05ac9d28011045a02966b193411ae5028608482ba811b014c0b58bfe811700441b140878022061203ad25d014e4f62014c02923d2029c92e4053814a021c008836301be021c00880a5013e0d8c0468075045a014c7cf808b0f4a09340af8d4280a70294043801106c6023404f8075045a014a03ac2bb062601d204ec00305d1023604380a500220d8c0899452811700446e48e8108ba0b3c0b28e64810f0294040cec90072018e906804280b7004402d86510086018c0408e7f1cae095400d8fb700de475441b852d029e11aa040c04300fe3edc03791d5106e14b4040824b1e7a053c2474081829e169a03fc011003636e442b4063808600441c18af7050a01bc2be40438022010c75e84b31891016e2f5831480af11ac2d982490b4d01263798d130909009643c82a301ce15ca00acb3909fe0b4c5574011802200547cf8048802b004400a8343004a014e189859c802300541798053009200441c3405385da0bcc00a805704c2018c001805323d2021c01581a70376144a029c0030056016c02982a9034e161a029c0531be207342d14063802a47d411082a90446486c176826100ae00ac0d381bb02e5015e00a834706860bcc15391f508dd005603180571f3e018c037801506cd018e02b8048802b015c024809905f6015c08e806f00c6005418a803d1c42454497886f30dea000c0ed82ed028e438402d807f021e041c07f8fa50102028484a83af0432014c77e4081802a026402b831500de4544001805b05da438405091a080ff015c18a86f300de03fc02b8015007a047403192f103b60c54379809922a2388403782fb25c201fc090812304f64e2203fc099002a388401e8057023a018c97881db05f64b8418a86f5063e4544001805b1ec60bb487081470de60bcc037808302ce13a4328840a802b01bc179801500de01fc04086f301fe1bd417c82f305f63e942718cd1078a022c289805705f20bcc04c811d005606ec059845101ad022e02b82f301320bec08e802b02a201e4059832b03320c8a040c2f3011901fe02b83150de601bc17990d1010215743288015086e01fa040c05700de018c37982f30006434404c82fb023a05f403f80b302a2019203fc05705f2026417d8365218a01fc1c18ab525c101fe02b82ed0056193413d81a7037603aa031c2fb023a110c03f80810de619f433a86f505e60bb417c806324a211e46e9809d078a4f22031c09900c602d2040c057062901fe03f808105e6022a046c0710a25022e038806f0a25020603f806f0de61bd407f844305f60be47d290c880ff026417d8057062a454417984590cfa19d4031807900b6015c379844300de4a1c180829b052e26c2031d389083a468202bc07f05f2015c04c91d707960f741ed82f305f6374c0318d1309c6020422f805b0a85020603f805707960f7417c809905f60bcc0318d1309c60c4c8eb8683047602bc1a281ee80c7475c11d806280af01fc046805701020bcc05780bb00de022c0618d2b23b60b0c77440bb8102015c17991e8815f01fc21582f30a4e47a2053c11d015d015e053800300ad02be21684a70361029e03f808d8dee1bcc825405781020bb41a981af002601fc053808105da0d4c21585e905e64d6417d82f902be058c0a980af0d0246dc32a92c9010201fc17c82fb08c613e422185e9011a173408e80cf066e16040ce8057051208cc072863503da107a057c4f90886049c0ef8702814f01fc9ac80810d0613ea046c2fb023a029c21582ed0bd20512040c07f01024d641a282f300b60712040c2e10101022e03f806f0aa24832040c2f300fe49dc1a2851280ff000c03f83eb06ce01fc1f582f301020d1402d85128103026403f83eb05e6004c8a891e880ff0044179807f073e03da03fc01105e60a94031cb8d068a0852008c0030092004416e834300fe020413d806281030c4c3248359018615444544063809200441a2834301024d7c031408180920b84008407f8092004417087d680c7177c204401180920c4c17982ed00c60d4c05d801104224dec3eb864904ea1992008c0110bbd018e02482f3068e)) (q (ReplayFast.packedGroup 6 0x5ee0018ea282ef000c77741758006387a0b9c0031b9d05a60018ea082cf000c7184165800631820b1c003169505760018df482b7000c6484157800635320aac0031c4d054e0018b8a82a3000c5b7414f80063bb20a6c0031879051e0018b9c828b000c64d414180062a6209fc003195904e60018ca6826b000c645413380062f42097c003060d04b60018e688257000c70c4129800639aa092c0031cc1048e0018b968243000c5ab411b80063282087c0031d21040e0018bb08203000c1a740f78006325a078c00318d103be0018cae81d7000c1a6409180060024128809081cb000c28540d78006024206ac0031e29034600184c4819f000c0c383250619031e1dc92108003000c063946d21064dd42f5810d24520002063c003019e1b4c27e86fd2152031c841934d0b7e162a067c0030da642a484184af0a4903360018d8c8193000c20240c780064e5427e86d321064dd40628091165a303c28140c580062cba000c0030002042484140c38006420a060c0031e4d02ee06f80788173000c55e405580064a7c9ba8b2f00ee02e49078055286d02de0018bc080db000c753406784420aea026c30525c100ce96187690e5e1714026806d00ce103420c8032815f0fb422540a7871a3b14a1040a580720aac109852903a902760018f24811b000c1bb408b83760122043c003212d0206001929e80ff000c22240558006486c94f80550dd6486c03f91510006026404b8af30a2e3e8203fc0550de21bac03f921b000601bc0e380b10102112409584b68103000ca21817100010156001921b00aa4dd203fc07f0006486c9ba407f8bd601562b185cd036e0f541e583dd0006071c04c803d22a201fc213802f0f8601540a08189165e0aca02ac655088e486c22b8003165e000c04c9151038e04d423380c500aa4074091407f838e14d43028361236d01de0018b2c80eb000c592407180063c6a037c00326e901960018601192d018e0018f5c80bb000c790405b8006183202cc0031b1d015e00192be80a7000ca36800300ee00ac029809922a202d467d804105fa037c02b810100b24dac0d54059800606ec2464057800601dc04c80df03b22cac8a88cfb0606000c06892e080a7000c28e800301be12940158003006a0242024c0031b2d011e00180df0919010e001946c804b000c246401d8b5e000c9678f251bfe095406f8ea68037000c1b640198006147200ac003243d004600180008013146c001c01d062a1b4c27e80030012475c1e586f30022121c17a80151f4205a459b4011800600241ed801d062a1bcc8eb8019016613f43698e2101aa063419d8fa080130064001801d062a1b4c008907f26720d7400d400798ba07247324003803a0c540088009013e1bcc00380251b8213f425d82f500321b4c09680430936172c00e800300c9010e1e3865a804b002404580190552007404e40078012007418a8011013e1bcc04385eb0976022c27e86d3000e00ac686848705ea05a41dc83c3078e01e418e82a1075e08bc04e4009803a0c5400c80111f6e40d401280090de60f8c013c119032d002600c801d10d60c5427e815b04420adca3f8fb70da6002437c85ed0bca4d6472a804305d6009a021c019000e068408c91a90432074477e4027803a006408e8026804b006400e8315023a010c1ad80630bda17949ac8551004a0bac001802784f221ac03240258022015a00ec0130033001c008811d003200740138347067a0d14189836300c6010c037842b1f6e4d642b385d906aa15440d980250301009e00e8019002200ac0dd92ad0006009c1068315030e1b4c0248053008e0332029c01d005606ec0018027041a06fa024c01d005606ec013820d000606fc029802706ca0a640248315003a00ac0dd820d00060064008933715ea1e240f090271b763a9404f894d0de640da029c02706ca0a640248315003a00ac0dd820d05b6127c99b8af503721e2403c90271d4a014c1ab896080a7012400e802706ca0b6c99b87850f8e127c0dc8079005606ec34686a50b0a02dc02d4049862a1b4c00e802b0376061c013820d06ca000c95680190022016449e896705b64cdc34687850f8e20ec4ac80479b7612a40bb809f0de60f1c7fe4027803a00ac0dd8019004e1b64008931d0dae4584a198f79025a07fc0ca826f043a08a414340278032022c00e802b0376087c1379432803b0064008945300320074008831523ba065c7db947f05761bcc9ac82210d6e3954023926903c10076008831323ba065ca29834324ee0ad42154019804e0064024801d0006001c5648acb00a6468c0b990cb0a260b5c0d2812f05d6124c02e84a904f9014e565801100a6065a013c0190092007418a934d03e21b4c83f83cb07b64c1c24d9275004d012699c91d7062a00a6369907e803b0064956802b03760c540c386d309fa151c00e81250df20af41e594112255007600c83150da600ac0dd8187269a00447d18e3c8033000c008811d001e00641a3833d068a0c4c038801d003601fc1ee83db0bd200f40148f7b236e089a00ec0032672475c7db833901190066003801926723dfc7db91f905c20ab40b94019a69a000c003801d22a249d404d8097095213e400c817b0916196c6e0804900e901fe00d87a523d20f7419a401d8022065c8eb928f00330d0c0524007803a0064003807f014e) (ReplayFast.packedGroup 6 0x15ec05980b1079600040c186d301ae038407d827720a60e646e940e185c60bfa060c065226600fc065802300fe013c21c937280f700fc00f83d5003e00fc94b80cb00f201fc03d85a50aea05cc060810e80f701fc065803f00f612ac256937280f7377c0274047821e011c127807b071a091c0d440cb809e00fc00f813702e610ec08f8090809f00fc00f814900ca013c04a91f900a9019601f83d5003d00fe00f80e5007e032c2ef91ab013a04b4065814900ca038403640eb89a21332065c0cb01d6148400840eb8196007c00e80eb0122047c0b9412d828e092c091411f80fe489496740cb886e02b203dc1f1071a04b200fc01f0011008e27b8010803f088403d8023019601fc08f82731f6e007a065c0cb015a01ea065c02300f6071c08f827b0c9d008e05b85cd00f6008c0b980cb206213f4073c4390021032e011817300f610c404085b104fd008e03d802301ce047a011c06d03a601ec1c4816304f6032c13980d90056007401140c180e2188c06041d382c603aa011c0bd02ce074c0b280230cdd058e03d80e78c7e02b621a801080f705240738209028e058c29b8299053a02b404e807b038f0f3431f842f04ca05ca09dc3cf0275070e8d68150824304840ad81eb026905de0fa814f071605da0bdc16902f60e2c0f74137826e0992093c12702a506ee7b882ca80cf09ec1378220801f003c03340a1801e02820d3c00f03f103ce00780f28347003c0d34161801e4b02097c00f0375042e00782ba81ff003c4f440b9801e28c203dc00f127d0186007897a80a7003c4f04047828e06941238122803f140411b80d6803b037c00e83db1f6e020200ec0df0012007c03d804701ae037c7db81a300a602e413d84cf09c2010418f81a3012e09d40c481db02e2140400e8060808f007c03d80df1f6e068c02380b9020e09d4181823302c208f205cc0df079e1932023cfb7008d01ee00f80972179014e0e181c700a6070c0e3804280a70f6c061401f803e3edc06f8054803f007c06f8008805f006403b8702803f007c1ed83cf025e15b4029802f01be4f22029c0df00ad007e00783db07920f3c02083d91ba603fc240844908863edc0ec810b0172071c04c80530576007c8cd807b24a902e607f8fb707b6076408680b881ff0f6c1e483d909c63edc06f80fe810b02140b9407f80fe07de1d78172811302240b941f3a20a05ca0f4c3b906fa05ca0f1c00f050505e600785b882eb106499d4173840e003c4ed416d801e279a09bc63f01d5043e0b48147071a07ba052c17b021e04dc0fb820302ea02940b94149801e09c2097c0df0121049e720838f1c75022e007808a82033dfc004401d803a0d9a073c06d01ce03c2075c1f3016e0e3403840d7801e168a05fc10d009102f6007820a8027070c0e38000801f004c007409180aa0392007c00f00920d240488081017a02649ca822a817b0244007846d00dd003e048800f00864e54007809100320264115405f8a56017a007d395001e0c6c080400f817a003c05f925d0122035c3d240bf817e02f40758341025e173410f826681d7024404040bd812202f48f480d782be035a05ec4fd2096024400082fd01d6003c2f68d510cb21a143b184a9057e05240bc82a7017902fe0248091017e049c0b6812e824f4e540078091017e00041ed83dd24ba4d3409392750f4905b61a0806e817f4e5404c831b01d609741ed83dd218a454407582a7012207a448d90c9065d003e007831b054e03aa007c09102da030c0b6821f052e02fc7f0809103c6003c65b80d683c712d423881e30c2a3d7c7cb836f074a010a0f1c5c70085003e0b6831b001e0a3c45181e282db090c0b6822ba18a035a0b6c297043e0984048801904c6091405f84b5074a4cb41b784fd209619e423092a5078215e48bf843f02da13441159085232905b627e831b02da135c26d828082db0c6c080816d01ad017602e809c81230a6c9ca8f7f0121017602e8619018102ae27186eb01550a6e18d829a853f4a1494a429b854e0b840754297863603aa048c0911d92035a001c00305bd05be001816e8527000c185413b800604ea145c00309e5076600181d88513000c20041cb8006072a085c00302150a1e0018592850b000c2a74281800610a2027c003009d09f6001847484f3000c2a5426d800612f2135c0032809099e001924084cb000c1c04255800616aa035c00300d50826001820881bb000c06e4137800604da127c0031a8909260018e4a847b000ca1b423b800646e211ac003099508ae00184d28453000c6314227800641c2110c00326c5087e00191e0843b000c60f4219800636ba10ac00315b9084e0018e328423000c71b420d80061bf20ffc00318bd07ee0018ca283eb000c77541f380063c4a0f8c0031ccd07be0018e9e83db000c6c541e7800638ba0f0c0031e19077e00186fe83bb000c65241d780063c420e9c0031e3107460018bbe839b000c78f41c98006319a0e2c003195506fe0018ef08373000c71a41b380062b6a0d8c0031bfd06be0018dfa835b000c6df41ab8006302a0d4c0031be506960018b7e8347000c6fc41a180062a820cfc003154506760018cdc8333000c687419780062c9a0cac00316bd064e0018d108323000c540418d80062c6a0c5c003163906160018abe8303000c541417f80062a5a0bec0031775))) (q (q (ReplayFast.packedGroup 6 0x24240058060800f3aac1c78eb2800b00fc03c8007001e007c00c800525be0172003c005003e001c00c92df0029003e003801f000a006496f807f07aa007c002800700324b7c03f811104de098c085820f03ca02740b7800f0246054c0be85c301262dda007c019000a475400f800504c6006400392df00fe0444085820f04de05bc007805b004e00cc0108022806707d42ab8154804f07c42ab812a8043024c01040238032001400f800725be01fc088810b00b615ac107800f0eca0ed4093821102e61a743ff81e2804302742e18b6c8033007c00c82690042007c00c82630c76010c2ad80448043001400380228033008400f825d0031008600280070042008e09d807e8043001400c8099003e009c085822f0042069408182cd22a20652010c01f004e00640028007021608bc10d8261004200cc10a81b30132454401191e88067042c117821b04c20084085822f013245448f48033059a067c0d08022806706340c5802386060132010c1490132454493e80e3026a07140fd83a702b5006602181b1000a001c00c8015030206440108005003e008c085822f07ba000408190310b924a2416681948047001400f810d02a100660d88007003e006403f8023004e042c117821b059a0102011c043000e006403f8021000a007c01180270066012c1c6817307ba011a025c1dd032602548a840338292038c0cb80750326454404b83dd00023efa013c005017e007a011c1e10332008c08681ec804700f40a480e3235607ea00cc04307aa001200ac3d500fd001600380b7000a2d3400c803301e2016400a81a9026a008c013807f044e156c0228293071a023c02580db015e1cf43968068804f0054002802301e202dc02c813501b6052402f801e8047006407880b700b2001400a813501b6052400f8033004601e42ec8291047e096c3b987e10552038406b40238066173407880b700b2001400a813501b6052400381a9003201fc0ae9031071a008c0738172802b005401380d68083053c0fa81bf074e0552013c065004e00cc05385cd00b203c400c80b7000a007c0a4810b01d2036c12e807b02fe050408d82390ab640c401183c3059e04fc16080ab06060512013c0a700b203c405b8007003e009c0a4810b0082036c117821702b6155c09c4027804e0056053805901e2006405b8007000a2d3400f81e503d6073c085825d04c604840f381b9011e02b400a8166814f03c41268033000a02dc00f80c90976029c102820103d6141409280cb037a3eb2053c0f1016e016400280d101b60524126800703e215645a6801f014e089c02fc119292d0166002801f04c2030a022c0011f2500ce05b8007000a2d3400f809d013e00cc02f880f071a016413080c10089016604e809f00b203a436087930f4e0e34a2c80b880bf001405b801f01e2017c04f814901b601661308284808b0a1402581ab013e027412e8263043a01140f58583258500ce0ff82590351006600280190043001c00f86430c8201fa002c0f1003e02dc002803328fe001c00f807f00b20524054802103ce056c109826f04c207040dc812b0f1e17141f482408043042c0f28149015203bc0108139025209bc0e685c51eee4b0a077c14901520ed42ab8765008207ec3b781f104de075c2e2824080b3036408281fb02724fb40ad4033816e0014003801f01b60524077807f023200cc0ab80db25260162019c01f0292001c019807e81df51fc00f40e1880e10c414681728083052406d826103f500ce08c81c2804f00cc00f40218292036c1308138800b007c107825d02160014013801f041e001c03f8561238d00561c6873b015d001600f820f0ace07540028007002a007c10780df0216046406b8079086205cc2c6906d00b10056567807e800f02dc003804101e1001e010814901b6001c00f826101dd001e00380410029030607180e9026501ee5e3807b03b901060608021079e010400383a102920a1c13680e3235608d2060c01f01be00447ab829f0ed9008600f80df000e007c03c8021008204440868011037603042af83c90be9030604e824904c609b431282788173098c022406b80223d5c50b876c8043007c0108079000e027400f8255008a186c407805f82321282022c1c904b206ba010c2a91ee5001e02f80450042001c2b2801f06e61704000405f808a0084003803f07b6159400f8f930bde0f341b4837300d60aa402f406b803e09f40e881d5044a01ac03c405f82e63dcc02f822707221552022c007007e0da40b98149079a01e420c80708043001c01f83db003e09841e6836902e600840a480c100f100860038565007e0da41e6932d003e09741548f7301c1001e01f83db0aca007c05c81730eda0dd40108045079a0f5c1e3800704c24cb412e80790182052415480e181ae03840a140c1883203045e340e18b7a44cc00840c180f610640ee40338552035a003c173003e089c000827d07223f649f38f930aaa36c402f829320da001c0f280c10066032e095824d043900ce01982cd033903060d68033043102e61e6803f07ae011a03dc0e301b60592032c2a9003d011ea228010807f037c00fc01f007e0f6c06580470021013e05c800b12a5011e065804f007e007c03d806500fe156c060932d07ba011c21c81728183019403f807b0a0e032c027803f003e008c06085390aea) (ReplayFast.packedGroup 5 0x110200ac5650061000603c800100c60052020c0750199003e2068084801700ac0058179000a003c017806a801f003c24c800126120052017c0750091003e017800f281d00be0058052802f00140418061008201cc0178503046208b40b080170136025c35b807700860ac495283d507ba0f6c1d280ab0d1e034a042c417009d020e041806107aa010403980190085020e0f180bb00c201cc01f817500f901fe04c807a8027004c03c407d8112001203dc0d9016901d606c812e80e70364085406b810a0522034c4370291019621a814880c304340a4405f8226052202ec1150291016e084814880b3041c0a44037898e03aa006c00d019d003e01b800e80a300040db404d80024cb2023c0010b9d01160008f8a807300047c94031800217ba017c223014100a60008130804f0da40b940138b6205ca007c013001e01e401384f9003a028c0028029062e08ec864813d02e100a6878819a804f143c0454013823a004c0f186170a1e1fbc27c84a7088600440628049011601cc03e816b02b2076c2168030801f143c0074013804e002c07f90a50025009e30b80010d36143c7f1869500220f84024400f801605e4007402581060522009c0010029000e001809c800300bc0028251004e00140099449000a0944000402194fa12040da805107fe05cc0108299034e01d2010c4db09b22c04581838b0a79004e00980210051001e1d78173004a00e40038ba080730e2c1c88b9e804b0ebc0128172806707fc0d4825303dd009e01380808053009c0408005007209aa012ceb317460e3475640138066009c0598013005248640124013806600143698013089206240c28fa0802702c400981708067009c204803304a20012019c1cb004f01140008033004e007c0cb80050212011c00f803309fa095c7db80f48067011c0228032808f011c025c4a30009011e022802701860f5403840458056011412f82610346022a022c005004e011408980cc808b045c00240418132140c002403f84620012019c0270512007c04f4027806605cc0138149083202ea013c027005f13f436981de804f17b400980df0066101c27e802f031e009c08680fd0a3e031c05e4027805e009c20393bb01be137401980bd007e128c035402f805e137c01380bf01be00cc203924b1f6e02f401fc00104c644c2017c03f0026101c02085091b3a35641dc8449061e0ea4017924a8083037c01980bd004f009c914403f89fa0832019c033000a044c024403b80760012019c0df1ebe01e47ab80f2805f1bac017402782260012011ca7d000900860838004803f001408b8223021500661118004802b24dc005816c801f)) (q (ReplayFast.packedGroup 4 0x3e01580010016003c923400d800215842ae855b0abe0a2c3d280f507c600f40064011802e006c00880268027005c0098031017600b404840318026006c00881010121005e021803f0066005c013c00514fa039200bc027007e002c20c8001002e098c0f981e90061009e01f80330016106400083e3004e00ea01fc00b008e00fc0394047800a29f403740338ab600ca022c0170199010e00080708043185c01040158c2e005200ec01d00f100e630b80508067185c026402d887a01e2014c6170089009630b80288047359c03c401f8bc601e200dc63b00f1004631a80788013167c03c400180120044000800504a20202004c001001200460088897000900461ea80570003007c00883d50002030a008c001013e005c00d400180ee037c005800100a20f0c1e8825f04c201247f480750a0e283c016400181be0002005c00b00d2019402180108017002c002805f0091002e002800b00c200741f18023004a4a64114808700660e2c035400b80f2008c00184e50072011c2b2804b00c208a403380330c56053400580f68097008c0028169010e0164046402380ba156c01180df009a012c02d80c280470174011805480bb0174030c00500b2012202dc05b000901761f1801d0001013e13d80dc8087017402440318836104c027400b8016) (q (ReplayFast.packedGroup 3 0x89c13683db03c1000e00180050002007400481f7009205ac04480d7014a0004001801d001200140fb800b052a022406b4005800600ac00e80090002002c002817b0532014c20b80410296411c4f1816b02be03e493e825107c5000e000800900060034000800b053a00241ed8007006a01fc037800d0002002c14e800907b6001c01a83cb07ba0094014803700421724607807a801b0004005800d009e0882006c00900021392004c009001a05ac024400d816e002c00b800100e203b405d806c8013002c015802f002e008c08e800d0022004c0c3850d002e000405d81fd0122007c53e800f07ba0f2c94b80090565) (ReplayFast.packedGroup 2 0x800b000601f403940018006002c0398019000602ec00584190012000406a80030176002c20c8001000a011411340058006002c0398001000a4644116835f017610640048263049205dc01c8402800b000c05d800b0832001400182630176002400081e10492173400a40058002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30132 : (runProg 6 (evenMask 217) (s30132,get4 s30132 0) p30132).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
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
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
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
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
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
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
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
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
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
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h26 h27 h30 h64 h76 h78 h87 h90 h91 h93 h102 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u29 := (R u93 Z1466 93)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s30132 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3876,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1003,(R (R Z5691 u27 27) u91 91),Z1003,Z1003⟩,⟨Z2046,Z6932,Z2046,Z2046⟩,⟨Z2818,Z7464,Z2818,Z2818⟩⟩,⟨⟨(R u76 Z182 76),Z4568,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u87 Z1193 87),(R Z5994 u30 30),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u107 Z2232 107),(R Z7055 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z2994 u90 90),(R (R Z7632 u64 64) u128 128),(R Z2994 u90 90),(R Z2994 u90 90)⟩⟩,⟨⟨Z387,Z4898,Z387,Z387⟩,⟨(R u93 Z1507 93),Z6466,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7246,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3209,Z7760,Z3209,Z3209⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z5252 u27 27) u91 91),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u107 Z1827 107),Z6786,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2616 113),(R Z7356 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3614⟩⟩,⟨⟨⟨Z35,(R (R Z4004 u27 27) u91 91),Z35,Z35⟩,⟨Z1026,(R (R Z5707 u27 27) u91 91),Z1026,Z1026⟩,⟨(R u102 Z2077 102),Z6955,(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨Z2847,Z7507,Z2847,Z2847⟩⟩,⟨⟨(R u65 Z239 65),Z4706,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1219,(R Z6198 u30 30),Z1219,Z1219⟩,⟨(R u43 Z2250 43),(R Z7128 u30 30),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z3074 u64 64),(R Z7654 u30 30),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z403,(R Z5081 u78 78),Z403,Z403⟩,⟨(R u87 Z1606 87),(R (R Z6566 u64 64) u128 128),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R Z2486 u128 128),Z7284,(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3322,(R (R (R Z7790 u30 30) u64 64) u128 128),Z3322,Z3322⟩⟩,⟨⟨Z755,Z5281,Z755,Z755⟩,⟨Z1877,Z6823,Z1877,Z1877⟩,⟨Z2662,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2662,Z2662⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4175 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1068 u23 23) u29 29),Z5777,(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6976,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2879,(R (R Z7560 u64 64) u128 128),Z2879,Z2879⟩⟩,⟨⟨Z330,Z4775,Z330,Z330⟩,⟨(R u26 Z1309 26),(R Z6278 u16 16),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u45 Z2309 45),(R Z7184 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3105,(R (R Z7687 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z5154 u78 78),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1659,Z6716,Z1659,Z1659⟩,⟨(R u113 Z2518 113),(R Z7305 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3390⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5373,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u102 Z1970 102),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u49 Z2682 49),Z7415,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3762⟩⟩,⟨⟨⟨Z139,(R (R Z4488 u27 27) u91 91),Z139,Z139⟩,⟨(R u87 Z1177 87),Z5854,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2204,(R Z7003 u30 30),Z2204,Z2204⟩,⟨(R u26 Z2950 26),(R Z7588 u30 30),(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩,⟨⟨Z359,(R (R Z4844 u27 27) u91 91),Z359,Z359⟩,⟨(R u76 Z1456 76),Z6332,(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u109 Z2327 109),Z7222,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3179 u64 64),Z7724,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u76 Z603 76),(R Z5182 u78 78),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R Z1752 u38 38),Z6760,(R Z1752 u38 38),(R Z1752 u38 38)⟩,⟨(R u113 Z2552 113),(R Z7330 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3467⟩,⟨⟨(R u87 Z969 87),(R (R Z5667 u27 27) u91 91),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u102 Z1991 102),Z6907,(R u102 Z1991 102),(R u102 Z1991 102)⟩,⟨Z2762,Z7440,Z2762,Z2762⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3880,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1007,(R (R Z5695 u27 27) u91 91),Z1007,Z1007⟩,⟨Z2054,Z6936,Z2054,Z2054⟩,⟨(R u87 Z2822 87),(R (R Z7478 u64 64) u128 128),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u76 Z187 76),Z4575,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u87 Z1197 87),Z6052,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u107 Z2236 107),Z7068,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z2998 u90 90),Z7639,(R Z2998 u90 90),(R Z2998 u90 90)⟩⟩,⟨⟨Z391,(R (R (R Z5061 u27 27) u78 78) u91 91),Z391,Z391⟩,⟨(R u93 Z1514 93),Z6486,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7253,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3232 u64 64),(R (R Z7768 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5256 u27 27) u91 91),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1837,Z6794,Z1837,Z1837⟩,⟨Z2645,(R (R (R Z7361 u16 16) u64 64) u128 128),Z2645,Z2645⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4036,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1030,Z5758,Z1030,Z1030⟩,⟨Z2082,Z6961,Z2082,Z2082⟩,⟨Z2856,Z7526,Z2856,Z2856⟩⟩,⟨⟨(R u22 Z250 22),Z4732,(R u22 Z250 22),(R u22 Z250 22)⟩,⟨(R u87 Z1233 87),Z6218,(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u107 (R u76 Z2272 76) 107),(R Z7141 u30 30),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨Z3080,Z7663,Z3080,Z3080⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5128 u27 27) u78 78) u91 91),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1614 93),(R Z6586 u30 30),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u113 Z2506 113),(R (R Z7291 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3351,(R (R (R Z7796 u30 30) u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨Z775,Z5301,Z775,Z775⟩,⟨Z1883,Z6832,Z1883,Z1883⟩,⟨Z2669,Z7398,Z2669,Z2669⟩,Z3694⟩⟩,⟨⟨⟨Z87,(R (R Z4208 u27 27) u91 91),Z87,Z87⟩,⟨(R u22 Z1098 22),Z5783,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6981 u64 64) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2888 u128 128),Z7568,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u87 Z334 87),Z4782,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u26 Z1316 26),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u109 Z2314 109),Z7190,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u45 Z3117 45),Z7695,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R Z5160 u78 78),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨Z1668,Z6721,Z1668,Z1668⟩,⟨(R u49 Z2523 49),(R Z7309 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3397⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5378,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u102 Z1976 102),(R (R Z6880 u64 64) u128 128),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u113 Z2712 113),(R (R Z7422 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3769⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4497 u27 27) u91 91),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u87 Z1181 87),Z5862,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u43 Z2213 43),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u26 Z2961 26),(R Z7599 u30 30),(R u26 Z2961 26),(R u26 Z2961 26)⟩⟩,⟨⟨Z366,(R (R Z4848 u27 27) u91 91),Z366,Z366⟩,⟨(R (R Z1461 u90 90) u91 91),(R (R Z6346 u64 64) u128 128),(R (R Z1461 u90 90) u91 91),(R (R Z1461 u90 90) u91 91)⟩,⟨(R u45 Z2332 45),Z7227,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R Z7732 u64 64) u128 128),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R u76 Z607 76),(R Z5187 u78 78),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u102 Z1768 102),(R Z6766 u16 16),(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u113 Z2556 113),(R (R Z7334 u16 16) u30 30),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3505⟩,⟨⟨Z991,(R (R Z5671 u27 27) u91 91),Z991,Z991⟩,⟨(R u102 Z1995 102),Z6915,(R u102 Z1995 102),(R u102 Z1995 102)⟩,⟨(R u102 Z2772 102),Z7447,(R u102 Z2772 102),(R u102 Z2772 102)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3884,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1017,(R (R Z5699 u27 27) u91 91),Z1017,Z1017⟩,⟨Z2058,Z6940,Z2058,Z2058⟩,⟨(R u87 Z2832 87),(R (R Z7485 u64 64) u128 128),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u1 Z200 1),Z4588,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1201,Z6088,Z1201,Z1201⟩,⟨(R u107 Z2240 107),(R Z7086 u30 30),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3031 107),(R Z7643 u30 30),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z395,(R Z5067 u78 78),Z395,Z395⟩,⟨(R u93 Z1518 93),Z6518,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R Z2457 u16 16),(R Z7259 u30 30),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3237,(R Z7779 u30 30),Z3237,Z3237⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z5271,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1856,Z6806,Z1856,Z1856⟩,⟨Z2649,(R (R Z7366 u16 16) u30 30),Z2649,Z2649⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4142 u27 27) u78 78) u91 91),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1034,Z5769,Z1034,Z1034⟩,⟨(R u102 Z2088 102),Z6966,(R u102 Z2088 102),(R u102 Z2088 102)⟩,⟨(R Z2865 u64 64),(R Z7533 u30 30),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u102 Z277 102),(R Z4759 u78 78),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u87 Z1237 87),(R Z6234 u16 16),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨(R u107 Z2276 107),(R (R Z7169 u64 64) u128 128),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3094,(R (R Z7672 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z5133 u27 27) u78 78) u91 91),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R Z6688 u64 64) u128 128),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2510 113),(R Z7295 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3359,(R (R Z7841 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨(R u76 Z810 76),(R (R Z5353 u27 27) u91 91),(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1887,(R Z6839 u30 30),Z1887,Z1887⟩,⟨Z2673,Z7405,Z2673,Z2673⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4252,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u22 Z1105 22),Z5787,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z2177,Z6988,Z2177,Z2177⟩,⟨(R Z2892 u128 128),Z7573,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u87 Z343 87),Z4794,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u26 Z1323 26),Z6300,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u109 Z2319 109),Z7196,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 Z3139 109),(R (R Z7711 u64 64) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u107 Z556 107),(R Z5172 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1675 u128 128),(R (R Z6730 u64 64) u128 128),(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u49 Z2527 49),(R Z7318 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3454⟩,⟨⟨(R (R Z930 u86 86) u90 90),Z5399,(R (R Z930 u86 86) u90 90),(R (R Z930 u86 86) u90 90)⟩,⟨(R u102 Z1983 102),(R Z6892 u30 30),(R u102 Z1983 102),(R u102 Z1983 102)⟩,⟨(R u113 Z2719 113),Z7426,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3795⟩⟩,⟨⟨⟨(R Z167 u12 12),(R (R Z4502 u27 27) u91 91),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u87 Z1185 87),Z5866,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u43 Z2223 43),Z7023,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2973,(R (R (R Z7604 u30 30) u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨(R Z375 u16 16),Z4864,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u93 Z1496 93),Z6404,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2339 45),Z7234,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3201,(R Z7738 u30 30),Z3201,Z3201⟩⟩,⟨⟨(R u76 Z611 76),Z5198,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u102 Z1774 102),(R Z6773 u16 16),(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u49 Z2579 49),(R Z7341 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3524⟩,⟨⟨Z995,(R (R Z5676 u27 27) u91 91),Z995,Z995⟩,⟨Z2018,(R Z6919 u16 16),Z2018,Z2018⟩,⟨Z2787,(R (R Z7452 u64 64) u128 128),Z2787,Z2787⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3970,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1021,(R (R Z5703 u27 27) u91 91),Z1021,Z1021⟩,⟨Z2068,(R (R Z6945 u64 64) u128 128),Z2068,Z2068⟩,⟨Z2841,(R Z7492 u30 30),Z2841,Z2841⟩⟩,⟨⟨(R u65 Z226 65),Z4688,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u22 Z1215 22),(R Z6136 u30 30),(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨(R u43 Z2244 43),Z7112,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3047 u91 91),Z7649,(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩,⟨⟨Z399,(R Z5072 u78 78),Z399,Z399⟩,⟨Z1582,(R (R Z6532 u64 64) u128 128),Z1582,Z1582⟩,⟨(R Z2482 u128 128),Z7274,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R Z3262 u128 128),(R Z7784 u30 30),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R Z746 u16 16),Z5275,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1866,Z6814,Z1866,Z1866⟩,⟨Z2653,(R Z7379 u16 16),Z2653,Z2653⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4166 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1039,Z5773,Z1039,Z1039⟩,⟨Z2093,Z6971,Z2093,Z2093⟩,⟨Z2870,(R (R (R Z7538 u30 30) u64 64) u128 128),Z2870,Z2870⟩⟩,⟨⟨Z309,(R Z4765 u78 78),Z309,Z309⟩,⟨Z1247,(R Z6252 u16 16),Z1247,Z1247⟩,⟨(R u45 Z2300 45),(R Z7176 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3101 u128 128),(R (R Z7681 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u26 Z478 26),(R (R (R Z5137 u27 27) u78 78) u91 91),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1652,(R (R Z6712 u64 64) u128 128),Z1652,Z1652⟩,⟨(R u113 Z2514 113),(R Z7301 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3382,(R (R Z7848 u64 64) u128 128),Z3382,Z3382⟩⟩,⟨⟨(R u76 Z822 76),(R (R Z5359 u27 27) u91 91),(R u76 Z822 76),(R u76 Z822 76)⟩,⟨(R u109 (R u102 Z1918 102) 109),(R Z6850 u30 30),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨Z2677,Z7411,Z2677,Z2677⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4474 u27 27) u91 91),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u22 Z1114 22),Z5810,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2200,Z6997,Z2200,Z2200⟩,⟨(R u113 Z2928 113),Z7581,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z353,(R (R Z4839 u27 27) u91 91),Z353,Z353⟩,⟨(R u26 Z1424 26),Z6312,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u109 Z2323 109),Z7215,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7718,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u76 Z596 76),(R Z5178 u78 78),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6748 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2532 49),(R (R Z7323 u16 16) u30 30),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3460⟩,⟨⟨(R (R Z957 u23 23) u27 27),Z5417,(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨(R u102 Z1987 102),Z6902,(R u102 Z1987 102),(R u102 Z1987 102)⟩,⟨Z2734,(R (R Z7433 u64 64) u128 128),Z2734,Z2734⟩,Z3818⟩⟩,⟨⟨⟨(R u76 Z176 76),(R (R Z4508 u27 27) u91 91),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u87 Z1189 87),Z5972,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u107 Z2227 107),Z7032,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2984,Z7623,Z2984,Z2984⟩⟩,⟨⟨Z380,Z4874,Z380,Z380⟩,⟨(R u93 Z1500 93),(R (R Z6448 u64 64) u128 128),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u109 (R u102 Z2360 102) 109),Z7238,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨(R Z3205 u128 128),Z7750,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u76 Z615 76),Z5207,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u43 Z1789 43),Z6779,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2604 113),(R Z7348 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3550⟩,⟨⟨Z999,(R (R Z5687 u27 27) u91 91),Z999,Z999⟩,⟨Z2032,(R Z6927 u16 16),Z2032,Z2032⟩,⟨(R Z2809 u23 23),(R Z7457 u30 30),(R Z2809 u23 23),(R Z2809 u23 23)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3877,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1004,(R (R Z5692 u27 27) u91 91),Z1004,Z1004⟩,⟨Z2047,Z6933,Z2047,Z2047⟩,⟨Z2819,(R (R Z7467 u64 64) u128 128),Z2819,Z2819⟩⟩,⟨⟨(R u76 Z184 76),Z4570,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u87 Z1194 87),(R Z5996 u30 30),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u107 Z2233 107),(R Z7056 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z2995 u90 90),Z7633,(R Z2995 u90 90),(R Z2995 u90 90)⟩⟩,⟨⟨Z388,Z4901,Z388,Z388⟩,⟨(R u93 Z1509 93),Z6470,(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7247 u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3210 u128 128),Z7763,(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z5253 u27 27) u91 91),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u107 Z1828 107),Z6788,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2617 113),(R Z7357 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4010,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1027,Z5754,Z1027,Z1027⟩,⟨(R u102 Z2078 102),(R (R Z6958 u64 64) u128 128),(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨Z2850,Z7508,Z2850,Z2850⟩⟩,⟨⟨Z244,Z4708,Z244,Z244⟩,⟨Z1221,(R Z6200 u30 30),Z1221,Z1221⟩,⟨(R u107 Z2269 107),(R Z7138 u30 30),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z3075 u64 64),(R Z7655 u30 30),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z404,(R Z5082 u78 78),Z404,Z404⟩,⟨(R u87 Z1607 87),(R (R Z6568 u64 64) u128 128),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u49 Z2490 49),Z7287,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3325,(R Z7791 u30 30),Z3325,Z3325⟩⟩,⟨⟨Z772,Z5282,Z772,Z772⟩,⟨Z1879,Z6824,Z1879,Z1879⟩,⟨Z2663,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2663,Z2663⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4184 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 (R u87 Z1082 87) 93),Z5778,(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6977,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2882,(R (R Z7563 u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨Z331,Z4777,Z331,Z331⟩,⟨(R u26 Z1310 26),(R Z6280 u16 16),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u45 Z2310 45),(R Z7186 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u45 Z3108 45),(R Z7688 u30 30),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z512,(R Z5156 u78 78),Z512,Z512⟩,⟨Z1662,Z6718,Z1662,Z1662⟩,⟨(R u113 Z2519 113),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3392⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5375,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u102 Z1972 102),(R (R Z6868 u64 64) u128 128),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u49 Z2688 49),Z7418,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3763⟩⟩,⟨⟨⟨Z141,(R (R Z4492 u27 27) u91 91),Z141,Z141⟩,⟨(R u87 Z1178 87),Z5855,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2205,(R Z7004 u30 30),Z2205,Z2205⟩,⟨(R u26 Z2956 26),Z7593,(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨Z360,(R (R Z4845 u27 27) u91 91),Z360,Z360⟩,⟨Z1457,Z6334,Z1457,Z1457⟩,⟨(R u109 Z2328 109),Z7223,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3180 u30 30) u64 64),Z7727,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u76 Z604 76),(R Z5183 u78 78),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R Z1754 u38 38),(R (R Z6763 u64 64) u128 128),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u113 Z2553 113),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3498⟩,⟨⟨(R Z986 u91 91),(R (R Z5668 u27 27) u91 91),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u102 Z1992 102),Z6910,(R u102 Z1992 102),(R u102 Z1992 102)⟩,⟨(R u102 Z2763 102),Z7442,(R u102 Z2763 102),(R u102 Z2763 102)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1008,(R (R Z5696 u27 27) u91 91),Z1008,Z1008⟩,⟨Z2055,(R Z6937 u30 30),Z2055,Z2055⟩,⟨(R u87 Z2823 87),Z7479,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z190,Z4576,Z190,Z190⟩,⟨(R u87 Z1198 87),Z6056,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u107 Z2237 107),(R Z7073 u30 30),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2999,Z7640,Z2999,Z2999⟩⟩,⟨⟨Z392,(R Z5063 u78 78),Z392,Z392⟩,⟨(R u93 Z1515 93),(R (R Z6490 u64 64) u128 128),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7255,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3234 u64 64),(R (R (R Z7775 u30 30) u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5257 u27 27) u91 91),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1849,(R Z6797 u30 30),Z1849,Z1849⟩,⟨Z2646,(R (R Z7363 u16 16) u30 30),Z2646,Z2646⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4044,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1031,Z5759,Z1031,Z1031⟩,⟨Z2085,(R Z6962 u30 30),Z2085,Z2085⟩,⟨Z2859,Z7527,Z2859,Z2859⟩⟩,⟨⟨Z258,(R Z4751 u78 78),Z258,Z258⟩,⟨(R u87 Z1234 87),Z6220,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u107 Z2273 107),(R Z7142 u30 30),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3082,Z7667,Z3082,Z3082⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z5129 u27 27) u78 78) u91 91),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u87 Z1618 87),(R Z6588 u30 30),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2507 113),(R (R Z7292 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3352,(R (R Z7829 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨Z776,Z5307,Z776,Z776⟩,⟨Z1884,Z6834,Z1884,Z1884⟩,⟨Z2670,Z7399,Z2670,Z2670⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4226,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u22 Z1099 22),Z5784,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z2155,Z6982,Z2155,Z2155⟩,⟨Z2889,(R Z7569 u30 30),Z2889,Z2889⟩⟩,⟨⟨(R u87 Z336 87),Z4783,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u26 Z1317 26),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u109 Z2315 109),Z7191,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 Z3119 45),(R (R Z7696 u64 64) u128 128),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(R Z5161 u78 78),(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨Z1672,(R Z6722 u30 30),Z1672,Z1672⟩,⟨(R u49 Z2524 49),(R Z7310 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3399⟩,⟨⟨Z883,Z5379,Z883,Z883⟩,⟨(R u102 Z1979 102),(R (R Z6883 u64 64) u128 128),(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨(R u113 Z2713 113),Z7423,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3773⟩⟩,⟨⟨⟨Z164,(R (R Z4498 u27 27) u91 91),Z164,Z164⟩,⟨(R u87 Z1182 87),Z5863,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u43 Z2214 43),Z7012,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u26 Z2962 26),(R Z7600 u30 30),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨Z369,Z4859,Z369,Z369⟩,⟨(R u93 Z1493 93),(R (R Z6348 u64 64) u128 128),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2333 45),Z7228,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3189,(R Z7734 u30 30),Z3189,Z3189⟩⟩,⟨⟨(R u76 Z608 76),(R Z5189 u78 78),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u102 Z1770 102),(R Z6767 u16 16),(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R u113 Z2557 113),(R Z7337 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3506⟩,⟨⟨Z992,(R (R Z5673 u27 27) u91 91),Z992,Z992⟩,⟨Z1996,(R (R Z6916 u64 64) u128 128),Z1996,Z1996⟩,⟨(R u102 Z2774 102),Z7448,(R u102 Z2774 102),(R u102 Z2774 102)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3885,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1018,(R (R Z5700 u27 27) u91 91),Z1018,Z1018⟩,⟨Z2059,Z6941,Z2059,Z2059⟩,⟨(R u87 Z2833 87),(R (R Z7487 u64 64) u128 128),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u1 Z206 1),Z4673,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u22 Z1212 22),(R (R Z6098 u64 64) u128 128),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨(R u107 Z2241 107),(R Z7098 u30 30),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u107 Z3033 107),Z7645,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z396,(R Z5068 u78 78),Z396,Z396⟩,⟨(R u93 Z1549 93),Z6520,(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7263 u30 30),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3258 u128 128),(R (R (R Z7781 u30 30) u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z5272,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1858,Z6807,Z1858,Z1858⟩,⟨Z2650,(R (R Z7367 u16 16) u30 30),Z2650,Z2650⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4144 u27 27) u78 78) u91 91),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1036,Z5770,Z1036,Z1036⟩,⟨(R u102 Z2089 102),Z6967,(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨(R Z2866 u64 64),(R Z7534 u30 30),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u102 Z286 102),(R Z4761 u78 78),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1244,(R Z6236 u16 16),Z1244,Z1244⟩,⟨(R u107 (R u76 Z2277 76) 107),(R Z7173 u16 16),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨Z3098,Z7673,Z3098,Z3098⟩⟩,⟨⟨Z455,(R (R (R Z5134 u27 27) u78 78) u91 91),Z455,Z455⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z6694,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2511 113),(R Z7296 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3372,(R (R Z7842 u64 64) u128 128),Z3372,Z3372⟩⟩,⟨⟨Z813,(R (R Z5354 u27 27) u91 91),Z813,Z813⟩,⟨Z1888,Z6844,Z1888,Z1888⟩,⟨Z2674,Z7406,Z2674,Z2674⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4266 u27 27) u91 91),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u22 Z1107 22),Z5788,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z2178,Z6990,Z2178,Z2178⟩,⟨Z2893,Z7574,Z2893,Z2893⟩⟩,⟨⟨(R u87 Z345 87),Z4795,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u26 Z1327 26),Z6302,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u109 Z2320 109),Z7198,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7712,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u76 Z592 76),(R Z5173 u78 78),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R Z1676 u128 128),(R Z6732 u16 16),(R Z1676 u128 128),(R Z1676 u128 128)⟩,⟨(R u49 Z2528 49),(R Z7320 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3455⟩,⟨⟨(R (R Z931 u86 86) u90 90),Z5409,(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨(R u102 Z1984 102),Z6895,(R u102 Z1984 102),(R u102 Z1984 102)⟩,⟨(R u113 Z2720 113),Z7429,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R Z4504 u27 27) u91 91),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u87 Z1186 87),Z5869,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u43 Z2224 43),(R (R Z7026 u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2975,Z7608,Z2975,Z2975⟩⟩,⟨⟨(R Z377 u16 16),Z4865,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u93 Z1497 93),(R Z6416 u30 30),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2356 109),Z7235,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3202,(R Z7739 u30 30),Z3202,Z3202⟩⟩,⟨⟨(R u76 Z612 76),Z5199,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R u102 Z1775 102),(R Z6774 u16 16),(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R u49 Z2588 49),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3528⟩,⟨⟨Z996,(R (R Z5677 u27 27) u91 91),Z996,Z996⟩,⟨Z2020,(R Z6920 u16 16),Z2020,Z2020⟩,⟨Z2795,(R Z7454 u30 30),Z2795,Z2795⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3982,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1022,(R (R Z5704 u27 27) u91 91),Z1022,Z1022⟩,⟨Z2069,Z6946,Z2069,Z2069⟩,⟨Z2843,Z7497,Z2843,Z2843⟩⟩,⟨⟨(R u65 Z227 65),Z4692,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u22 Z1216 22),(R Z6170 u16 16),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R u43 Z2245 43),(R Z7119 u30 30),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3052,Z7650,Z3052,Z3052⟩⟩,⟨⟨Z400,(R (R (R Z5076 u27 27) u78 78) u91 91),Z400,Z400⟩,⟨(R u93 (R u87 Z1600 87) 93),(R Z6534 u30 30),(R u93 (R u87 Z1600 87) 93),(R u93 (R u87 Z1600 87) 93)⟩,⟨Z2483,Z7281,Z2483,Z2483⟩,⟨Z3263,(R (R (R Z7786 u30 30) u64 64) u128 128),Z3263,Z3263⟩⟩,⟨⟨(R Z747 u16 16),Z5276,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1869,Z6818,Z1869,Z1869⟩,⟨Z2654,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2654,Z2654⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4168 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1040,Z5774,Z1040,Z1040⟩,⟨Z2094,Z6972,Z2094,Z2094⟩,⟨Z2873,(R (R Z7551 u64 64) u128 128),Z2873,Z2873⟩⟩,⟨⟨(R Z323 u23 23),(R Z4767 u78 78),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R Z1253 u86 86),(R Z6256 u16 16),(R Z1253 u86 86),(R Z1253 u86 86)⟩,⟨(R u45 Z2301 45),(R Z7177 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3102,Z7683,Z3102,Z3102⟩⟩,⟨⟨(R u26 Z479 26),(R Z5151 u78 78),(R u26 Z479 26),(R u26 Z479 26)⟩,⟨Z1653,Z6713,Z1653,Z1653⟩,⟨(R u113 Z2515 113),(R Z7302 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3384,(R (R Z7850 u64 64) u128 128),Z3384,Z3384⟩⟩,⟨⟨(R Z827 u78 78),(R (R Z5360 u27 27) u91 91),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u109 (R u102 Z1924 102) 109),(R Z6851 u30 30),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨Z2678,Z7412,Z2678,Z2678⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4476 u27 27) u91 91),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R u22 Z1117 22) u30 30),Z5816,(R (R u22 Z1117 22) u30 30),(R (R u22 Z1117 22) u30 30)⟩,⟨Z2201,Z6999,Z2201,Z2201⟩,⟨(R u113 Z2937 113),Z7583,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z354,(R (R Z4840 u27 27) u91 91),Z354,Z354⟩,⟨(R u26 Z1426 26),(R Z6314 u30 30),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u109 Z2324 109),Z7217,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7721,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u76 Z597 76),(R Z5179 u78 78),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6751,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2549 113),(R Z7325 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3462⟩,⟨⟨(R Z959 u23 23),(R (R Z5663 u27 27) u91 91),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u102 Z1988 102),Z6904,(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨Z2745,Z7434,Z2745,Z2745⟩,Z3821⟩⟩,⟨⟨⟨Z177,(R (R Z4510 u27 27) u91 91),Z177,Z177⟩,⟨(R u87 Z1190 87),Z5976,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u107 Z2228 107),(R (R Z7033 u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2986,(R (R Z7626 u64 64) u128 128),Z2986,Z2986⟩⟩,⟨⟨Z381,Z4887,Z381,Z381⟩,⟨(R u93 Z1501 93),Z6450,(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u109 Z2361 109),(R Z7239 u30 30),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3206 u128 128),Z7757,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u76 Z616 76),(R (R Z5248 u27 27) u91 91),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨(R u43 Z1801 43),Z6780,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2605 113),(R Z7349 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3566⟩,⟨⟨Z1000,(R (R Z5688 u27 27) u91 91),Z1000,Z1000⟩,⟨Z2041,(R Z6928 u16 16),Z2041,Z2041⟩,⟨(R Z2810 u23 23),(R Z7458 u30 30),(R Z2810 u23 23),(R Z2810 u23 23)⟩,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3878,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1005,(R (R Z5693 u27 27) u91 91),Z1005,Z1005⟩,⟨Z2048,Z6934,Z2048,Z2048⟩,⟨(R u87 Z2820 87),(R (R Z7473 u64 64) u128 128),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u76 Z185 76),Z4572,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u87 Z1195 87),(R (R Z6028 u64 64) u128 128),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u107 Z2234 107),(R Z7062 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z2996 u90 90),Z7636,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨Z389,Z4903,Z389,Z389⟩,⟨(R u93 Z1510 93),Z6474,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7248 u30 30),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3211,Z7764,Z3211,Z3211⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z5254 u27 27) u91 91),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u107 Z1830 107),Z6789,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2628,(R Z7358 u16 16),Z2628,Z2628⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4012,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1028,Z5756,Z1028,Z1028⟩,⟨(R u102 Z2079 102),Z6959,(R u102 Z2079 102),(R u102 Z2079 102)⟩,⟨Z2852,(R (R Z7511 u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨Z247,Z4718,Z247,Z247⟩,⟨(R Z1226 u23 23),Z6208,(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨(R u107 Z2270 107),(R Z7139 u30 30),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3077 u64 64),(R Z7656 u30 30),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z405,(R Z5083 u78 78),Z405,Z405⟩,⟨(R u93 (R u87 Z1612 87) 93),(R Z6578 u30 30),(R u93 (R u87 Z1612 87) 93),(R u93 (R u87 Z1612 87) 93)⟩,⟨(R u49 Z2491 49),Z7288,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3327,(R (R (R Z7793 u30 30) u64 64) u128 128),Z3327,Z3327⟩⟩,⟨⟨Z773,Z5293,Z773,Z773⟩,⟨Z1880,Z6825,Z1880,Z1880⟩,⟨Z2664,(R (R (R Z7396 u16 16) u64 64) u128 128),Z2664,Z2664⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4188 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 (R u87 Z1083 87) 93),Z5779,(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6978,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2885,(R (R Z7566 u64 64) u128 128),Z2885,Z2885⟩⟩,⟨⟨(R u87 Z332 87),Z4780,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u26 Z1311 26),(R Z6286 u16 16),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u45 Z2311 45),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u45 Z3111 45),Z7691,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u43 Z525 43),(R Z5158 u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1663,Z6719,Z1663,Z1663⟩,⟨(R u113 Z2520 113),(R Z7307 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3393⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5376,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u102 Z1973 102),Z6869,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u49 Z2694 49),Z7419,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3764⟩⟩,⟨⟨⟨Z160,(R (R Z4494 u27 27) u91 91),Z160,Z160⟩,⟨(R u87 Z1179 87),Z5857,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2206,(R Z7005 u30 30),Z2206,Z2206⟩,⟨Z2958,(R (R Z7596 u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨Z363,(R (R Z4846 u27 27) u91 91),Z363,Z363⟩,⟨(R u76 Z1458 76),Z6336,(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨Z2329,Z7225,Z2329,Z2329⟩,⟨(R (R Z3181 u30 30) u64 64),Z7728,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u76 Z605 76),(R Z5184 u78 78),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1755,(R Z6764 u16 16),Z1755,Z1755⟩,⟨(R u113 Z2554 113),(R Z7332 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3500⟩,⟨⟨Z989,(R (R Z5669 u27 27) u91 91),Z989,Z989⟩,⟨(R u102 Z1993 102),Z6912,(R u102 Z1993 102),(R u102 Z1993 102)⟩,⟨(R u102 Z2768 102),(R (R Z7443 u64 64) u128 128),(R u102 Z2768 102),(R u102 Z2768 102)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3882,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1009,(R (R Z5697 u27 27) u91 91),Z1009,Z1009⟩,⟨Z2056,Z6938,Z2056,Z2056⟩,⟨(R u87 Z2828 87),(R (R Z7482 u64 64) u128 128),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z194,Z4584,Z194,Z194⟩,⟨(R u87 Z1199 87),(R Z6066 u30 30),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u107 Z2238 107),Z7077,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u43 Z3005 43),Z7641,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z393,(R Z5064 u78 78),Z393,Z393⟩,⟨(R u93 Z1516 93),(R (R Z6492 u64 64) u128 128),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7256 u64 64) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3235 u64 64),(R Z7776 u30 30),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z5268,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1850,Z6801,Z1850,Z1850⟩,⟨Z2647,(R (R Z7364 u16 16) u30 30),Z2647,Z2647⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4048,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1032,Z5760,Z1032,Z1032⟩,⟨(R u102 Z2086 102),Z6963,(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨(R Z2861 u64 64),(R (R Z7530 u64 64) u128 128),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u22 Z261 22),(R Z4752 u78 78),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u87 Z1235 87),(R (R Z6230 u64 64) u128 128),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R u107 Z2274 107),(R Z7143 u30 30),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3087,Z7668,Z3087,Z3087⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5131 u27 27) u78 78) u91 91),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1625,(R (R (R Z6598 u30 30) u64 64) u128 128),Z1625,Z1625⟩,⟨(R u113 Z2508 113),(R Z7293 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3353,(R (R Z7836 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R u76 Z808 76),Z5308,(R u76 Z808 76),(R u76 Z808 76)⟩,⟨Z1885,Z6835,Z1885,Z1885⟩,⟨Z2671,Z7401,Z2671,Z2671⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4236,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u22 Z1101 22),Z5785,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2175,Z6985,Z2175,Z2175⟩,⟨(R Z2890 u128 128),Z7570,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u87 Z340 87),(R (R Z4787 u27 27) u91 91),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u26 Z1321 26),Z6294,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u109 Z2316 109),Z7192,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 Z3134 109),(R Z7703 u30 30),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R Z5162 u78 78),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R Z1673 u128 128),Z6724,(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨(R u49 Z2525 49),(R (R Z7311 u16 16) u30 30),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3451⟩,⟨⟨(R u26 (R u22 Z894 22) 26),Z5380,(R u26 (R u22 Z894 22) 26),(R u26 (R u22 Z894 22) 26)⟩,⟨(R u102 Z1981 102),(R Z6885 u16 16),(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨(R u113 Z2714 113),Z7424,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3793⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4499 u27 27) u91 91),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u87 Z1183 87),Z5864,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u43 Z2221 43),Z7018,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u26 Z2965 26),(R Z7601 u30 30),(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨Z372,Z4861,Z372,Z372⟩,⟨(R u93 Z1494 93),Z6356,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2335 45),Z7231,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3191,(R Z7735 u30 30),Z3191,Z3191⟩⟩,⟨⟨(R u76 Z609 76),(R Z5190 u78 78),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1771,(R Z6769 u16 16),Z1771,Z1771⟩,⟨(R u113 Z2558 113),(R Z7338 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3517⟩,⟨⟨Z993,(R (R Z5674 u27 27) u91 91),Z993,Z993⟩,⟨Z2006,(R Z6917 u16 16),Z2006,Z2006⟩,⟨(R u102 Z2777 102),Z7449,(R u102 Z2777 102),(R u102 Z2777 102)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3886,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1019,(R (R Z5701 u27 27) u91 91),Z1019,Z1019⟩,⟨Z2066,Z6942,Z2066,Z2066⟩,⟨Z2834,(R (R Z7488 u64 64) u128 128),Z2834,Z2834⟩⟩,⟨⟨(R u65 Z221 65),Z4675,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u22 Z1213 22),(R (R Z6100 u64 64) u128 128),(R u22 Z1213 22),(R u22 Z1213 22)⟩,⟨Z2242,(R (R Z7106 u64 64) u128 128),Z2242,Z2242⟩,⟨(R u107 Z3037 107),Z7647,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z397,(R Z5069 u78 78),Z397,Z397⟩,⟨(R (R (R Z1571 u78 78) u86 86) u90 90),Z6528,(R (R (R Z1571 u78 78) u86 86) u90 90),(R (R (R Z1571 u78 78) u86 86) u90 90)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z7264 u30 30) u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3260 u128 128),(R Z7782 u30 30),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z5273,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1861,Z6808,Z1861,Z1861⟩,⟨Z2651,(R (R Z7368 u16 16) u30 30),Z2651,Z2651⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4150 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1037,Z5771,Z1037,Z1037⟩,⟨(R u102 Z2090 102),Z6969,(R u102 Z2090 102),(R u102 Z2090 102)⟩,⟨Z2867,(R Z7536 u30 30),Z2867,Z2867⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z4763 u78 78),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1245,(R Z6248 u16 16),Z1245,Z1245⟩,⟨(R u107 (R u76 Z2278 76) 107),(R Z7174 u16 16),(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨(R Z3099 u128 128),(R (R Z7677 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z459,(R (R (R Z5135 u27 27) u78 78) u91 91),Z459,Z459⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z6700 u64 64) u128 128),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2512 113),(R Z7297 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3373,(R (R Z7845 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨(R u76 Z820 76),(R (R Z5357 u27 27) u91 91),(R u76 Z820 76),(R u76 Z820 76)⟩,⟨Z1889,(R (R Z6847 u64 64) u128 128),Z1889,Z1889⟩,⟨Z2675,Z7407,Z2675,Z2675⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4274,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u22 Z1108 22),Z5799,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z2195,(R (R Z6991 u64 64) u128 128),Z2195,Z2195⟩,⟨(R u113 Z2921 113),Z7576,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u87 Z346 87),Z4797,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R (R u26 Z1333 26) u30 30),Z6304,(R (R u26 Z1333 26) u30 30),(R (R u26 Z1333 26) u30 30)⟩,⟨(R u109 Z2321 109),Z7200,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 Z3143 109),Z7713,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u76 Z593 76),(R Z5174 u78 78),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1677 u128 128),Z6736,(R Z1677 u128 128),(R Z1677 u128 128)⟩,⟨(R u49 Z2529 49),(R Z7321 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3456⟩,⟨⟨(R Z932 u86 86),Z5411,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u102 Z1985 102),(R (R Z6900 u64 64) u128 128),(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨(R u113 Z2726 113),Z7430,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3800⟩⟩,⟨⟨⟨Z173,(R (R Z4505 u27 27) u91 91),Z173,Z173⟩,⟨(R u87 Z1187 87),Z5964,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u43 Z2225 43),Z7027,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2978,Z7614,Z2978,Z2978⟩⟩,⟨⟨(R Z378 u16 16),Z4866,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u93 Z1498 93),Z6436,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 (R u102 Z2357 102) 109),Z7236,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3203,(R (R (R Z7740 u30 30) u64 64) u128 128),Z3203,Z3203⟩⟩,⟨⟨(R u76 Z613 76),Z5204,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1781,(R Z6775 u16 16),Z1781,Z1781⟩,⟨(R u113 Z2602 113),(R Z7343 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3545⟩,⟨⟨Z997,(R (R Z5678 u27 27) u91 91),Z997,Z997⟩,⟨Z2021,(R (R Z6923 u16 16) u30 30),Z2021,Z2021⟩,⟨Z2801,(R Z7455 u30 30),Z2801,Z2801⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3984,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1024,(R (R Z5705 u27 27) u91 91),Z1024,Z1024⟩,⟨(R Z2072 u38 38),Z6947,(R Z2072 u38 38),(R Z2072 u38 38)⟩,⟨Z2844,Z7502,Z2844,Z2844⟩⟩,⟨⟨(R u65 Z231 65),Z4696,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u22 Z1217 22),(R Z6172 u16 16),(R u22 Z1217 22),(R u22 Z1217 22)⟩,⟨(R u43 Z2247 43),Z7123,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3067,(R (R Z7651 u64 64) u128 128),Z3067,Z3067⟩⟩,⟨⟨Z401,(R Z5078 u78 78),Z401,Z401⟩,⟨(R u93 Z1601 93),(R Z6536 u30 30),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R Z2484 u128 128),(R (R Z7282 u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3317,(R Z7787 u30 30),Z3317,Z3317⟩⟩,⟨⟨(R Z748 u16 16),Z5278,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1873,(R Z6820 u30 30),Z1873,Z1873⟩,⟨Z2659,(R Z7388 u16 16),Z2659,Z2659⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4172 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1041,Z5775,Z1041,Z1041⟩,⟨Z2095,(R Z6973 u30 30),Z2095,Z2095⟩,⟨Z2876,Z7552,Z2876,Z2876⟩⟩,⟨⟨Z328,(R (R Z4772 u27 27) u91 91),Z328,Z328⟩,⟨Z1254,(R (R Z6258 u16 16) u30 30),Z1254,Z1254⟩,⟨(R u45 Z2306 45),(R Z7178 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3103 u128 128),(R (R Z7684 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u76 Z489 76),(R Z5152 u78 78),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1654,Z6714,Z1654,Z1654⟩,⟨(R u113 Z2516 113),(R Z7303 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3385,(R (R Z7851 u64 64) u128 128),Z3385,Z3385⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5361 u27 27) u91 91),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u109 (R u102 Z1925 102) 109),(R Z6852 u30 30),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨Z2679,Z7413,Z2679,Z2679⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4478 u27 27) u91 91),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u87 Z1175 87),Z5846,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2202,(R (R Z7000 u64 64) u128 128),Z2202,Z2202⟩,⟨Z2946,Z7584,Z2946,Z2946⟩⟩,⟨⟨Z356,(R (R Z4842 u27 27) u91 91),Z356,Z356⟩,⟨(R u26 Z1428 26),(R Z6316 u30 30),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u109 Z2325 109),(R Z7218 u30 30),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7722 u64 64) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u76 Z599 76),(R Z5180 u78 78),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6752,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2550 113),(R Z7327 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3464⟩,⟨⟨(R Z960 u27 27),(R (R Z5665 u27 27) u91 91),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u102 Z1989 102),Z6905,(R u102 Z1989 102),(R u102 Z1989 102)⟩,⟨(R u22 Z2749 22),(R Z7435 u30 30),(R u22 Z2749 22),(R u22 Z2749 22)⟩,Z3825⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z4512 u27 27) u91 91),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u87 Z1191 87),Z5984,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u107 Z2229 107),(R (R Z7036 u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2989,Z7628,Z2989,Z2989⟩⟩,⟨⟨Z382,Z4895,Z382,Z382⟩,⟨(R u93 Z1503 93),(R Z6458 u30 30),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 (R u102 Z2363 102) 109),Z7242,(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨(R Z3207 u128 128),(R (R Z7758 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u76 Z617 76),(R (R Z5249 u27 27) u91 91),(R u76 Z617 76),(R u76 Z617 76)⟩,⟨(R u107 Z1815 107),Z6781,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2613 113),(R Z7351 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3570⟩,⟨⟨Z1001,(R (R Z5689 u27 27) u91 91),Z1001,Z1001⟩,⟨Z2043,(R Z6930 u16 16),Z2043,Z2043⟩,⟨Z2815,(R Z7459 u30 30),Z2815,Z2815⟩,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3879,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1006,(R (R Z5694 u27 27) u91 91),Z1006,Z1006⟩,⟨Z2049,Z6935,Z2049,Z2049⟩,⟨Z2821,Z7474,Z2821,Z2821⟩⟩,⟨⟨Z186,Z4574,Z186,Z186⟩,⟨(R u87 Z1196 87),Z6044,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u107 Z2235 107),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z2997 u90 90),Z7638,(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨Z390,(R Z5057 u78 78),Z390,Z390⟩,⟨(R u93 Z1513 93),Z6476,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7251,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3226,(R (R Z7765 u64 64) u128 128),Z3226,Z3226⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5255 u27 27) u91 91),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1833,(R (R Z6792 u64 64) u128 128),Z1833,Z1833⟩,⟨Z2643,(R Z7360 u16 16),Z2643,Z2643⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4032,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1029,Z5757,Z1029,Z1029⟩,⟨Z2080,Z6960,Z2080,Z2080⟩,⟨Z2853,(R Z7522 u30 30),Z2853,Z2853⟩⟩,⟨⟨Z249,Z4720,Z249,Z249⟩,⟨(R u87 Z1232 87),Z6216,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u107 Z2271 107),(R Z7140 u30 30),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z3078 u64 64),(R (R (R Z7659 u30 30) u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u1 Z414 1),(R Z5084 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 (R u87 Z1613 87) 93),(R Z6580 u30 30),(R u93 (R u87 Z1613 87) 93),(R u93 (R u87 Z1613 87) 93)⟩,⟨(R u49 Z2505 49),(R (R Z7289 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3337,(R (R (R Z7795 u30 30) u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨Z774,Z5300,Z774,Z774⟩,⟨Z1882,(R (R Z6828 u64 64) u128 128),Z1882,Z1882⟩,⟨Z2665,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2665,Z2665⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4206 u27 27) u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u22 Z1096 22),Z5780,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6980,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2887 u128 128),Z7567,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z333,Z4781,Z333,Z333⟩,⟨(R u26 Z1315 26),(R Z6288 u16 16),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u109 Z2313 109),Z7189,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u45 Z3113 45),Z7693,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u43 Z530 43),(R Z5159 u78 78),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1665,Z6720,Z1665,Z1665⟩,⟨(R u113 Z2521 113),(R Z7308 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3395⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5377,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u102 Z1975 102),(R (R Z6873 u64 64) u128 128),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2708 113),Z7421,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3767⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4496 u27 27) u91 91),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u87 Z1180 87),Z5858,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u43 Z2212 43),(R Z7006 u30 30),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u26 Z2959 26),(R Z7598 u30 30),(R u26 Z2959 26),(R u26 Z2959 26)⟩⟩,⟨⟨Z365,(R (R Z4847 u27 27) u91 91),Z365,Z365⟩,⟨(R u76 Z1459 76),Z6344,(R u76 Z1459 76),(R u76 Z1459 76)⟩,⟨(R u45 Z2330 45),(R (R Z7226 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R Z7729 u64 64) u128 128),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u76 Z606 76),(R Z5186 u78 78),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R Z1756 u38 38),(R Z6765 u16 16),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u113 Z2555 113),(R Z7333 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3501⟩,⟨⟨Z990,(R (R Z5670 u27 27) u91 91),Z990,Z990⟩,⟨(R u102 Z1994 102),Z6913,(R u102 Z1994 102),(R u102 Z1994 102)⟩,⟨Z2771,(R Z7444 u30 30),Z2771,Z2771⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3883,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1016,(R (R Z5698 u27 27) u91 91),Z1016,Z1016⟩,⟨Z2057,Z6939,Z2057,Z2057⟩,⟨(R u87 Z2831 87),Z7484,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u1 Z195 1),Z4586,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1200 87),(R Z6068 u30 30),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u107 Z2239 107),(R (R Z7081 u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3028 107),(R (R Z7642 u64 64) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z394,(R Z5066 u78 78),Z394,Z394⟩,⟨(R u93 Z1517 93),Z6496,(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨Z2435,(R Z7258 u30 30),Z2435,Z2435⟩,⟨(R Z3236 u64 64),(R Z7777 u30 30),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R Z693 u16 16),Z5270,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1853,(R (R Z6805 u64 64) u128 128),Z1853,Z1853⟩,⟨Z2648,(R (R Z7365 u16 16) u30 30),Z2648,Z2648⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4141 u27 27) u78 78) u91 91),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1033,Z5768,Z1033,Z1033⟩,⟨(R u102 Z2087 102),Z6964,(R u102 Z2087 102),(R u102 Z2087 102)⟩,⟨(R Z2864 u64 64),(R Z7532 u30 30),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z269 u38 38),(R (R (R Z4756 u27 27) u78 78) u91 91),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u87 Z1236 87),(R (R Z6232 u64 64) u128 128),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u107 (R u76 Z2275 76) 107),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨Z3093,Z7669,Z3093,Z3093⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5132 u27 27) u78 78) u91 91),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1630,(R (R (R Z6600 u30 30) u64 64) u128 128),Z1630,Z1630⟩,⟨(R u113 Z2509 113),(R Z7294 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3357,(R (R Z7839 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R u76 Z809 76),Z5310,(R u76 Z809 76),(R u76 Z809 76)⟩,⟨Z1886,Z6836,Z1886,Z1886⟩,⟨Z2672,(R Z7402 u30 30),Z2672,Z2672⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4250,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u22 Z1102 22),Z5786,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2176,Z6987,Z2176,Z2176⟩,⟨(R Z2891 u128 128),Z7571,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u87 Z342 87),Z4789,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u26 Z1322 26),Z6296,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u109 Z2317 109),(R Z7193 u30 30),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 Z3137 109),(R (R (R Z7704 u30 30) u64 64) u128 128),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u107 Z551 107),(R Z5164 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1674 u128 128),Z6727,(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u49 Z2526 49),(R Z7316 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3452⟩,⟨⟨(R u22 Z896 22),Z5381,(R u22 Z896 22),(R u22 Z896 22)⟩,⟨(R u102 Z1982 102),Z6889,(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨(R u113 Z2718 113),(R Z7425 u30 30),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3794⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4500 u27 27) u91 91),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u87 Z1184 87),Z5865,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u43 Z2222 43),(R (R Z7021 u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u26 Z2966 26),(R Z7602 u30 30),(R u26 Z2966 26),(R u26 Z2966 26)⟩⟩,⟨⟨(R Z374 u16 16),Z4863,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u93 Z1495 93),Z6384,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2336 45),Z7233,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3193,(R Z7736 u30 30),Z3193,Z3193⟩⟩,⟨⟨(R u76 Z610 76),(R (R Z5196 u27 27) u91 91),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1772,(R (R Z6770 u16 16) u30 30),Z1772,Z1772⟩,⟨(R u49 Z2576 49),(R Z7339 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3519⟩,⟨⟨Z994,(R (R Z5675 u27 27) u91 91),Z994,Z994⟩,⟨Z2017,(R Z6918 u16 16),Z2017,Z2017⟩,⟨(R Z2782 u86 86),Z7451,(R Z2782 u86 86),(R Z2782 u86 86)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z3926 u27 27) u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1020,(R (R Z5702 u27 27) u91 91),Z1020,Z1020⟩,⟨Z2067,Z6944,Z2067,Z2067⟩,⟨Z2840,Z7489,Z2840,Z2840⟩⟩,⟨⟨(R u65 Z225 65),Z4676,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u22 Z1214 22),(R Z6134 u30 30),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨(R u43 Z2243 43),(R Z7109 u30 30),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u107 Z3042 107),Z7648,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z398,(R Z5070 u78 78),Z398,Z398⟩,⟨Z1572,(R (R Z6530 u64 64) u128 128),Z1572,Z1572⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7271 u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3261 u128 128),(R Z7783 u30 30),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z724,Z5274,Z724,Z724⟩,⟨Z1862,(R Z6809 u30 30),Z1862,Z1862⟩,⟨Z2652,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z2652,Z2652⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4152 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1038,Z5772,Z1038,Z1038⟩,⟨(R u102 Z2091 102),(R (R Z6970 u64 64) u128 128),(R u102 Z2091 102),(R u102 Z2091 102)⟩,⟨Z2869,(R Z7537 u30 30),Z2869,Z2869⟩⟩,⟨⟨Z300,(R Z4764 u78 78),Z300,Z300⟩,⟨Z1246,(R Z6250 u16 16),Z1246,Z1246⟩,⟨(R u45 Z2299 45),(R Z7175 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3100 u128 128),Z7678,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u26 Z469 26),(R (R (R Z5136 u27 27) u78 78) u91 91),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z6710 u64 64) u128 128),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2513 113),(R (R Z7298 u16 16) u30 30),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3375,(R (R Z7847 u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨(R u76 Z821 76),(R (R Z5358 u27 27) u91 91),(R u76 Z821 76),(R u76 Z821 76)⟩,⟨Z1890,(R Z6849 u30 30),Z1890,Z1890⟩,⟨Z2676,(R (R Z7410 u64 64) u128 128),Z2676,Z2676⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4290,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u22 Z1111 22),Z5801,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z2197,(R Z6992 u30 30),Z2197,Z2197⟩,⟨(R u113 Z2924 113),(R (R Z7577 u64 64) u128 128),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z348,Z4798,Z348,Z348⟩,⟨Z1413,Z6308,Z1413,Z1413⟩,⟨(R u109 Z2322 109),(R (R Z7201 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 Z3145 109),Z7714,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u76 Z594 76),(R Z5175 u78 78),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6739 u30 30),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2530 49),(R Z7322 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3458⟩,⟨⟨(R (R Z934 u86 86) u90 90),Z5415,(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨(R u102 Z1986 102),(R Z6901 u16 16),(R u102 Z1986 102),(R u102 Z1986 102)⟩,⟨Z2731,Z7432,Z2731,Z2731⟩,Z3811⟩⟩,⟨⟨⟨(R u76 Z175 76),(R (R Z4506 u27 27) u91 91),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u87 Z1188 87),Z5970,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u107 Z2226 107),(R (R Z7030 u64 64) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2983,(R (R Z7617 u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨(R Z379 u16 16),Z4867,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u93 Z1499 93),(R (R Z6446 u64 64) u128 128),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2358 109),(R (R Z7237 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3204,(R (R Z7747 u64 64) u128 128),Z3204,Z3204⟩⟩,⟨⟨(R u76 Z614 76),Z5205,(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1784,(R Z6777 u16 16),Z1784,Z1784⟩,⟨(R u113 Z2603 113),(R Z7347 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3547⟩,⟨⟨Z998,(R (R Z5679 u27 27) u91 91),Z998,Z998⟩,⟨Z2022,(R Z6925 u16 16),Z2022,Z2022⟩,⟨Z2804,(R Z7456 u30 30),Z2804,Z2804⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z4002 u27 27) u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1025,(R (R Z5706 u27 27) u91 91),Z1025,Z1025⟩,⟨(R u102 Z2076 102),(R Z6950 u30 30),(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨Z2846,(R Z7503 u30 30),Z2846,Z2846⟩⟩,⟨⟨(R u65 Z232 65),Z4704,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1218,Z6186,Z1218,Z1218⟩,⟨(R u43 Z2248 43),Z7124,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z3073 u64 64),(R Z7653 u30 30),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z402,(R Z5079 u78 78),Z402,Z402⟩,⟨(R u93 Z1602 93),Z6564,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R Z2485 u128 128),Z7283,(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3319,(R Z7788 u30 30),Z3319,Z3319⟩⟩,⟨⟨(R Z749 u16 16),Z5280,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1875,Z6822,Z1875,Z1875⟩,⟨Z2661,(R Z7390 u16 16),Z2661,Z2661⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4173 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1042,Z5776,Z1042,Z1042⟩,⟨Z2100,Z6975,Z2100,Z2100⟩,⟨Z2878,(R (R Z7556 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u87 Z329 87),Z4774,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R (R Z1304 u90 90) u91 91),(R (R Z6260 u16 16) u30 30),(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,⟨(R u45 Z2307 45),(R Z7183 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3104 u128 128),(R (R Z7686 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u76 Z500 76),(R Z5153 u78 78),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1656,(R Z6715 u16 16),Z1656,Z1656⟩,⟨(R u113 Z2517 113),(R Z7304 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3388,(R (R Z7852 u64 64) u128 128),Z3388,Z3388⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5362 u27 27) u91 91),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u109 Z1931 109),(R Z6853 u30 30),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2680,(R Z7414 u30 30),Z2680,Z2680⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4480 u27 27) u91 91),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z1176 87),Z5852,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2203,(R Z7002 u30 30),Z2203,Z2203⟩,⟨Z2947,(R (R Z7587 u64 64) u128 128),Z2947,Z2947⟩⟩,⟨⟨Z357,(R (R Z4843 u27 27) u91 91),Z357,Z357⟩,⟨Z1431,Z6326,Z1431,Z1431⟩,⟨(R u109 Z2326 109),Z7220,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3158,Z7723,Z3158,Z3158⟩⟩,⟨⟨(R u76 Z602 76),(R Z5181 u78 78),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1731,(R Z6755 u30 30),Z1731,Z1731⟩,⟨(R u113 Z2551 113),(R Z7328 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3465⟩,⟨⟨(R u87 Z968 87),(R (R Z5666 u27 27) u91 91),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u102 Z1990 102),Z6906,(R u102 Z1990 102),(R u102 Z1990 102)⟩,⟨(R Z2755 u38 38),Z7438,(R Z2755 u38 38),(R Z2755 u38 38)⟩,Z3826⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4562,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u87 Z1192 87),Z5988,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u107 Z2230 107),(R Z7053 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2993,(R (R Z7629 u64 64) u128 128),Z2993,Z2993⟩⟩,⟨⟨Z383,Z4896,Z383,Z383⟩,⟨(R u93 Z1506 93),(R Z6460 u30 30),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7244,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3208 u128 128),Z7759,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z618,(R (R Z5251 u27 27) u91 91),Z618,Z618⟩,⟨(R u107 Z1819 107),(R Z6784 u30 30),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2614 113),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3613⟩,⟨⟨Z1002,(R (R Z5690 u27 27) u91 91),Z1002,Z1002⟩,⟨Z2044,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2044,Z2044⟩,⟨(R u87 Z2817 87),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u87 Z2817 87),(R u87 Z2817 87)⟩,Z3875⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30132 ok30132)
