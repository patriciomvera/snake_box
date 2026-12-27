import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s35244 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 141304358953199) (lf 7674728343549600366652) (lf 90117)) (node (lf 126456052433063) (lf 1080969473349386256) (lf 126456052433063) (lf 126456052433063)) (node (lf 532541) (lf 9298077847537477845046) (lf 532541) (lf 532541)) (node (lf 1990885) (lf 936852082156765244) (lf 1990885) (lf 1990885))) (node (node (lf 1138699) (lf 3260721) (lf 1138699) (lf 1138699)) (node (lf 25841409253391) (lf 16107421726) (lf 25841409253391) (lf 25841409253391)) (node (lf 8560262142083443769540) (lf 1004406080123928584) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16846266603) (lf 738665108900970504) (lf 16846266603) (lf 16846266603))) (node (node (lf 1140973581) (lf 3342701) (lf 1140973581) (lf 1140973581)) (node (lf 64325524299813) (lf 109964048269376) (lf 64325524299813) (lf 64325524299813)) (node (lf 53331750363153) (lf 1004392886789505044) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507192074449) (lf 6936741461720796839950) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12282159251) (lf 16644595832) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550665754) (lf 95669054816302) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510288969) (lf 1071972720931880998) (lf 6510288969) (lf 6510288969)) (node (lf 16577880247) (lf 1153049058962374692) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1089541) (lf 141304224751857) (lf 1089541) (lf 1089541)) (node (lf 7046832165) (lf 109961363914776) (lf 7046832165) (lf 7046832165)) (node (lf 46734412161093) (lf 1144050653250650170) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693605) (lf 1071972722542493758) (lf 7315693605) (lf 7315693605))) (node (node (lf 9887797105876965343236) (lf 3244349) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 131404458746027) (lf 16912842876) (lf 131404458746027) (lf 131404458746027)) (node (lf 42336231399437) (lf 140752454746120) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104396091627) (lf 882780298319101960) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5435957257) (lf 3391869) (lf 5435957257) (lf 5435957257)) (node (lf 1098977826827436180) (lf 113263388508236) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1728595) (lf 1062965520469164052) (lf 1728595) (lf 1728595)) (node (lf 16846332147) (lf 1153011674492731412) (lf 16846332147) (lf 16846332147))) (node (node (lf 118757524668552) (lf 107214598307894) (lf 118757524668552) (lf 118757524668552)) (node (lf 139100905971885) (lf 113261241172046) (lf 139100905971885) (lf 139100905971885)) (node (lf 680011) (lf 1044957720505810986) (lf 680011) (lf 680011)) (node (lf 1153058410315284696) (lf 8560136018197622521894) (lf 1153058410315284696) (lf 1153058410315284696)))) (node (node (node (lf 13221798021) (lf 3350935) (lf 13221798021) (lf 13221798021)) (node (lf 129204227498123) (lf 7084333434206809341976) (lf 129204227498123) (lf 129204227498123)) (node (lf 1630279) (lf 131955086327884) (lf 1630279) (lf 1630279)) (node (lf 7986864231) (lf 140751650029648) (lf 7986864231) (lf 7986864231))) (node (node (lf 918828891447050372) (lf 3457357) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 32439284441139) (lf 12080070708) (lf 32439284441139) (lf 32439284441139)) (node (lf 121509793800333) (lf 950367282910494732) (lf 121509793800333) (lf 121509793800333)) (node (lf 8855504637150434525356) (lf 8707800026287440527368) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10134659219) (lf 13087473688) (lf 10134659219) (lf 10134659219)) (node (lf 1107986125593821334) (lf 138552693194836) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9003002018649834406036) (lf 950367284521107492) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104933028083) (lf 6567788577942053109796) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 999903581552427150) (lf 6715299469142098378768) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 69823350956063) (lf 9371810776238875213870) (lf 69823350956063) (lf 69823350956063)) (node (lf 1728667) (lf 122608700391472) (lf 1728667) (lf 1728667)) (node (lf 2072701) (lf 1098976173398310960) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1677860873) (lf 3440927) (lf 1677860873) (lf 1677860873)) (node (lf 846771849111306380) (lf 7822338305145354944536) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 99135754527527676485877768) (lf 1004379691844468744) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136904835915977) (lf 140753461993582) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 113811198713999) (lf 3490139) (lf 113811198713999) (lf 113811198713999)) (node (lf 3557187621) (lf 116560447045686) (lf 3557187621) (lf 3557187621)) (node (lf 131405666967695) (lf 116008006582286) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203907735727) (lf 846753699786522636) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 99516071190661) (lf 1597612) (lf 99516071190661) (lf 99516071190661)) (node (lf 991285) (lf 7084333437505344225310) (lf 991285) (lf 991285)) (node (lf 2023641) (lf 116009617195046) (lf 2023641) (lf 2023641)) (node (lf 9298276040563618513076) (lf 7674647265562168016932) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1351717) (lf 16107307024) (lf 1351717) (lf 1351717)) (node (lf 140200686117023) (lf 7084369478396991160372) (lf 140200686117023) (lf 140200686117023)) (node (lf 778319) (lf 1004407182454145074) (lf 778319) (lf 778319)) (node (lf 141304224522429) (lf 1062963868517138480) (lf 141304224522429) (lf 141304224522429))))) (node (node (node (node (lf 77978150488493595035746308) (lf 140204310388927) (lf 1153035866433257532) (lf 77978150488493595035746308)) (node (lf 3288653861) (lf 1080977169930895376) (lf 3288653861) (lf 3288653861)) (node (lf 12953567420) (lf 954868679756480570) (lf 12953567420) (lf 12953567420)) (node (lf 1892547) (lf 1062965523153518652) (lf 1892547) (lf 1892547))) (node (node (lf 9597722763) (lf 3227955) (lf 9597722763) (lf 9597722763)) (node (lf 61026049810447) (lf 11678351406) (lf 61026049810447) (lf 61026049810447)) (node (lf 8560262142083443769480) (lf 936823494854443016) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040943819) (lf 8560027915313891016712) (lf 16040943819) (lf 16040943819))) (node (node (lf 26939175854089) (lf 3482023) (lf 26939175854089) (lf 26939175854089)) (node (lf 103915996995733) (lf 12885688384) (lf 103915996995733) (lf 103915996995733)) (node (lf 132505178595529) (lf 1004396185324437524) (lf 132505178595529) (lf 132505178595529)) (node (lf 141303419347153) (lf 140747018207246) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 6715326495144419672198) (lf 900827138461597726) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1548349) (lf 131953476337716) (lf 1548349) (lf 1548349)) (node (lf 5973286937) (lf 140751649685542) (lf 5973286937) (lf 5973286937)) (node (lf 9372063017957968363702) (lf 8781415882289246978086) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 4630618117) (lf 1157564759124410608) (lf 4630618117) (lf 4630618117)) (node (lf 401417) (lf 10201333784) (lf 401417) (lf 401417)) (node (lf 97926681115943859833552900) (lf 1080976073640476736) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906709733) (lf 140752455188542) (lf 15906709733) (lf 15906709733))) (node (node (lf 1207006482650996740) (lf 3350935) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 131403384938639) (lf 11677417518) (lf 131403384938639) (lf 131403384938639)) (node (lf 51132458639373) (lf 1004392886252634124) (lf 51132458639373) (lf 51132458639373)) (node (lf 130307900154029) (lf 1098953083654111240) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 114908697059469) (lf 3539325) (lf 114908697059469) (lf 114908697059469)) (node (lf 4228309043) (lf 136353133035596) (lf 4228309043) (lf 4228309043)) (node (lf 1990867) (lf 140751649538068) (lf 1990867) (lf 1990867)) (node (lf 16846315699) (lf 6936777493816350752788) (lf 16846315699) (lf 16846315699))) (node (node (lf 10671579283) (lf 918844288233209928) (lf 10671579283) (lf 10671579283)) (node (lf 138551150149804) (lf 7600869301964008489006) (lf 138551150149804) (lf 138551150149804)) (node (lf 1007643) (lf 1098994318964588586) (lf 1007643) (lf 1007643)) (node (lf 2056315) (lf 1153025969352065062) (lf 2056315) (lf 2056315)))) (node (node (node (lf 2617368583) (lf 3178765) (lf 2617368583) (lf 2617368583)) (node (lf 128654404575370) (lf 9150395792063801491480) (lf 128654404575370) (lf 128654404575370)) (node (lf 15503794375) (lf 131955220545614) (lf 15503794375) (lf 15503794375)) (node (lf 16577798375) (lf 1071984269629177960) (lf 16577798375) (lf 16577798375))) (node (node (lf 43433863553039) (lf 3457359) (lf 43433863553039) (lf 43433863553039)) (node (lf 92487031319405306755432466) (lf 113261777895476) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8707800064226900869260) (lf 1062965519932293132) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 69826438324271) (lf 8707908112678497615880) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 12013756563) (lf 878300893584719896) (lf 12013756563) (lf 12013756563)) (node (lf 3691421721) (lf 16912449632) (lf 3691421721) (lf 3691421721)) (node (lf 729159) (lf 1044951123033391140) (lf 729159) (lf 729159)) (node (lf 139104664576181) (lf 1153012775078117412) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 6509813785) (lf 86871082516496) (lf 6509813785) (lf 6509813785)) (node (lf 34638576082975) (lf 1080973873409228846) (lf 34638576082975) (lf 34638576082975)) (node (lf 9224371956932425629850) (lf 127558314950704) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 14020088513050675347548) (lf 936852081955274800) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 84122371432583) (lf 3227941) (lf 84122371432583) (lf 84122371432583)) (node (lf 1062952877763625100) (lf 1116976278525444120) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 110514274869385) (lf 950349690455752712) (lf 110514274869385) (lf 110514274869385)) (node (lf 136905372803273) (lf 5239505895649074839560) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 96217938911367) (lf 3440993) (lf 96217938911367) (lf 96217938911367)) (node (lf 33538661834773) (lf 138550679928886) (lf 33538661834773) (lf 33538661834773)) (node (lf 8781650092566125265038) (lf 950363984509779982) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203773452463) (lf 140746883989516) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 810731505810817156) (lf 1597498) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8120705049) (lf 819742000042917918) (lf 8120705049) (lf 8120705049)) (node (lf 1728663) (lf 950362886608748582) (lf 1728663) (lf 1728663)) (node (lf 9298276040562678857908) (lf 9002812838871671652388) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 125905692565637) (lf 774706006990241808) (lf 125905692565637) (lf 125905692565637)) (node (lf 140200551768223) (lf 954862083492184116) (lf 140200551768223) (lf 140200551768223)) (node (lf 2089183) (lf 1044951123972915250) (lf 2089183) (lf 2089183)) (node (lf 9445872513900345000124) (lf 1099005860212703280) (lf 9445872513900345000124) (lf 9445872513900345000124))))) (node (node (node (node (lf 1597573) (lf 9445881518900173848766) (lf 1153055657642852412) (lf 1597573)) (node (lf 401447) (lf 1135039057157390352) (lf 401447) (lf 401447)) (node (lf 17181450430) (lf 1144019866924613690) (lf 17181450430) (lf 17181450430)) (node (lf 1089999768121016514) (lf 140752455172156) (lf 1089999768121016514) (lf 1089999768121016514))) (node (node (lf 10403045515) (lf 3178809) (lf 10403045515) (lf 10403045515)) (node (lf 61027123585039) (lf 12886310976) (lf 61027123585039) (lf 61027123585039)) (node (lf 13893214411) (lf 1044951121154342920) (lf 13893214411) (lf 13893214411)) (node (lf 9224444023324234301610) (lf 6567788562548890320904) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 44533509398543) (lf 3342709) (lf 44533509398543) (lf 44533509398543)) (node (lf 134702322573461) (lf 139650862661696) (lf 134702322573461) (lf 134702322573461)) (node (lf 114912724066449) (lf 950362885400789012) (lf 114912724066449) (lf 114912724066449)) (node (lf 1085498367919587536) (lf 8781496933888400261134) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 204809) (lf 112163273670732) (lf 204809) (lf 204809)) (node (lf 68723839311925) (lf 918844286689706056) (lf 68723839311925) (lf 68723839311925)) (node (lf 14564368537) (lf 950357389318963242) (lf 14564368537) (lf 14564368537)) (node (lf 8121131097) (lf 936839987327270950) (lf 8121131097) (lf 8121131097)))) (node (node (node (lf 10000343173) (lf 1157564758855909568) (lf 10000343173) (lf 10000343173)) (node (lf 1400875) (lf 139648178307096) (lf 1400875) (lf 1400875)) (node (lf 117111478853765) (lf 131954281021504) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443613413) (lf 1062965523690389572) (lf 16443613413) (lf 16443613413))) (node (node (lf 95117487743109) (lf 3260741) (lf 95117487743109) (lf 95117487743109)) (node (lf 1071961176664260750) (lf 113261375242286) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 100344827939109294114947084) (lf 1004396184787566604) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104396091565) (lf 9002812823478508863496) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 936828446616682632) (lf 3441023) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 105015642841255) (lf 13825212494) (lf 105015642841255) (lf 105015642841255)) (node (lf 64327403610133) (lf 1004396186398179364) (lf 64327403610133) (lf 64327403610133)) (node (lf 68727597867061) (lf 7010609506107596963860) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 2080595983) (lf 954875284275494988) (lf 2080595983) (lf 2080595983)) (node (lf 35738356244527) (lf 819750796135940142) (lf 35738356244527) (lf 35738356244527)) (node (lf 1810635) (lf 116010422517808) (lf 1810635) (lf 1810635)) (node (lf 8523833451) (lf 855777391849898026) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 13355786375) (lf 3293453) (lf 13355786375) (lf 13355786375)) (node (lf 130303739125925) (lf 7379562404179991855128) (lf 130303739125925) (lf 130303739125925)) (node (lf 8486430125394151096454) (lf 1135039061720793172) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911015) (lf 140753059438696) (lf 16040911015) (lf 16040911015))) (node (node (lf 87420906365067) (lf 3424597) (lf 87420906365067) (lf 87420906365067)) (node (lf 133602945163411) (lf 136351522422836) (lf 133602945163411) (lf 133602945163411)) (node (lf 1695823) (lf 1099000914021089292) (lf 1695823) (lf 1695823)) (node (lf 13503516619794991923246) (lf 7674485122781442850828) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 46732801155093) (lf 918841536568459288) (lf 46732801155093) (lf 46732801155093)) (node (lf 8120705079) (lf 17047617662) (lf 8120705079) (lf 8120705079)) (node (lf 974931) (lf 1071972720797663268) (lf 974931) (lf 974931)) (node (lf 139104933028021) (lf 846766893926055972) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 4362280977) (lf 100065222246416) (lf 4362280977) (lf 4362280977)) (node (lf 69823216672815) (lf 927837187193028654) (lf 69823216672815) (lf 69823216672815)) (node (lf 6241820749) (lf 130856849883184) (lf 6241820749) (lf 6241820749)) (node (lf 141304224768245) (lf 140750105313328) (lf 141304224768245) (lf 141304224768245)))) (node (node (node (lf 110510650499205) (lf 3162411) (lf 110510650499205) (lf 110510650499205)) (node (lf 26941189349391) (lf 100066161770526) (lf 26941189349391) (lf 26941189349391)) (node (lf 128107132035269) (lf 950352988990685192) (lf 128107132035269) (lf 128107132035269)) (node (lf 1117024664621465800) (lf 1152998479547695112) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 6420178585566483398790) (lf 3162467) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 64324987412501) (lf 13690830906) (lf 64324987412501) (lf 64324987412501)) (node (lf 53331750412365) (lf 1044951121556996110) (lf 53331750412365) (lf 53331750412365)) (node (lf 8855513644349823500462) (lf 1153024868095590412) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 954862087250813060) (lf 13825064995) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 34638710399019) (lf 1134993975837933598) (lf 34638710399019) (lf 34638710399019)) (node (lf 2023623) (lf 950367284655325222) (lf 2023623) (lf 2023623)) (node (lf 8523800691) (lf 8560136017098110894116) (lf 8523800691) (lf 8523800691))) (node (node (lf 125356406513796) (lf 900814493138354192) (lf 125356406513796) (lf 125356406513796)) (node (lf 1144019871287591070) (lf 1135039059573309492) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 942181) (lf 1071972721737187378) (lf 942181) (lf 942181)) (node (lf 2089087) (lf 1153024870645727282) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1204363) (lf 141304359002305) (lf 1153051259730493502) (lf 1204363)) (node (lf 860199) (lf 98966247473176) (lf 860199) (lf 860199)) (node (lf 1614019) (lf 1117004865827602490) (lf 1614019) (lf 1614019)) (node (lf 7047258181) (lf 1044951124778221630) (lf 7047258181) (lf 7047258181))) (node (node (lf 13624500363) (lf 3506491) (lf 13624500363) (lf 13624500363)) (node (lf 105015105904807) (lf 14228488276) (lf 105015105904807) (lf 105015105904807)) (node (lf 13893197963) (lf 1071972718918615048) (lf 13893197963) (lf 13893197963)) (node (lf 1639370194860933196) (lf 1153012773199069192) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 3288473613) (lf 3449251) (lf 3288473613) (lf 3288473613)) (node (lf 134702322458773) (lf 16107765832) (lf 134702322458773) (lf 134702322458773)) (node (lf 941365585509941392) (lf 1004410478975811604) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1990771) (lf 1153049057485979662) (lf 1990771) (lf 1990771))) (node (node (lf 972861642219094152) (lf 927848737299611694) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1423205656265465908) (lf 954875282731991116) (lf 1423205656265465908) (lf 1423205656265465908)) (node (lf 1117012018828214424) (lf 950367284923760682) (lf 1117012018828214424) (lf 1117012018828214424)) (node (lf 141303956283625) (lf 140748628820006) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 11074117765) (lf 3252619) (lf 11074117765) (lf 11074117765)) (node (lf 10994736881380117200906) (lf 9150296712871999160344) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 7822338331541218279556) (lf 1080980472223924296) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443547813) (lf 1044951125986181200) (lf 16443547813) (lf 16443547813))) (node (node (lf 774698310208405636) (lf 3408201) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 35737416622097) (lf 136351119769646) (lf 35737416622097) (lf 35737416622097)) (node (lf 114912724033677) (lf 1004400582834143244) (lf 114912724033677) (lf 114912724033677)) (node (lf 130307497500845) (lf 7674701293364533772296) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 114358941221000) (lf 13087408144) (lf 114358941221000) (lf 114358941221000)) (node (lf 135802505322663) (lf 139651802185806) (lf 135802505322663) (lf 135802505322663)) (node (lf 102762974726248130400632852) (lf 950362886474530852) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 112434676557187077582389300) (lf 9002947938064399990804) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 105014031999119) (lf 83572547584016) (lf 105014031999119) (lf 105014031999119)) (node (lf 35738356211743) (lf 1116988373153038382) (lf 35738356211743) (lf 35738356211743)) (node (lf 2056415) (lf 122608163455024) (lf 2056415) (lf 2056415)) (node (lf 16980599019) (lf 8781496949281563050026) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 11208417415) (lf 3227925) (lf 11208417415) (lf 11208417415)) (node (lf 103915460010125) (lf 864774697781821464) (lf 103915460010125) (lf 103915460010125)) (node (lf 57729259970569) (lf 1135043461646352504) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 1099008066416705644) (lf 1908841) (lf 1908841))) (node (node (lf 96216999387271) (lf 3490135) (lf 96216999387271) (lf 96216999387271)) (node (lf 133052988022930) (lf 105565330604086) (lf 133052988022930) (lf 133052988022930)) (node (lf 100949364644900102929465414) (lf 1004392886386851854) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140203907735783) (lf 9002677717688710758412) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10182981059645284720644) (lf 1135014318682636312) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 532533) (lf 819749700785061918) (lf 532533) (lf 532533)) (node (lf 103367511432038938879508502) (lf 140751649669156) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 139104664461525) (lf 1098968476816900132) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 303139) (lf 112159850332176) (lf 303139) (lf 303139)) (node (lf 106115691372703) (lf 1116988373153349678) (lf 106115691372703) (lf 106115691372703)) (node (lf 16980353237) (lf 17181696048) (lf 16980353237) (lf 16980353237)) (node (lf 139105067245757) (lf 936856480001851440) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 900799099506311300) (lf 3326251) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 61026184060967) (lf 112160789856286) (lf 61026184060967) (lf 61026184060967)) (node (lf 128106595131529) (lf 950357387037261832) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315742763) (lf 1152999579059339272) (lf 7315742763) (lf 7315742763))) (node (node (lf 7600842271574581174406) (lf 3195245) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 3557072917) (lf 1966138) (lf 3557072917) (lf 3557072917)) (node (lf 53331750412305) (lf 1071979316391034894) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507192107241) (lf 747675606690611214) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10671562903) (lf 786467) (lf 10671562903) (lf 10671562903)) (node (lf 34638576115755) (lf 1116979577060327454) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510288981) (lf 1044951123167608870) (lf 6510288981) (lf 6510288981)) (node (lf 17114800375) (lf 8560226089090658467876) (lf 17114800375) (lf 17114800375))) (node (node (lf 100617059360903) (lf 7527082309176361648144) (lf 100617059360903) (lf 100617059360903)) (node (lf 35738356260913) (lf 1144014369366425654) (lf 35738356260913) (lf 35738356260913)) (node (lf 942147) (lf 140751649783858) (lf 942147) (lf 942147)) (node (lf 14093884494345342271550) (lf 9003074055346641010738) (lf 14093884494345342271550) (lf 14093884494345342271550)))))) (node (node (node (node (node (lf 155653) (lf 141304358953151) (lf 8560172059089269456956) (lf 155653)) (node (lf 126455515504774) (lf 9298023783451228373008) (lf 126455515504774) (lf 126455515504774)) (node (lf 4362575921) (lf 1135007169977778230) (lf 4362575921) (lf 4362575921)) (node (lf 1876163) (lf 950373883201585212) (lf 1876163) (lf 1876163))) (node (node (lf 1006739467) (lf 3309873) (lf 1006739467) (lf 1006739467)) (node (lf 61026049810471) (lf 136350046027806) (lf 61026049810471) (lf 61026049810471)) (node (lf 7969930299079227113608) (lf 950363984107126792) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906726091) (lf 6567779555349635563528) (lf 15906726091) (lf 15906726091))) (node (node (lf 26939175854093) (lf 3162479) (lf 26939175854093) (lf 26939175854093)) (node (lf 64325524299797) (lf 112163071557696) (lf 64325524299797) (lf 64325524299797)) (node (lf 114912858317001) (lf 950350790772703252) (lf 114912858317001) (lf 114912858317001)) (node (lf 141303419363537) (lf 846754799298150414) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10671546503) (lf 16913031292) (lf 10671546503) (lf 10671546503)) (node (lf 94905178124558541550600218) (lf 900815594529030190) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8120967257) (lf 1071979318001647654) (lf 8120967257) (lf 8120967257)) (node (lf 17114783975) (lf 1153055656032239652) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 872488965) (lf 141304224751809) (lf 872488965) (lf 872488965)) (node (lf 303113) (lf 112160387203096) (lf 303113) (lf 303113)) (node (lf 55531042054213) (lf 1144052852273938490) (lf 55531042054213) (lf 55531042054213)) (node (lf 7852564549) (lf 1071979319612260414) (lf 7852564549) (lf 7852564549))) (node (node (lf 9887797105876965343236) (lf 3277117) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 131403384971407) (lf 17047060606) (lf 131403384971407) (lf 131403384971407)) (node (lf 59928820162629) (lf 1004380791624548364) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057873069) (lf 936823494652854280) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 44533509398537) (lf 3416479) (lf 44533509398537) (lf 44533509398537)) (node (lf 9002857884217955877012) (lf 116561923440716) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 696403) (lf 1062972117538930708) (lf 696403) (lf 696403)) (node (lf 16443662515) (lf 6936723450620822208532) (lf 16443662515) (lf 16443662515))) (node (node (lf 1269787) (lf 1135014320695902262) (lf 1269787) (lf 1269787)) (node (lf 105565801316524) (lf 136355549380728) (lf 105565801316524) (lf 105565801316524)) (node (lf 679963) (lf 1062965521945559082) (lf 679963) (lf 679963)) (node (lf 1121531563521933528) (lf 8781496947082539794470) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 7231862348606289805445) (lf 3416479) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 95669055742090) (lf 1080959578281459736) (lf 95669055742090) (lf 95669055742090)) (node (lf 5302198343) (lf 9298276018015710412876) (lf 5302198343) (lf 5302198343)) (node (lf 7449927751) (lf 1062977069569114216) (lf 7449927751) (lf 7449927751))) (node (node (lf 918828891648401540) (lf 3359055) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 92484965266054652776169490) (lf 105565196386356) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 130305886822541) (lf 950373879980359692) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298226494919463764140) (lf 8781587002582412951560) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10403094675) (lf 878288798956634136) (lf 10403094675) (lf 10403094675)) (node (lf 1107989974220062870) (lf 139652204838996) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9002984002601856041108) (lf 1004410480049553444) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 136905641320661) (lf 6936723459416915230756) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 8191210140077751713934) (lf 7084234350616960499728) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 34638576148527) (lf 7527172397661583638574) (lf 34638576148527) (lf 34638576148527)) (node (lf 2056395) (lf 114354779979824) (lf 2056395) (lf 2056395)) (node (lf 68727732084797) (lf 140749434142768) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 4899086345) (lf 3490079) (lf 4899086345) (lf 4899086345)) (node (lf 1062952877763674276) (lf 954846690329395224) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 99135754527527676485861384) (lf 950337595827666952) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136905372803301) (lf 140753462091886) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 96217938911371) (lf 3318163) (lf 96217938911371) (lf 96217938911371)) (node (lf 3557187605) (lf 12214599734) (lf 3557187605) (lf 3557187605)) (node (lf 8781650092566125297862) (lf 122605076348942) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507191861423) (lf 936825693676109836) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 117108257235077) (lf 13087653934) (lf 117108257235077) (lf 117108257235077)) (node (lf 8120606745) (lf 9371729702649489375262) (lf 8120606745) (lf 8120606745)) (node (lf 1777815) (lf 122606686961702) (lf 1777815) (lf 1777815)) (node (lf 9298276040563618382004) (lf 8560090981101837107236) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 10773348927598900822020) (lf 136349106503696) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 105015642808479) (lf 9150404814656219037748) (lf 105015642808479) (lf 105015642808479)) (node (lf 1040479) (lf 950367285460631602) (lf 1040479) (lf 1040479)) (node (lf 139104664527037) (lf 1098992666072973360) (lf 139104664527037) (lf 139104664527037))))) (node (node (node (node (lf 1106053) (lf 9445881521099734106334) (lf 1153049060572987452) (lf 1106053)) (node (lf 319525) (lf 131951059795984) (lf 319525) (lf 319525)) (node (lf 140750441922748) (lf 131954280759354) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990891) (lf 1071972722408276028) (lf 1990891) (lf 1990891))) (node (node (lf 10403029131) (lf 3277107) (lf 10403029131) (lf 10403029131)) (node (lf 34637770711055) (lf 12081004596) (lf 34637770711055) (lf 34637770711055)) (node (lf 8560262142083443753096) (lf 950373879711924232) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040943787) (lf 9002749773083725561864) (lf 16040943787) (lf 16040943787))) (node (node (lf 44531361898505) (lf 3178869) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702859460787) (lf 16107700288) (lf 134702859460787) (lf 134702859460787)) (node (lf 114912858284177) (lf 116008409235476) (lf 114912858284177) (lf 114912858284177)) (node (lf 141303419314385) (lf 8781451897892126474254) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1253401) (lf 107212987695134) (lf 1253401) (lf 1253401)) (node (lf 35738222026805) (lf 900819992575541302) (lf 35738222026805) (lf 35738222026805)) (node (lf 8120901657) (lf 140752454991910) (lf 8120901657) (lf 8120901657)) (node (lf 2039929) (lf 801731996492890150) (lf 2039929) (lf 2039929)))) (node (node (node (lf 2483200005) (lf 9482770506747171700928) (lf 2483200005) (lf 2483200005)) (node (lf 860209) (lf 16107372568) (lf 860209) (lf 860209)) (node (lf 117111747322053) (lf 9298077853035035983936) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443580645) (lf 950373883738456132) (lf 16443580645) (lf 16443580645))) (node (node (lf 95117487743115) (lf 3547567) (lf 95117487743115) (lf 95117487743115)) (node (lf 131404458745999) (lf 105564793733166) (lf 131404458745999) (lf 131404458745999)) (node (lf 59928551661581) (lf 950350790235832332) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091621) (lf 140746615554056) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 114908697059465) (lf 3359103) (lf 114908697059465) (lf 114908697059465)) (node (lf 3691405351) (lf 138552156323916) (lf 3691405351) (lf 3691405351)) (node (lf 1728659) (lf 950350791846445092) (lf 1728659) (lf 1728659)) (node (lf 9224480056519836713138) (lf 8707664924895688933396) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10671579275) (lf 927851487487967304) (lf 10671579275) (lf 10671579275)) (node (lf 1135012671898681516) (lf 819750793585803310) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 104576584825608356753915930) (lf 1099000916034355242) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8523849851) (lf 1153029267886997542) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 9597689991) (lf 3195149) (lf 9597689991) (lf 9597689991)) (node (lf 128654538793098) (lf 7084369463003828371480) (lf 128654538793098) (lf 128654538793098)) (node (lf 13490512007) (lf 1117009263874277460) (lf 13490512007) (lf 13490512007)) (node (lf 15638257863) (lf 1099005866588143720) (lf 15638257863) (lf 15638257863))) (node (node (lf 43433863667727) (lf 3539279) (lf 43433863667727) (lf 43433863667727)) (node (lf 100617462112403) (lf 116560312827956) (lf 100617462112403) (lf 100617462112403)) (node (lf 8707854109071898132620) (lf 1071972719187050508) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 69826438291503) (lf 1153051256106614792) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7748434236364146507923) (lf 878301993096364056) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8120623157) (lf 17046683744) (lf 8120623157) (lf 8120623157)) (node (lf 974937) (lf 1044957720103157796) (lf 974937) (lf 974937)) (node (lf 134706483601589) (lf 6567806592340562624548) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 4362330129) (lf 11543904272) (lf 4362330129) (lf 4362330129)) (node (lf 69823216705583) (lf 9150485876150976970798) (lf 69823216705583) (lf 69823216705583)) (node (lf 6510321749) (lf 129756532932656) (lf 6510321749) (lf 6510321749)) (node (lf 14020088513050675216444) (lf 1044938474622779440) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 110510650499207) (lf 3309861) (lf 110510650499207) (lf 110510650499207)) (node (lf 1433647) (lf 11544018974) (lf 1433647) (lf 1433647)) (node (lf 128107132035271) (lf 1004392885984198664) (lf 128107132035271) (lf 128107132035271)) (node (lf 1117024664621465828) (lf 630578717843881992) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 113810124955783) (lf 3473761) (lf 113810124955783) (lf 113810124955783)) (node (lf 64325524299827) (lf 139650191573046) (lf 64325524299827) (lf 64325524299827)) (node (lf 8781650092016033906830) (lf 1004407180038225934) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203773255855) (lf 9002812825677532119052) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 954846693886673028) (lf 13087801408) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 991257) (lf 9297978755151535980574) (lf 991257) (lf 991257)) (node (lf 1827015) (lf 1004406082137194534) (lf 1827015) (lf 1827015)) (node (lf 2023543) (lf 1153019372147982372) (lf 2023543) (lf 2023543))) (node (node (lf 98967590576260) (lf 711647912404434960) (lf 98967590576260) (lf 98967590576260)) (node (lf 864796144030826654) (lf 1080980470881746996) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1826975) (lf 1044957721042681906) (lf 1826975) (lf 1826975)) (node (lf 9445872513899808129212) (lf 140753058463792) (lf 9445872513899808129212) (lf 9445872513899808129212))))) (node (node (node (node (lf 1138823) (lf 9408965512754617893054) (lf 1153029269497610302) (lf 1138823)) (node (lf 3288653833) (lf 86871619387416) (lf 3288653833) (lf 3288653833)) (node (lf 17181450428) (lf 131954817695802) (lf 17181450428) (lf 17181450428)) (node (lf 1876069) (lf 950367286265937982) (lf 1876069) (lf 1876069))) (node (node (lf 11476787339) (lf 3227961) (lf 11476787339) (lf 11476787339)) (node (lf 91276186993368266130636814) (lf 13423181896) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 15772262603) (lf 1044957718224109576) (lf 15772262603) (lf 15772262603)) (node (lf 1941613) (lf 6936723444023752441864) (lf 1941613) (lf 1941613))) (node (node (lf 1140957193) (lf 3252619) (lf 1140957193) (lf 1140957193)) (node (lf 103915996881045) (lf 112163608428616) (lf 103915996881045) (lf 103915996881045)) (node (lf 132505178579089) (lf 950363984912433172) (lf 132505178579089) (lf 132505178579089)) (node (lf 1153054011731837136) (lf 1153024868229808142) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 84122774184073) (lf 13087637600) (lf 84122774184073) (lf 84122774184073)) (node (lf 1423172670715281460) (lf 927851485944463432) (lf 1423172670715281460) (lf 1423172670715281460)) (node (lf 16711885001) (lf 950362886877184042) (lf 16711885001) (lf 16711885001)) (node (lf 13872496543863466164312) (lf 1044926379994775590) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 11074084997) (lf 1157563659344281792) (lf 11074084997) (lf 11074084997)) (node (lf 10994520702000933650442) (lf 6715326495137909162008) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 125908377247941) (lf 1117024661869101120) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676933) (lf 1071972722945146948) (lf 15906676933) (lf 15906676933))) (node (node (lf 112709673787525) (lf 3293509) (lf 112709673787525) (lf 112709673787525)) (node (lf 1071961176664227982) (lf 116559910174766) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 112713566560397) (lf 116007872364556) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057627309) (lf 7674692286165279014920) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 936828446616682632) (lf 3473791) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 105015642841239) (lf 16107814990) (lf 105015642841239) (lf 105015642841239)) (node (lf 64327135043605) (lf 122606552743972) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528306045013) (lf 9002857866071852417044) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 4228112399) (lf 16107724896) (lf 4228112399) (lf 4228112399)) (node (lf 35738356244511) (lf 9150404811357684154414) (lf 35738356244511) (lf 35738356244511)) (node (lf 2056413) (lf 122607492284464) (lf 2056413) (lf 2056413)) (node (lf 8523833403) (lf 140748897255466) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 10134610055) (lf 3326221) (lf 10134610055) (lf 10134610055)) (node (lf 103915460059277) (lf 7527136356769936703512) (lf 103915460059277) (lf 103915460059277)) (node (lf 1646665) (lf 138554572243040) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 1071986467847127148) (lf 16577781927) (lf 16577781927))) (node (node (lf 96216999387275) (lf 3473749) (lf 96216999387275) (lf 96216999387275)) (node (lf 100067639189650) (lf 138550545711156) (lf 100067639189650) (lf 100067639189650)) (node (lf 61028331806735) (lf 140751649472524) (lf 61028331806735) (lf 61028331806735)) (node (lf 140203907735787) (lf 1152999579327774732) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10182836929063844724740) (lf 954870333587488792) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 450585) (lf 138555109113976) (lf 450585) (lf 450585)) (node (lf 778311) (lf 1071979317867429924) (lf 778311) (lf 778311)) (node (lf 136905641205973) (lf 855774093315014692) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 6509764625) (lf 9664151568) (lf 6509764625) (lf 6509764625)) (node (lf 69823216672799) (lf 1080977171944161326) (lf 69823216672799) (lf 69823216672799)) (node (lf 8389369941) (lf 134154579509296) (lf 8389369941) (lf 8389369941)) (node (lf 141304224768237) (lf 936853181466918960) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 110511187370117) (lf 3244331) (lf 110511187370117) (lf 110511187370117)) (node (lf 61026184060971) (lf 10603675678) (lf 61026184060971) (lf 61026184060971)) (node (lf 114912455598217) (lf 1004396184519131144) (lf 114912455598217) (lf 114912455598217)) (node (lf 1117024664621449416) (lf 639585917098639368) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 7600770206283894702214) (lf 3228003) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 4094074917) (lf 13825065018) (lf 4094074917) (lf 4094074917)) (node (lf 44535523155985) (lf 1044957718626762766) (lf 44535523155985) (lf 44535523155985)) (node (lf 9372026984762365821102) (lf 9002947933666353479692) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 3691192343) (lf 13825065027) (lf 3691192343) (lf 3691192343)) (node (lf 34638710399003) (lf 1144001175226892318) (lf 34638710399003) (lf 34638710399003)) (node (lf 1630359) (lf 1004410480183771174) (lf 1630359) (lf 1630359)) (node (lf 8523800679) (lf 9002857874867945439268) (lf 8523800679) (lf 8523800679))) (node (node (lf 1026919682631049348) (lf 918828891647868944) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1144019320927797406) (lf 864791188308705334) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 827427) (lf 1071979318806954034) (lf 827427) (lf 827427)) (node (lf 14093884496544902529118) (lf 7674701316454277955634) (lf 14093884496544902529118) (lf 14093884496544902529118))))) (node (node (node (node (lf 1597579) (lf 141304358969585) (lf 1153052359242137662) (lf 1597579)) (node (lf 7046750217) (lf 100065759117336) (lf 7046750217) (lf 7046750217)) (node (lf 1630403) (lf 1135019264605519930) (lf 1630403) (lf 1630403)) (node (lf 7047258149) (lf 1044957721847988286) (lf 7047258149) (lf 7047258149))) (node (node (lf 7453250302387237781643) (lf 3522875) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 96218744414351) (lf 1409120) (lf 96218744414351) (lf 96218744414351)) (node (lf 8634004080183119200394) (lf 1098994316682887176) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1639378441399517260) (lf 7674611221371986198536) (lf 1639378441399517260) (lf 1639378441399517260))) (node (node (lf 5435957261) (lf 3187075) (lf 5435957261) (lf 5435957261)) (node (lf 846776247694688404) (lf 136352864600136) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1080978823360118928) (lf 950373880517230612) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 7852679219) (lf 6567779561946705330196) (lf 7852679219) (lf 7852679219))) (node (node (lf 118757524684948) (lf 107214061436974) (lf 118757524684948) (lf 118757524684948)) (node (lf 106115557138605) (lf 112161729544268) (lf 106115557138605) (lf 106115557138605)) (node (lf 761931) (lf 1004410480452206634) (lf 761931) (lf 761931)) (node (lf 141303956185305) (lf 6936777503711955402790) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 13221601413) (lf 3285391) (lf 13221601413) (lf 13221601413)) (node (lf 90068884532267569981440010) (lf 783720903363379224) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8412634141899923931268) (lf 131954817892424) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369543845) (lf 1062965524495695952) (lf 15369543845) (lf 15369543845))) (node (node (lf 918813498284261508) (lf 3424585) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 4362477585) (lf 138550143057966) (lf 4362477585) (lf 4362477585)) (node (lf 121510062301325) (lf 950362884863918092) (lf 121510062301325) (lf 121510062301325)) (node (lf 139104127393965) (lf 1153025967338799112) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 3422724115) (lf 878307490117713936) (lf 3422724115) (lf 3422724115)) (node (lf 855784546461073558) (lf 14227865684) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 134704470204565) (lf 1004406082002976804) (lf 134704470204565) (lf 134704470204565)) (node (lf 112434528969722038816768052) (lf 9003074038853966594068) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 999886538786652302) (lf 5829855753602429288464) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 69823350956087) (lf 1135002771930955822) (lf 69823350956087) (lf 69823350956087)) (node (lf 1826971) (lf 116011227922480) (lf 1826971) (lf 1826971)) (node (lf 17114816755) (lf 1153024870108856362) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 13356032135) (lf 3277077) (lf 13356032135) (lf 13356032135)) (node (lf 130304812884133) (lf 9150449835259330035736) (lf 130304812884133) (lf 130304812884133)) (node (lf 57729796874249) (lf 14160748592) (lf 57729796874249) (lf 57729796874249)) (node (lf 8121032777) (lf 140753327775852) (lf 8121032777) (lf 8121032777))) (node (node (lf 113809185431687) (lf 3359067) (lf 113809185431687) (lf 113809185431687)) (node (lf 133053122240658) (lf 109963377180726) (lf 133053122240658) (lf 133053122240658)) (node (lf 100948774286038799349235726) (lf 1004393985898496014) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507192058063) (lf 6567779557548658819084) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 99516071190675) (lf 1144021517937393688) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362510361) (lf 918828892587393054) (lf 4362510361) (lf 4362510361)) (node (lf 1777875) (lf 140752454975524) (lf 1777875) (lf 1777875)) (node (lf 139104664461493) (lf 140748494602276) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 319523) (lf 113259361976336) (lf 319523) (lf 319523)) (node (lf 140200686117047) (lf 1117024660661141550) (lf 140200686117047) (lf 140200686117047)) (node (lf 16980353229) (lf 950362887414054962) (lf 16980353229) (lf 16980353229)) (node (lf 141304224719085) (lf 1044942872669356080) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 900803497552822404) (lf 3457327) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 34637904994319) (lf 113260301500446) (lf 34637904994319) (lf 34637904994319)) (node (lf 128107668971721) (lf 1004400582565707784) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449960491) (lf 7674512142180183867400) (lf 7449960491) (lf 7449960491))) (node (node (lf 7600842271574514024582) (lf 3244397) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 7852171301) (lf 16643981370) (lf 7852171301) (lf 7852171301)) (node (lf 53331750395977) (lf 1098994317085540366) (lf 53331750395977) (lf 53331750395977)) (node (lf 141303419363565) (lf 6936723447322287325198) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10268893319) (lf 786499) (lf 10268893319) (lf 10268893319)) (node (lf 32439015923739) (lf 1135039058096914462) (lf 32439015923739) (lf 32439015923739)) (node (lf 5973385289) (lf 1044957720237375526) (lf 5973385289) (lf 5973385289)) (node (lf 16712130791) (lf 8707800041680603316260) (lf 16712130791) (lf 16712130791))) (node (node (lf 127005875364007) (lf 819734303461523472) (lf 127005875364007) (lf 127005875364007)) (node (lf 4362592305) (lf 9150449851752004452406) (lf 4362592305) (lf 4362592305)) (node (lf 106994141370981130044981282) (lf 950363987596787772) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 115457101795695841518534718) (lf 1153055656971763762) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))))) (node (node (node (node (node (lf 155655) (lf 141304358887615) (lf 1153029269363392572) (lf 155655)) (node (lf 126456052375686) (lf 1080973871395962896) (lf 126456052375686) (lf 126456052375686)) (node (lf 532529) (lf 9372080996614564446262) (lf 532529) (lf 532529)) (node (lf 1925351) (lf 1044951124644003900) (lf 1925351) (lf 1925351))) (node (node (lf 2885787659) (lf 3326257) (lf 2885787659) (lf 2885787659)) (node (lf 34637770743823) (lf 138549069316126) (lf 34637770743823) (lf 34637770743823)) (node (lf 8560226109437932765320) (lf 1004407179635572744) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726059) (lf 6936714436824497684488) (lf 15906726059) (lf 15906726059))) (node (node (lf 44531361898509) (lf 3285391) (lf 44531361898509) (lf 44531361898509)) (node (lf 64324987297813) (lf 113262583201856) (lf 64324987297813) (lf 64324987297813)) (node (lf 132505178595533) (lf 1004393986301149204) (lf 132505178595533) (lf 132505178595533)) (node (lf 141303419347177) (lf 855761998687109134) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12282224791) (lf 17047249022) (lf 12282224791) (lf 12282224791)) (node (lf 94905178115550791936065562) (lf 95669055127598) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6510288921) (lf 1098994318696153126) (lf 6510288921) (lf 6510288921)) (node (lf 17114783927) (lf 765703199339659302) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1409392645) (lf 141304224686273) (lf 1409392645) (lf 1409392645)) (node (lf 860197) (lf 113259898847256) (lf 860197) (lf 860197)) (node (lf 97926681079912863791333380) (lf 1080973874617188416) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564517) (lf 1098994320306765886) (lf 7852564517) (lf 7852564517))) (node (node (lf 1207006482650996746) (lf 3309885) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 105015105872015) (lf 98967723868206) (lf 105015105872015) (lf 105015105872015)) (node (lf 44535388872717) (lf 950340894631034892) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127639757) (lf 1044909887320358920) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5436219409) (lf 3441021) (lf 5436219409) (lf 5436219409)) (node (lf 1098981675319459988) (lf 13690994764) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1745107) (lf 1071972719723921428) (lf 1745107) (lf 1745107)) (node (lf 16846348531) (lf 6567806583544469602324) (lf 16846348531) (lf 16846348531))) (node (node (lf 3959676955) (lf 1144021519950659638) (lf 3959676955) (lf 3959676955)) (node (lf 138551351550132) (lf 139654084264062) (lf 138551351550132) (lf 138551351550132)) (node (lf 1007691) (lf 1062972119015325738) (lf 1007691) (lf 1007691)) (node (lf 1153058410315186392) (lf 9002857875967457067046) (lf 1153058410315186392) (lf 1153058410315186392)))) (node (node (node (lf 1105927) (lf 3383707) (lf 1105927) (lf 1105927)) (node (lf 128654538801323) (lf 6715425574329711493144) (lf 128654538801323) (lf 128654538801323)) (node (lf 6912811079) (lf 954876377143345230) (lf 6912811079) (lf 6912811079)) (node (lf 7449927719) (lf 1062977070374420584) (lf 7449927719) (lf 7449927719))) (node (node (lf 1171471) (lf 3408207) (lf 1171471) (lf 1171471)) (node (lf 92487031319406406334308386) (lf 109963242962996) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 8707854109071898132676) (lf 1044951121422778380) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1957999) (lf 9002947931467330224136) (lf 1957999) (lf 1957999))) (node (node (lf 12013707411) (lf 107213927677976) (lf 12013707411) (lf 12013707411)) (node (lf 4362526773) (lf 1966176) (lf 4362526773) (lf 4362526773)) (node (lf 9003002017000365523092) (lf 950373881590972452) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905641320629) (lf 7674593222366639472676) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 2080579601) (lf 684626314640162832) (lf 2080579601) (lf 2080579601)) (node (lf 34638576148511) (lf 7600959373956556062766) (lf 34638576148511) (lf 34638576148511)) (node (lf 1663131) (lf 116012436029488) (lf 1663131) (lf 1663131)) (node (lf 68727329366077) (lf 855787287454646320) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 4899151881) (lf 3522847) (lf 4899151881) (lf 4899151881)) (node (lf 1062944631225090188) (lf 9150539907251877609496) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912455614661) (lf 1004380791356112904) (lf 114912455614661) (lf 114912455614661)) (node (lf 132506789388489) (lf 140753864646772) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 113810124955787) (lf 3375457) (lf 113810124955787) (lf 113810124955787)) (node (lf 7852171315) (lf 16107618358) (lf 7852171315) (lf 7852171315)) (node (lf 8191291231262545068174) (lf 950357387439915022) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203773485263) (lf 1062926485121531916) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 117110136316053) (lf 13087703092) (lf 117110136316053) (lf 117110136316053)) (node (lf 532505) (lf 819741997492781086) (lf 532505) (lf 532505)) (node (lf 1728711) (lf 950357389050527782) (lf 1728711) (lf 1728711)) (node (lf 9150688575524852891828) (lf 8707664933691781955620) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 99517413499013) (lf 138548129792016) (lf 99517413499013) (lf 99517413499013)) (node (lf 140200551833775) (lf 918833285130829876) (lf 140200551833775) (lf 140200551833775)) (node (lf 778271) (lf 1004410480989077554) (lf 778271) (lf 778271)) (node (lf 9445872513900345131228) (lf 140751447654448) (lf 9445872513900345131228) (lf 9445872513900345131228))))) (node (node (node (node (lf 1138821) (lf 9445881521099733975230) (lf 1153051259596275772) (lf 1138821)) (node (lf 2617548809) (lf 1116971880478933008) (lf 2617548809) (lf 2617548809)) (node (lf 140750441922748) (lf 1116998268757737530) (lf 140750441922748) (lf 140750441922748)) (node (lf 1925315) (lf 1098994320172548156) (lf 1925315) (lf 1925315))) (node (node (lf 11476770955) (lf 3309875) (lf 11476770955) (lf 11476770955)) (node (lf 61027123585063) (lf 12215222326) (lf 61027123585063) (lf 61027123585063)) (node (lf 1663051) (lf 936823495659749384) (lf 1663051) (lf 1663051)) (node (lf 16846250155) (lf 1153011673687425032) (lf 16846250155) (lf 16846250155))) (node (node (lf 3288473615) (lf 3228021) (lf 3288473615) (lf 3288473615)) (node (lf 99517816152213) (lf 136352327729216) (lf 99517816152213) (lf 99517816152213)) (node (lf 132505178595473) (lf 122605479002132) (lf 132505178595473) (lf 132505178595473)) (node (lf 9445818464107210014928) (lf 7674692289463813898254) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 204821) (lf 107214062059566) (lf 204821) (lf 204821)) (node (lf 68723839311931) (lf 1116992774689718326) (lf 68723839311931) (lf 68723839311931)) (node (lf 14564368585) (lf 116009885630506) (lf 14564368585) (lf 14564368585)) (node (lf 8121147509) (lf 846767993437683750) (lf 8121147509) (lf 8121147509)))) (node (node (node (lf 4630683653) (lf 1157564759124410560) (lf 4630683653) (lf 4630683653)) (node (lf 7046832137) (lf 136349643374616) (lf 7046832137) (lf 7046832137)) (node (lf 125907840344261) (lf 1080977173152120896) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241477) (lf 1004417079266902084) (lf 15638241477) (lf 15638241477))) (node (node (lf 112709673787531) (lf 3178821) (lf 112709673787531) (lf 112709673787531)) (node (lf 1071961176664260774) (lf 109962840309806) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 100344827939109294114947140) (lf 1004393985764278284) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057823917) (lf 7674647250169005228040) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 114908697043081) (lf 3383707) (lf 114908697043081) (lf 114908697043081)) (node (lf 3691405335) (lf 139651667968076) (lf 3691405335) (lf 3691405335)) (node (lf 1744981) (lf 1004393987374891044) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 9002812830075578630164) (lf 2007157) (lf 2007157))) (node (node (lf 86871821664394) (lf 1135017070347386952) (lf 86871821664394) (lf 86871821664394)) (node (lf 1564735) (lf 7379517380278345973806) (lf 1564735) (lf 1564735)) (node (lf 1827037) (lf 140751649718314) (lf 1827037) (lf 1827037)) (node (lf 8389615675) (lf 8560226090190170095654) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 10134560903) (lf 3244301) (lf 10134560903) (lf 10134560903)) (node (lf 103915460059301) (lf 819738701508034584) (lf 103915460059301) (lf 103915460059301)) (node (lf 15503843527) (lf 1135023662652194900) (lf 15503843527) (lf 15503843527)) (node (lf 15638257831) (lf 1099005867393450088) (lf 15638257831) (lf 15638257831))) (node (node (lf 81604190059559036492267526) (lf 3375445) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 133602945179827) (lf 12080382004) (lf 133602945179827) (lf 133602945179827)) (node (lf 8707854107422429315212) (lf 1071979316256817164) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826438094895) (lf 639588116121894924) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1220629) (lf 878307490654584856) (lf 1220629) (lf 1220629)) (node (lf 532535) (lf 16644964472) (lf 532535) (lf 532535)) (node (lf 729111) (lf 1062965521542905892) (lf 729111) (lf 729111)) (node (lf 139104933028069) (lf 9002776810074652622884) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 6509813777) (lf 95667175669776) (lf 6509813777) (lf 6509813777)) (node (lf 69823216705567) (lf 7600977388355065577518) (lf 69823216705567) (lf 69823216705567)) (node (lf 6510321741) (lf 129757338239024) (lf 6510321741) (lf 6510321741)) (node (lf 14020088513050138345532) (lf 1071960072789655600) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 110511187370119) (lf 3162407) (lf 110511187370119) (lf 110511187370119)) (node (lf 26941189349415) (lf 95668115193886) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912455614601) (lf 950350789967396872) (lf 114912455614601) (lf 114912455614601)) (node (lf 1080992019110461640) (lf 6936606350433440595976) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 113811198697607) (lf 3490145) (lf 113811198697607) (lf 113811198697607)) (node (lf 29140480991253) (lf 12885426234) (lf 29140480991253) (lf 29140480991253)) (node (lf 1712209) (lf 950367283044712462) (lf 1712209) (lf 1712209)) (node (lf 9372026984762366017742) (lf 7010609501709550452748) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 954862087250813074) (lf 13423370312) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 11511308769138041061400) (lf 9371765731446508404766) (lf 11511308769138041061400) (lf 11511308769138041061400)) (node (lf 2023647) (lf 950363986120392742) (lf 2023647) (lf 2023647)) (node (lf 8523817079) (lf 7010609514903689986084) (lf 8523817079) (lf 8523817079))) (node (node (lf 125356406571173) (lf 9150296708473952649232) (lf 125356406571173) (lf 125356406571173)) (node (lf 1144019871287656622) (lf 1135006070466150452) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 12986944728738600517712) (lf 1062965522482430002) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9335178535360133824700) (lf 7010609522600271380530) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1204359) (lf 141304359002361) (lf 9002947961154144174142) (lf 1204359)) (node (lf 7046832167) (lf 11543969816) (lf 7046832167) (lf 7046832167)) (node (lf 1597507) (lf 954875276826345530) (lf 1597507) (lf 1597507)) (node (lf 7315726437) (lf 1004410481794383934) (lf 7315726437) (lf 7315726437))) (node (node (lf 13624270987) (lf 3359035) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943850287122137102) (lf 13691617356) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 13758980235) (lf 1062965519663857672) (lf 13758980235) (lf 13758980235)) (node (lf 13429788191944845590604) (lf 7674593206973476683784) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 26939175837705) (lf 3408249) (lf 26939175837705) (lf 26939175837705)) (node (lf 134702859460773) (lf 116561655005256) (lf 134702859460773) (lf 134702859460773)) (node (lf 132505178546321) (lf 1004407180440879124) (lf 132505178546321) (lf 132505178546321)) (node (lf 1153054011731804368) (lf 1153035863346249742) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 119307280490633) (lf 16107724972) (lf 119307280490633) (lf 119307280490633)) (node (lf 11658900736126696767540) (lf 109962706288712) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 14564270233) (lf 950363986388828202) (lf 14564270233) (lf 14564270233)) (node (lf 141303956300021) (lf 1062940778772693030) (lf 141303956300021) (lf 141303956300021)))) (node (node (node (lf 13221568645) (lf 3187075) (lf 13221568645) (lf 13221568645)) (node (lf 10994736881380318601250) (lf 7084261376612771282968) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 117111747289221) (lf 1080976074177347656) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676901) (lf 1098994320709419076) (lf 15906676901) (lf 15906676901))) (node (node (lf 112711552868493) (lf 3342661) (lf 112711552868493) (lf 112711552868493)) (node (lf 4362477615) (lf 11677728814) (lf 4362477615) (lf 4362477615)) (node (lf 121510062301381) (lf 122604942131212) (lf 121510062301381) (lf 121510062301381)) (node (lf 139104127590605) (lf 8560136001704948105224) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 114358941237388) (lf 3506559) (lf 114358941237388) (lf 114358941237388)) (node (lf 135802505322675) (lf 136353267253326) (lf 135802505322675) (lf 135802505322675)) (node (lf 102762974726248130400632900) (lf 950357388916310052) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 66528305913909) (lf 1153024868632461332) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 86441664369572064459407374) (lf 139654084452478) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 69823350956091) (lf 9371765740242601426990) (lf 69823350956091) (lf 69823350956091)) (node (lf 1810587) (lf 103359663538224) (lf 1810587) (lf 1810587)) (node (lf 17114833147) (lf 8781451913285289263146) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 11208351879) (lf 3293455) (lf 11208351879) (lf 11208351879)) (node (lf 130304812884139) (lf 7600923333064909127704) (lf 130304812884139) (lf 130304812884139)) (node (lf 57729796874309) (lf 139654083887200) (lf 57729796874309) (lf 57729796874309)) (node (lf 15503777959) (lf 1071986468652433516) (lf 15503777959) (lf 15503777959))) (node (node (lf 113809185431691) (lf 3490133) (lf 113809185431691) (lf 113809185431691)) (node (lf 133053122248883) (lf 139650057355316) (lf 133053122248883) (lf 133053122248883)) (node (lf 61028197556295) (lf 950340894765252622) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507192090831) (lf 666609713886167052) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 83418980840614172431630340) (lf 107212585041944) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 991287) (lf 139654620758136) (lf 991287) (lf 991287)) (node (lf 974919) (lf 1098994318561935396) (lf 974919) (lf 974919)) (node (lf 136905641205941) (lf 936838887815643172) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 6510092313) (lf 105562780467216) (lf 6510092313) (lf 6510092313)) (node (lf 69823216607263) (lf 9150512897748741242926) (lf 69823216607263) (lf 69823216607263)) (node (lf 8389369933) (lf 134155384815664) (lf 8389369933) (lf 8389369933)) (node (lf 141304224768189) (lf 1071961172301299760) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 110511187435657) (lf 3260715) (lf 110511187435657) (lf 110511187435657)) (node (lf 34637904994343) (lf 105563719991326) (lf 34637904994343) (lf 34637904994343)) (node (lf 128107668906181) (lf 116007603929096) (lf 128107668906181) (lf 128107668906181)) (node (lf 1925227) (lf 6936615357632695353352) (lf 1925227) (lf 1925227))) (node (node (lf 7600842263877932630150) (lf 3342691) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 4094074901) (lf 14227767354) (lf 4094074901) (lf 4094074901)) (node (lf 53331750412361) (lf 1062972117136277518) (lf 53331750412361) (lf 53331750412361)) (node (lf 9372026984762097385646) (lf 6567779558648170446862) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 3691241495) (lf 13826023502) (lf 3691241495) (lf 3691241495)) (node (lf 33539064487979) (lf 864777996316704798) (lf 33539064487979) (lf 33539064487979)) (node (lf 2023575) (lf 950373881725190182) (lf 2023575) (lf 2023575)) (node (lf 8523800631) (lf 1153024869706203172) (lf 8523800631) (lf 8523800631))) (node (node (lf 3691372583) (lf 6641611572038928285712) (lf 3691372583) (lf 3691372583)) (node (lf 1581121) (lf 131953609621558) (lf 1581121) (lf 1581121)) (node (lf 942183) (lf 1098994319501459506) (lf 942183) (lf 942183)) (node (lf 14093884496544902398014) (lf 8781505960878864318514) (lf 14093884496544902398014) (lf 14093884496544902398014))))) (node (node (node (node (lf 1597587) (lf 141304358969537) (lf 1153035866970128452) (lf 1597587)) (node (lf 401445) (lf 10201022488) (lf 401445) (lf 401445)) (node (lf 1663171) (lf 131955220398138) (lf 1663171) (lf 1663171)) (node (lf 7852630117) (lf 1062965523287736382) (lf 7852630117) (lf 7852630117))) (node (node (lf 1155085) (lf 3178813) (lf 1155085) (lf 1155085)) (node (lf 131403384971431) (lf 1966252) (lf 131403384971431) (lf 131403384971431)) (node (lf 1679437) (lf 1099000913752653832) (lf 1679437) (lf 1679437)) (node (lf 13429788191944845590604) (lf 846751500763267080) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 44533509398541) (lf 3219847) (lf 44533509398541) (lf 44533509398541)) (node (lf 1098981675319574692) (lf 138551887888456) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1080978823360086160) (lf 1044951121959649300) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 7986896947) (lf 6936714443421567451156) (lf 7986896947) (lf 7986896947))) (node (node (lf 972861642219094152) (lf 107214464090164) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 139101174472885) (lf 131955086950476) (lf 139101174472885) (lf 139101174472885)) (node (lf 1007709) (lf 950373881993625642) (lf 1007709) (lf 1007709)) (node (lf 9445854497302812360920) (lf 8560090982201348735014) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 11074183301) (lf 3293443) (lf 11074183301) (lf 11074183301)) (node (lf 96218878664843) (lf 900814493675225112) (lf 96218878664843) (lf 96218878664843)) (node (lf 8412670170696942895236) (lf 1117024662405972040) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892455) (lf 1071972723750453328) (lf 1892455) (lf 1892455))) (node (node (lf 7527046280383705464964) (lf 3457353) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1369129474381430800) (lf 139649654702126) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 130306155323533) (lf 950363984375562252) (lf 130306155323533) (lf 130306155323533)) (node (lf 9298240007368016167116) (lf 7674728314962298044424) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 3422740499) (lf 900827137522073616) (lf 3422740499) (lf 3422740499)) (node (lf 1107989974220161190) (lf 16107864148) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9003002018649834406084) (lf 950363985986175012) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 112434676543674628493180980) (lf 1153055654958497812) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 999903581552459926) (lf 774702708455309328) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 35738356146207) (lf 1144009971319914542) (lf 35738356146207) (lf 35738356146207)) (node (lf 1728715) (lf 122608297689136) (lf 1728715) (lf 1728715)) (node (lf 17114816747) (lf 846774590507466800) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 7305658333200028598407) (lf 3359007) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130303739076749) (lf 9298023787849274884120) (lf 130303739076749) (lf 130303739076749)) (node (lf 99135754527527676485877828) (lf 130856044576863) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136905372803303) (lf 140753327874156) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 96217938927759) (lf 3391835) (lf 96217938927759) (lf 96217938927759)) (node (lf 1482805) (lf 112162400469046) (lf 1482805) (lf 1482805)) (node (lf 100949364644900102929465358) (lf 950352989393338382) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507192058031) (lf 9002749775282748817420) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117108257235091) (lf 13087522846) (lf 117108257235091) (lf 117108257235091)) (node (lf 8120705077) (lf 6715398556030482104350) (lf 8120705077) (lf 8120705077)) (node (lf 1827033) (lf 950352991003951142) (lf 1827033) (lf 1827033)) (node (lf 139104664330421) (lf 6936777502612443775012) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 352291) (lf 116557896908816) (lf 352291) (lf 352291)) (node (lf 106115691307167) (lf 9372062977818008420398) (lf 106115691307167) (lf 106115691307167)) (node (lf 138553297895628) (lf 855781791305809970) (lf 138553297895628) (lf 138553297895628)) (node (lf 141304224719037) (lf 1098986069003108400) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 900803498022609030) (lf 3178801) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 61027123601455) (lf 116558836432926) (lf 61027123601455) (lf 61027123601455)) (node (lf 128107132035209) (lf 846751502306869256) (lf 128107132035209) (lf 128107132035209)) (node (lf 7181262891) (lf 9002677715489687502856) (lf 7181262891) (lf 7181262891))) (node (node (lf 1187857) (lf 3260781) (lf 1187857) (lf 1187857)) (node (lf 7852171285) (lf 16912449594) (lf 7852171285) (lf 7852171285)) (node (lf 44535388905489) (lf 140751649488910) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507192107217) (lf 8781397854696597929998) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12282175639) (lf 1597536) (lf 12282175639) (lf 12282175639)) (node (lf 94902964506261946789871642) (lf 9298275992726942973982) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 8120901717) (lf 1062965521677123622) (lf 8120901717) (lf 8120901717)) (node (lf 16712130743) (lf 9002947946860493013028) (lf 16712130743) (lf 16712130743))) (node (node (lf 127005338427527) (lf 864770297587777552) (lf 127005338427527) (lf 127005338427527)) (node (lf 532543) (lf 9298023804341949300790) (lf 532543) (lf 532543)) (node (lf 1892581) (lf 1004407183125233724) (lf 1892581) (lf 1892581)) (node (lf 141304358985967) (lf 9002866895261339729980) (lf 141304358985967) (lf 141304358985967)))))) (node (node (node (node (node (lf 155659) (lf 140204578824383) (lf 8560226102284798001212) (lf 155659)) (node (lf 1035927981531652230) (lf 1080976070419251216) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 141300197744829) (lf 918839882200645690) (lf 141300197744829) (lf 141300197744829)) (node (lf 1990887) (lf 1044957721713770556) (lf 1990887) (lf 1990887))) (node (node (lf 2885804043) (lf 3162419) (lf 2885804043) (lf 2885804043)) (node (lf 61027123585067) (lf 139648580960286) (lf 61027123585067) (lf 61027123585067)) (node (lf 8560262138234951729288) (lf 950367282642059272) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846282987) (lf 7674584199774221926408) (lf 16846282987) (lf 16846282987))) (node (node (lf 1140973577) (lf 3342703) (lf 1140973577) (lf 1140973577)) (node (lf 103915996995749) (lf 116561118134336) (lf 103915996995749) (lf 103915996995749)) (node (lf 114912858316945) (lf 950352989795991572) (lf 114912858316945) (lf 114912858316945)) (node (lf 132507057856721) (lf 936826793187737614) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12282159239) (lf 878307491057238046) (lf 12282159239) (lf 12282159239)) (node (lf 94905178124557991190806554) (lf 918833291573428276) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8120901705) (lf 1099000915765919782) (lf 8120901705) (lf 8120901705)) (node (lf 16577781943) (lf 6936741474914936373286) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 2483134469) (lf 141303956250817) (lf 2483134469) (lf 2483134469)) (node (lf 7046733833) (lf 116558433779736) (lf 7046733833) (lf 7046733833)) (node (lf 97926681115941660810297348) (lf 7822338327135587500096) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778560549) (lf 1099000917376532542) (lf 6778560549) (lf 6778560549))) (node (node (lf 1207006482449645572) (lf 3326269) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 131404458746023) (lf 100067235512366) (lf 131404458746023) (lf 131404458746023)) (node (lf 59928820162573) (lf 1004384090159480844) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127639725) (lf 1062924286098276360) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 79724190736521) (lf 3506557) (lf 79724190736521) (lf 79724190736521)) (node (lf 1499191) (lf 16107798604) (lf 1499191) (lf 1499191)) (node (lf 1728707) (lf 1098994317488193556) (lf 1728707) (lf 1728707)) (node (lf 16577880243) (lf 9002776801278559600660) (lf 16577880243) (lf 16577880243))) (node (node (lf 3959644179) (lf 107215269396544) (lf 3959644179) (lf 3959644179)) (node (lf 138551351550124) (lf 7379508373079091216430) (lf 138551351550124) (lf 138551351550124)) (node (lf 614427) (lf 1071979318270083114) (lf 614427) (lf 614427)) (node (lf 1153058410180968664) (lf 1153024869840420902) (lf 1153058410180968664) (lf 1153058410180968664)))) (node (node (node (lf 1006706695) (lf 3227913) (lf 1006706695) (lf 1006706695)) (node (lf 1053937981860438154) (lf 7084360455804573614104) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 13893181639) (lf 1080980472626577486) (lf 13893181639) (lf 13893181639)) (node (lf 16040927463) (lf 1071984268823871592) (lf 16040927463) (lf 16040927463))) (node (node (lf 25840603766799) (lf 3440975) (lf 25840603766799) (lf 25840603766799)) (node (lf 92487031301390908245950482) (lf 112162266251316) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8117504253868195217548) (lf 1044957718492545036) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69826438324303) (lf 1153035862943596552) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 12013723795) (lf 878297595049787416) (lf 12013723795) (lf 12013723795)) (node (lf 450613) (lf 16643981408) (lf 450613) (lf 450613)) (node (lf 729171) (lf 1004417077119418404) (lf 729171) (lf 729171)) (node (lf 139104664576213) (lf 8560036937906308562980) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 4362330137) (lf 9150269686876188377104) (lf 4362330137) (lf 4362330137)) (node (lf 69823216705591) (lf 900815589428756526) (lf 69823216705591) (lf 69823216705591)) (node (lf 2056347) (lf 122609505796144) (lf 2056347) (lf 2056347)) (node (lf 68727329235005) (lf 882808885621522480) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 79791760533807327459983364) (lf 3178789) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1062952877763674252) (lf 9298113859841822457880) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 128106595147973) (lf 950340894362599432) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835899593) (lf 140753864745076) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 113811198697611) (lf 3408225) (lf 113811198697611) (lf 113811198697611)) (node (lf 33538661834789) (lf 136351656640566) (lf 33538661834789) (lf 33538661834789)) (node (lf 8781650092566125297806) (lf 950362884998135822) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203773485231) (lf 1098955282677366796) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 117110136283269) (lf 13087719478) (lf 117110136283269) (lf 117110136283269)) (node (lf 991297) (lf 7084369466302363254814) (lf 991297) (lf 991297)) (node (lf 2023635) (lf 1004400584578973734) (lf 2023635) (lf 2023635)) (node (lf 9298262528114529304756) (lf 8781451909986754379812) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 125906229502117) (lf 139647641436176) (lf 125906229502117) (lf 125906229502117)) (node (lf 140200551833759) (lf 9150449850652492824628) (lf 140200551833759) (lf 140200551833759)) (node (lf 1827023) (lf 950373882530496562) (lf 1827023) (lf 1827023)) (node (lf 9445872513900345131196) (lf 1062977062656868400) (lf 9445872513900345131196) (lf 9445872513900345131196))))) (node (node (node (node (lf 1204357) (lf 9445881521099197104318) (lf 1153052359107919932) (lf 1204357)) (node (lf 7046750245) (lf 1117024658647875600) (lf 7046750245) (lf 7046750245)) (node (lf 140750441922748) (lf 1135012667535654970) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990851) (lf 140751649865788) (lf 1990851) (lf 1990851))) (node (node (lf 13624254603) (lf 3326259) (lf 13624254603) (lf 13624254603)) (node (lf 61026049777679) (lf 1409082) (lf 61026049777679) (lf 61026049777679)) (node (lf 5302231115) (lf 1004417075240370184) (lf 5302231115) (lf 5302231115)) (node (lf 15772246187) (lf 747672308155727880) (lf 15772246187) (lf 15772246187))) (node (node (lf 5435957263) (lf 3277173) (lf 5435957263) (lf 5435957263)) (node (lf 134702322573477) (lf 138551351017536) (lf 134702322573477) (lf 134702322573477)) (node (lf 132505178579145) (lf 950357387842568212) (lf 132505178579145) (lf 132505178579145)) (node (lf 1153054011731837160) (lf 8560136005003482988558) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1677893641) (lf 107214598930486) (lf 1677893641) (lf 1677893641)) (node (lf 68723570860085) (lf 112161729380410) (lf 68723570860085) (lf 68723570860085)) (node (lf 16711885013) (lf 122606955397162) (lf 16711885013) (lf 16711885013)) (node (lf 8121131113) (lf 855775192826642470) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 9463472261) (lf 1157564759124345024) (lf 9463472261) (lf 9463472261)) (node (lf 860169) (lf 138548666662936) (lf 860169) (lf 860169)) (node (lf 125908377215173) (lf 1080980471687053376) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638241445) (lf 1044951125180874820) (lf 15638241445) (lf 15638241445))) (node (node (lf 112711552835723) (lf 3227973) (lf 112711552835723) (lf 112711552835723)) (node (lf 1071952929991475342) (lf 112161863598126) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 100344237589254090412032012) (lf 950352989259120652) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104396091597) (lf 8560090965708674318344) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 79724123619464) (lf 3408255) (lf 79724123619464) (lf 79724123619464)) (node (lf 4228309031) (lf 116562057658446) (lf 4228309031) (lf 4228309031)) (node (lf 64327403610181) (lf 950352990869733412) (lf 64327403610181) (lf 64327403610181)) (node (lf 68727597867093) (lf 1153019371074240532) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1302559) (lf 927853686511222860) (lf 1302559) (lf 1302559)) (node (lf 35738356244535) (lf 7600878309163263246382) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810643) (lf 140752455024682) (lf 1810643) (lf 1810643)) (node (lf 8523833459) (lf 846770192460939306) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 11208302727) (lf 3260685) (lf 11208302727) (lf 11208302727)) (node (lf 95119232770189) (lf 9150404799263056248856) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893165191) (lf 1117024663211278420) (lf 13893165191) (lf 13893165191)) (node (lf 16577847527) (lf 140753059340392) (lf 16577847527) (lf 16577847527))) (node (node (lf 81605370723237347941498886) (lf 3391829) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 133602810945683) (lf 16107601972) (lf 133602810945683) (lf 133602810945683)) (node (lf 8707854109071898083468) (lf 1098994316951322636) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13503584176538450182190) (lf 6936615359831718608908) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 46730922074131) (lf 900827138058944536) (lf 46730922074131) (lf 46730922074131)) (node (lf 4362526745) (lf 16913399932) (lf 4362526745) (lf 4362526745)) (node (lf 680007) (lf 1062972118612672548) (lf 680007) (lf 680007)) (node (lf 139104933028053) (lf 801730896981262372) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 6510092319) (lf 98965710602256) (lf 6510092319) (lf 6510092319)) (node (lf 34638307647519) (lf 918829987938271278) (lf 34638307647519) (lf 34638307647519)) (node (lf 8389402717) (lf 130856044576816) (lf 8389402717) (lf 8389402717)) (node (lf 114852565098911132447113276) (lf 1098981670956531760) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 84122371432581) (lf 3227943) (lf 84122371432581) (lf 84122371432581)) (node (lf 34637904994347) (lf 98966650126366) (lf 34637904994347) (lf 34637904994347)) (node (lf 128106595147913) (lf 1004393985495842824) (lf 128106595147913) (lf 128106595147913)) (node (lf 1117020816129425608) (lf 7674476113383164837896) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 113811198828687) (lf 3514795) (lf 113811198828687) (lf 113811198828687)) (node (lf 64324987412517) (lf 13422362682) (lf 64324987412517) (lf 64324987412517)) (node (lf 44535523156041) (lf 936826793389326350) (lf 44535523156041) (lf 44535523156041)) (node (lf 9372026984762366017710) (lf 7674692288364302270476) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 954862087049461892) (lf 13691805772) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 34638710399027) (lf 864777994169171998) (lf 34638710399027) (lf 34638710399027)) (node (lf 1826967) (lf 1004407181648838694) (lf 1826967) (lf 1826967)) (node (lf 8121147447) (lf 7231970443788607258660) (lf 8121147447) (lf 8121147447))) (node (node (lf 125355869642884) (lf 819749699845537808) (lf 125355869642884) (lf 125355869642884)) (node (lf 1144019871287656606) (lf 1117024661063794740) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 876645) (lf 1062972119552196658) (lf 876645) (lf 876645)) (node (lf 9445872510601273245884) (lf 9002857882564526833714) (lf 9445872510601273245884) (lf 9445872510601273245884))))) (node (node (node (node (lf 1597575) (lf 141304359002353) (lf 9003056047545201262654) (lf 1597575)) (node (lf 319497) (lf 95667712540696) (lf 319497) (lf 319497)) (node (lf 565315) (lf 131955086164026) (lf 565315) (lf 565315)) (node (lf 7852597349) (lf 1004417078864248894) (lf 7852597349) (lf 7852597349))) (node (node (lf 11476885643) (lf 3391803) (lf 11476885643) (lf 11476885643)) (node (lf 91277957943849737030778894) (lf 13825835086) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 15772278987) (lf 1062972116733624328) (lf 15772278987) (lf 15772278987)) (node (lf 1639378441399517284) (lf 8560036922513145774088) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 44531361882121) (lf 3424633) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702859460757) (lf 13422559304) (lf 134702859460757) (lf 134702859460757)) (node (lf 1080978823360118984) (lf 950367283447365652) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 1153054011597586640) (lf 9003056021156922195982) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 84122707067016) (lf 900827139535339566) (lf 84122707067016) (lf 84122707067016)) (node (lf 1423205656064114740) (lf 927853684967718988) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 16711884953) (lf 1004407181917274154) (lf 16711884953) (lf 16711884953)) (node (lf 141303956300009) (lf 1071947978161651750) (lf 141303956300009) (lf 141303956300009)))) (node (node (node (lf 10000375941) (lf 3227907) (lf 10000375941) (lf 10000375941)) (node (lf 10994736874783047434250) (lf 711652310450946072) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8412670172896167502018) (lf 1080977173688991816) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443547845) (lf 1099000917779185732) (lf 16443547845) (lf 16443547845))) (node (node (lf 112711552835717) (lf 3375433) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288719377) (lf 16107552814) (lf 3288719377) (lf 3288719377)) (node (lf 130306155323589) (lf 950357387305697292) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127590573) (lf 1153024867827154952) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 114358941237384) (lf 107212584542232) (lf 114358941237384) (lf 114358941237384)) (node (lf 105015642742935) (lf 138552290541646) (lf 105015642742935) (lf 105015642742935)) (node (lf 102762089264516544363790356) (lf 1004400584444756004) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 68727329169461) (lf 8781505944386189901844) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 105014032031887) (lf 1144052856904466556) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738356211759) (lf 864786790262194222) (lf 35738356211759) (lf 35738356211759)) (node (lf 1827019) (lf 116011093688368) (lf 1827019) (lf 1827019)) (node (lf 16980599027) (lf 9002812842170206535722) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 13355835527) (lf 3178773) (lf 13355835527) (lf 13355835527)) (node (lf 130303739125901) (lf 7822284261949826400280) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535120437257) (lf 1135043453861691488) (lf 44535120437257) (lf 44535120437257)) (node (lf 9076870068535266164902) (lf 1099008065611399276) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 87420906365063) (lf 3424599) (lf 87420906365063) (lf 87420906365063)) (node (lf 1089971177462849682) (lf 12214288438) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 61028197556239) (lf 950349690858405902) (lf 61028197556239) (lf 61028197556239)) (node (lf 132507192090799) (lf 6567707499954620760076) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10182981059645083369476) (lf 131954482806808) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 8120623129) (lf 139654889193596) (lf 8120623129) (lf 8120623129)) (node (lf 974871) (lf 1099000915631702052) (lf 974871) (lf 974871)) (node (lf 136905641074869) (lf 1044925280483147812) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 6510092305) (lf 109960827043856) (lf 6510092305) (lf 6510092305)) (node (lf 106115691372719) (lf 131953073061934) (lf 106115691372719) (lf 106115691372719)) (node (lf 14832804045) (lf 17181597744) (lf 14832804045) (lf 14832804045)) (node (lf 139105067245805) (lf 140750239547440) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 684626317392527492) (lf 3309867) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 26941189316623) (lf 109961766567966) (lf 26941189316623) (lf 26941189316623)) (node (lf 119310502109321) (lf 122604673695752) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449976939) (lf 7674485120582419595272) (lf 7449976939) (lf 7449976939))) (node (node (lf 7600842271574581174410) (lf 3178861) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 7852236853) (lf 786490) (lf 7852236853) (lf 7852236853)) (node (lf 44535523123217) (lf 1071972719321268238) (lf 44535523123217) (lf 44535523123217)) (node (lf 9372022478413690945710) (lf 6936714440123032567822) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10268893331) (lf 14228676692) (lf 10268893331) (lf 10268893331)) (node (lf 33539064422427) (lf 9371810767442782191646) (lf 33539064422427) (lf 33539064422427)) (node (lf 9076798002143725928598) (lf 1004417077253636134) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16712130803) (lf 7674701308757696561188) (lf 16712130803) (lf 16712130803))) (node (node (lf 88859811120685952352403462) (lf 6715398548333900709904) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4362592317) (lf 1135007169977466934) (lf 4362592317) (lf 4362592317)) (node (lf 942187) (lf 1099000916571226162) (lf 942187) (lf 942187)) (node (lf 14093884496544365527102) (lf 9002947954557074407474) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 873778601320824964) (lf 141304358904001) (lf 1153049061915164752) (lf 873778601320824964)) (node (lf 3288637449) (lf 105563317338136) (lf 3288637449) (lf 3288637449)) (node (lf 1613893) (lf 1135020364117164090) (lf 1613893) (lf 1613893)) (node (lf 7315693637) (lf 1062972120357503038) (lf 7315693637) (lf 7315693637))) (node (node (lf 1206973497100812292) (lf 3195197) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 105015105904783) (lf 16644407416) (lf 105015105904783) (lf 105015105904783)) (node (lf 59928551710789) (lf 140751649439752) (lf 59928551710789) (lf 59928551710789)) (node (lf 1639378441399468108) (lf 855758700152225800) (lf 1639378441399468108) (lf 1639378441399468108))) (node (node (lf 3288473609) (lf 3375485) (lf 3288473609) (lf 3288473609)) (node (lf 1098981675319574676) (lf 139651399532616) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1080978823225868432) (lf 1044957719029415956) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 16577896691) (lf 9002749779680795328532) (lf 16577896691) (lf 16577896691))) (node (node (lf 118757524684936) (lf 878307492667850806) (lf 118757524684936) (lf 118757524684936)) (node (lf 139101174472877) (lf 1144026467081896012) (lf 139101174472877) (lf 139101174472877)) (node (lf 761883) (lf 1044951123436044330) (lf 761883) (lf 761883)) (node (lf 1153058410315284712) (lf 8781451911086266007590) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 13221666949) (lf 3318163) (lf 13221666949) (lf 13221666949)) (node (lf 129204361732267) (lf 954857689203769368) (lf 129204361732267) (lf 129204361732267)) (node (lf 8412670172895966150788) (lf 1080977173957427276) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449944167) (lf 1098994321514725456) (lf 7449944167) (lf 7449944167))) (node (node (lf 918828891648401546) (lf 3391821) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1466419) (lf 100067638165556) (lf 1466419) (lf 1466419)) (node (lf 130306960629957) (lf 1004407179904008204) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298240007368016167084) (lf 8560226073697495678984) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 3422773267) (lf 107212048171024) (lf 3422773267) (lf 3422773267)) (node (lf 1107989974220161174) (lf 136353669906516) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8117540287063797563540) (lf 1004407181514620964) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 112434676557187076642734132) (lf 747687701318516772) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 999903581552459918) (lf 6420151563962208682000) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 69823350956079) (lf 9298023799943902789678) (lf 69823350956079) (lf 69823350956079)) (node (lf 2056403) (lf 116011630624816) (lf 2056403) (lf 2056403)) (node (lf 1144052860663513322) (lf 1071954575231434800) (lf 1144052860663513322) (lf 1144052860663513322)))) (node (node (node (lf 1122313) (lf 3408159) (lf 1122313) (lf 1122313)) (node (lf 130304812884109) (lf 9371810764144247308312) (lf 130304812884109) (lf 130304812884109)) (node (lf 99135164195684672269221896) (lf 950336496316022792) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 132506789404873) (lf 1099009165123027054) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 113810124972175) (lf 3440987) (lf 113810124972175) (lf 113810124972175)) (node (lf 4094074931) (lf 113261912113206) (lf 4094074931) (lf 4094074931)) (node (lf 100949364644900102929432590) (lf 1004396184921784334) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203907735759) (lf 6936723446222775697420) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 117110136283283) (lf 1409091) (lf 117110136283283) (lf 117110136283283)) (node (lf 434201) (lf 783713200473751582) (lf 434201) (lf 434201)) (node (lf 1777863) (lf 1004396186532397094) (lf 1777863) (lf 1777863)) (node (lf 9298276040563618513108) (lf 7231925407792333471780) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 417827) (lf 9664462864) (lf 417827) (lf 417827)) (node (lf 140200686117039) (lf 819754092120686644) (lf 140200686117039) (lf 140200686117039)) (node (lf 794719) (lf 950363986925699122) (lf 794719) (lf 794719)) (node (lf 141304224653501) (lf 1044949469739221040) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 900803498022609028) (lf 3211569) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 61026184060943) (lf 10603986974) (lf 61026184060943) (lf 61026184060943)) (node (lf 128107668906121) (lf 950362884595482632) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040960235) (lf 6125057697579801018376) (lf 16040960235) (lf 16040960235))) (node (node (lf 9346855575561) (lf 3309933) (lf 9346855575561) (lf 9346855575561)) (node (lf 33538661720085) (lf 17046683706) (lf 33538661720085) (lf 33538661720085)) (node (lf 53331750395921) (lf 950349691261059092) (lf 53331750395921) (lf 53331750395921)) (node (lf 141303419363561) (lf 1153012773601722382) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10671546515) (lf 1966275) (lf 10671546515) (lf 10671546515)) (node (lf 94905178124558541550665770) (lf 9372080983420424912926) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 5973385241) (lf 1062972118746890278) (lf 5973385241) (lf 5973385241)) (node (lf 17114783987) (lf 1153035864822644772) (lf 17114783987) (lf 17114783987))) (node (node (lf 100067236438150) (lf 7527136352371890192400) (lf 100067236438150) (lf 100067236438150)) (node (lf 4362575921) (lf 9371810780636921724982) (lf 4362575921) (lf 4362575921)) (node (lf 1925349) (lf 950367286131720252) (lf 1925349) (lf 1925349)) (node (lf 141304358985919) (lf 1153025970828460092) (lf 141304358985919) (lf 141304358985919)))))))
set_option maxRecDepth 524288 in
private def p35244 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14b473bc73b06ae05525c3c6991d81212e1218ec5107e428c75e8623109618d47608be51cde13242558b87049a3a6c82889f897cb00e412c81ea93f319e40ee80850956418a425c2431d8a428c75e8623082e07b40f8824d04b2096c010803d1d3641447378ec11cf607740428679095614cc11b842910e2246c45642438c7241941218eb3062a09340f64243a0ca090c128824f1cde212c4fc883f1d460c641878e7b1d5a00941ff906693f339bc760883f21463af426484ab17c9212e8328243049e39bc1288ec10c7220fc751884b20d6428c0f88ebd0992003c25590691d5a0dbc75c829f1cee04cc08189f8a0d73a8c1878ead06de3ae414c9096909741ac8328243049e3a8c425809304961814848909784223a52848c0550405212e737883f1d4639dc0998103010627d418c8e7b004a0ffc04f82bd1096247443f506ba0ca3a8c13590911d2a41ac101801300aa1bd473b827f1d8542461358ea304f209dc7618e77211f024c37a506b84d63a8c302865104963b0c049827f1ced21760ff8201002618141254243a0ca18e441f8ea320de07b40f78319061e003401080391cf63ab41ff90671cde3af4751836f0492090c75c8685053e3b04264885ca0cf077c09d8393113a228441a8839110e2164842835302a5419631c883f1d463a6c0ee905120ca07b40f7830f062a00e47568eb31cde0ffc1ba9082a0cb414474d81dd0c7220fc75190651d8219e48358eb304ce419c01c908d03e221c44398319061e20d441c8e7b1d5a21f447b888902760ffc15e9085059203f4193832b0be208ac74a86991d7e127432680bb00260812835ce9b20ca3b0433c905103ba0c5412c90a31cde3af404284ab0c3e418e8318236a0cf3a6c31c838906ea099c7568039061e07c2832ce9b0c72096c759906506ea3ab41879069001e07c2832c25d1cde096c75990511d36077441f90671d45414674d8ea320a209c483280551ced419e1ff9082a0cb3a6c751826b20a209cc10186511d8520fe16e9067214a41ac84781f1001e4194762883f20d2094412d8ead1d360dd4759506585ba423c0f8803d1cf600e47378021001e41ac8518ebd20ce0bc41818ead1d660b4c126825b21223a6c760909f010a12ac11b84cf20c9423e83586391d8a423c7378259212d423e8358635211e3a6c76086391d8a427c0f486130bfa0b748518ebd082e419c014808509561a6447b88fb106a20e443888af046e10a413590510a5a14cc1018e7b213300540b7506b85ba07b431a90a092032104480486d923621b2833c2dd03ba077c74d8ead20ce093475982f505ee39ec8358ec4a0cf077c75682dd20ce39ec01e81452131423e41f90a1211e3b12852c2dd214a18d40f681f104b600f475982f51cf5429616e90a31d7a3b0441f8ec5213e42848478e9b214a07c401080391cde02142559065099e08e2852c83f1d8a42848478e9b213e3b0430e82dd21463af430090a51cde096475982eb06061f147568e7b205e408c47b9091106a21c484650a5810a12ac8318238a147010431d81f0a14320fc76282dd03d600f417e8e7aa13f20fc7628ec105ba3a8c33a86770cf23b0c74d908f20de07ac75e800d0072091c73784c905462176255885ca11f093484b483f9d820b7431c81ed03e2008401c8041007a39bc75e8e7b107e19e484748518c8e1e64335483f9d82187c255869911fe20fc42880a7010a423e8478e9aa13b0464051486f907221ba84dc87911eb17ec42088f4a13307cc30082d8a12f0bdc75950958cf208d2849c6810d061722848ce9b1d46414413783311d71423e12682f51d65419e16e9066a11b422411a8e6f0cf20974760508b8fba1e643b05089810a08ca843c37106f23ab41838eb2a10b04ec161488b9076222a841c085072608cc840c4cf113941fe2678848a0fb1064020863b0875409e8138158a0f71064020863b087941e62c78542899f246c438400583be001402282c7064e0812264c4cf0b62132283bc8e310a141d60128419010a07741ba813b047221c441a884910ae029c0ab849d0a5a10fa839c84d20e3244c457506f808218ec0f7506d8a6628fa434c91310d100ae310802b03c541ae0a290698e460b62833c2e305fa3ab476286390e460b6400781f2a0cb212405348f3907223cc2fd50638d324186438891b11ed417e16982d5001e18040f9485d9cde39dc099810313e503e6496885c81ef03dc00980f8a0bb1c8c1878764a0b70d541b58a4aa0b302642e4505781264156342824aa0a7194433f86f6917b242445e50519d2a3a8c1368e9a8ce71c2c338c6730bfa19c281bc5e7206d413e23a84670aed32fe34586f0997b32f465f8576a09b40ac0e1848b8356007a242c48b0abe1212825c4190a7618dc21f46898d121a1c2e450498b2a0672823c595033d411647390439246233a820c92311cd40fe24784aea07b1264275503b82ca067281cc5e7088e124428184e4a06f111c274503589221312819ce8f04323a9237ac68b04951bce37a86050de540c63c283f08343165c0cf41978342158c0cb502f8cf21a5a816c63f0cf61b42815c17f0352070a35ac2a9040d1a9635286b50c2140a635386b70c212f8e8148be317f60d245f3502994b6293c1a28a4897c70d6c1a78be2a04f063473d50258116023c2e45023828a0b5a810c0370175) (ReplayFast.packedGroup 6 0x1a1412350e791ca4396496892aa1c7176c35787eaa1c3178c3ba83bb0fe9437e2f1877507a61fd286ec7750776435a492c44709112486491892091a323443e589191249436e46788b9924622e286cc2c10701434e2cb90d2a1af178c3d590c50fea248486ac923125d434e0bc819aa1a3191c4055041a0822482867c7790bd2197430887bd0da6202a866c17d0335432e29287530d121842864c7410e9a1842431c8ef10c5431e0be8785067d43163d587caa1871d5c860c58f0f4142fe0d581bca17b175c215853ea17719543298576a1731a2c37750b78f0a2032487c655121d42d6305814905b142ce30290b1809e080a857c23f0c2142b6314866aa15718b4827866ea15318a436050a7893a1a6262ac00118aa3a1a852c6510401428602a81fea13f1a1404682570491425e3f186310d85030e04b85c8817f02fc00680c2a11b164c2bb50678b2e0672828c7df074d412e2ba819ca04f1924393833510061e5c3c44ec78c6e1d82762c67b0512021c11b48a3920a228a188c145062241a2761c417095610a2433c4cf10cd22ce47188b29d8311242444ebf94de28640e48acc9d7b051475cc03702d13ab626085c89d3719243084e958896007a213c4170a66109a73dc6050c16081c00a82da9cdf004c00c82070c0e0b6a647c6770d2d32360418103013d32262c6857698ab08747514b878c5619b229dc03f0a7605ba488c6f90cd9243e02d820491f700fc82548878e460b52420c80510591e9e42089108f3f1e7c2b087a68d6b194402a86b490e307741b883f921052116022801e907f187c4fc48398c160b6241ac68b04891fbe0ed832b05891f9e48988fa887f1064261843e8c7f105c31185330851185e2c685408be7246c44345318b86132a1bbc889122621ca121c6770c7e1a5c2fd88f7123623c20abd067110d05563f385b30fdd00060ab8eb304863b1441f8c8b191e000473781550c6a0ddc2f785f10be6185c3118ebf1d7a41bc85182511d364144042823710e221cc41a8839109222244228e7b061a3ab41ba82c51d8e0c9c19587050a623a52422ce6f010a3a8c41dc0250cf90dde0aa8ea31d8e08ac75f870519163a8c41f82431d8a0ddc01e8e7b00823af4299822b1d7e055c75984170042004476381550c6a0ffc64782111d2a14c4326866d0cd6114c3c58427115e22c473b883910763ab4450890f06620e4c39d8eb90e320dc430886851d350dde0ab8eb302aa18d475183ff107e2e1c0f882511d3641440ee8377061a3ab41ba908d108721c441a889d072514c632682050cd6016402d879b0f2e15da1bbc0011cde05545c382511d3602140ee905102ae3acc75183ff107e39ec012908306e20ddc29882370e7f21c441a88490cfb046404f45319d7200047378e7b004a055c759808504863b1439f8ec70f8e1f0c3e081550c6a20fc6468c890cea19ec33e8ec30b561bec40288db11ba1af44228843093a239449780a70fee213441c8859204e323429885ed18a91cfe0aa8635000239bc75181571d660ffc1218ec5107e3b0439f8b8703e209441868e9b20a239ec0ee8085004a0e6444e88a1114620d441c883b10e224344278237014e17dc24e873d0a5a14cc75e906b883210fa39fc1551d46055c75983ff04863b1441f8021008200f475e8e7b082e14cc1cc88a1107222bc48684270e7e114c3c5878f1d7e3b1c38286709d83055431a815704863ab47608b8703da00f418f4ec183be055475181571d660ffc41f82511d364144835484b80b615da0aac1552146010420c8ea302ae3acc1ff82431d8a3b043e2884b0c3a0004737883f212e127421f852d213e0c34756871b0e7a243441c88a10731427e2968ec50f8a187473d80250732228441c8859121a05641b5873ea12f3a8c0ab8eb307fe090c7628ec10f8a187441f8399212e228a0aac1571d66090c7628ec10f8a18740008e6f1d7a12ac0aa9097907623f434f50898c8e19b20aacec104863b1475181571d660ffc3e2883f02a9421e323866aa103241448740019d46055c75983ff04863b1441f8039170e093c12e8e9b20a23b040ee87c5109607c40008e7b061a3ab4835c375211a42041ca506792362272000cea302ae3acc1ff8039170e09741218ec51d821f14425861d049e3a6c33c883f000214b42998ebd083210fc24e869d20cb23f441d815591460e62000c1571d6600e45c3825d04863b1476087c50c3a093c74d867903ba414441f869711ee23ec41a883910e2216448682370e7e0004003836b02a9212e4258ea2970f2e1c75141579d46055c01c8259170f07bc425c62f04563afa0abc84b060e3ab41898e7b04863b1441f8e6f004a2e1c8378ebd082e188c2998e770852055c2558ec10c6a1a14831c1ef001a09220abce6f170e41bc75e82431d8a188c42583131cf60094299883f060e3ab409d8e9b20a2418c31a81ef0016419441a885702ad4196042884b062639ec1838ead0276090c762871b03be20fc4388887211208dc16390870cf60cac75c8ec31d2a194415382029cef04ec38d81df115a22c441a883b110e216c4878e77058d418e75e8e6f13f23b025c3c84b062639ec01283071d5a04ec1218ec50e36077c41f824d04b607940f38e9b20a23b0433c80850c3a08dc4388873106a20e442b88f7121622241638b87093a12ac75e8419087e)) (q (ReplayFast.packedGroup 6 0xc401a8542a0eb00c401a853ea0b7061c826c0510aed3b0e21991049cef060400f4c8f8f8246b2496c65d2241248e3a190ca923b0ba483a491b8b2246aa48cc5972339245e0c2911c92270b9473b490983ba420a483c5eb209924162ca9198920715ec8c048f99036433a438c26f10e123c62f3912680ff17ac03f48ef8c2a323a471c61f1d8522ae1b3905a83bf077c84241d983ba4252015c1d900550b1e0ef82c6858b077c16242c983be0b22161c1df058507de0ed81f6846f077411b423383ba08ca11cc1dd047108d60ee82348477077411d4425882e1092214c4170851078e0ec81e289b7178426d45398a4614e229ac5230a6917b62ef85ec8feb178c3fa41b58bca06d23fbc5e30fed1fce2f187f28ff7178c3fd44df8bc2137a26cc5e109b113762f084dc913722ac44d48db91de236a41bc8ef106d0026489800890b3244c42c48479226211a449c9131125227e48e889e91c3247447c48c1921223022acc9190ab1237e48c891691af248c46b48bf924622fa46cc92d11b122564968894915322a448348b5915222d242ac8e310a9216e482885a8bf7246c2fd48dd9236240a2fdc8f10bf516ae46f85aa91b723842d548d991b616aa46bc8dd0b55156646b8558906f23642ac4009906e0022845c62b211514f62c685d70a7947360bc81bc8ff3178c3fc50d18bd243428c2c597230942fe2f590be8c7f00b431f4ec583ba3b1282ec63920b940f62f3903c886f106421b443d883210f2395c5290e55052e295814a8a8b14942a2453f8a4a14fa2a1c5250a85126e20e849a8873106421c443b883210ea272c5e709c9114620d845089cf179c27344e38bce138a274c5e709d113ae2f384ea902717a4409480b8bd2202a407c5e9101d3a1e0008e86a39705f40d041c18bd607020ddc5eb037506f62f581bc901b17a440648118bd220428b4c7b522d144c61ed9130a21f1dfc887502b8bd640aa8e4c1770331460627e9180a38f1e843cf8f850eee44828e2c5930cd21e8a8e1c7bd0f761b6486790fd0f3d47060c283e3038717ac0e151bf8842117a8dec491099546ee334879ca37343b400f41bf8bd606fa8dbc6070cd543463c190d0a36b1d643a390f6a3671a8489c51b18c9219ba8d7c575033546b63f887ab105e1f2c334872d0f4546ae0cd819f02ba4512876c5eb21d922be2998dd28fcf1f9c45751a980ea469e0bc9046a34b235449348b9888640fc22f88b9117d468e317866ca34305f40ce519f83ea3e9a8cec7790f421e943a290cea337034406b801ea333145403a81990ae612228cbc9150f2546560b29150a32713d48be51918f721edc308518f8b6a171c3f648bb923222ea8c6c6ab2319446e3a8911aa31b1a843084b9b89de2e6a8c5c7490eb643da495c92d0bc624ac3fa4889922622228c4c6af02a9461e3a887a0a1ab1ecc2f183c70eea1fd244bd0d5112d46163be87a4a30705e42f580dd026e06ec034806f0352122a885c5eb088e142c88551818cb6018c2108462a25b164489650b78bd60f9c85b48b7918622da8bfc0b3003d14de2918536a2fb110c2304f538b1e3d4a8bdc81522f31de43d0511b9042446a41ec00911c620f2896c75d225928f631486108a8314942ec8540937b15cc0cc48d591de2352461c92d118501860308063147901964f88065137945de3ce910f219d3d4e2928f528a7b149429e50bd8a4a42f28bac65b0b0e018c22184f708c145ce2ed86af0fc93e163bd865d0f393be67c28ef905123e5a8b8c5db0fc945a62f488150ef2203230bc5250bb21d7430b511b82aa45a43d04f538e9e446a74fce9f1f1e08347a9516f90421c4a8b6c609003d45ae0fa8f8ea25b14942ec912ca2cb05e42f581bb033e066c0689164a0673e4c1179032a2d31aac3509114a2cf176c3f5516582b645128b1c509206d21ee484887aa2c31abc2ed87eca2bf1494896515d82ce057c00f515b8bb21fb28acc4910b91455e2e284cc88db11b42bb433d8e8e184219dc33b0aea0cf28aac7ad0e62454e1c787caa24b44943c951318f0a44c28a8c17d229f16440cd51318bd22064898514d8a461cbc29c514b8b224422878c5b50b5a43c28a4c075208d451e8218914a28b01bc034801ea287209420951418eda435a89fc923112d44f629184210a69437e3d590de8dcf1b9c89c513b8112007a89cc77f0f0618422a0c5910a8144de49988c99212232289ac6af2267144c26551318f6a2032897c39d082544b60b28540a257409400f51298f6e1fa2893c50d09d144962aa8460a2471df43d051218cc6184435087b90fc9447e31781eca23b17ac1ec911d0096070288ec5eb07b243cc85f81a9003d446e2ec8540a233056c00f48659156219288bc5c70fd144563bd87770c212436489890ca22717a41f0880d0b8e06f2888c7bd0f761842887c5290f761caa83cc52520f144361448fcca217037c27251098a4a175c2a051078a4a150229ec42b0a794416292853c91db23bc4765103828a0b4a880c5e907d21b84408407f8306112c2bb407d80fa002c03f50cf8cc6433a488c6470c52244287fc6e70dd2184287ec7450eaa184287dc7ad071a1f2a206c81d07c2103287cc2c11fd943de36986d90c2143d62cb819aa1e717ac1ec90f1830a06f2877c597219943b60d580d1037543ae2c986690f49233e86a88cea1d3) (q (ReplayFast.packedGroup 6 0x30de61b8c3509ea30fa61bc4f109f630da990c67f0d794c1e0268193260d4c7e2c785d90e9e441298ec6db089a138a901c5db24054c6e23c862d006a10f2984c59702ca44249848542a63318a4318879ca62f160427a85ec8123050c048801ea62b1604989c5cf0bd9090e30a8242a6231434388530f830a0f640e0530d926624d446488ed09b215242f6530b8b2201bc0b18198848b0914125808d04d11fbe38d87eea6131df40be87a3033a28ce01a862d08f210ea360c6850c6a094436040c1849e00e406049c19382073451952f984a24baa7cecb471d5f4be45414e8f9d1e3d1c10b8e889d1f082c1118e969cff17642ed906a844f18cc31b81548437086c1108215045a39fa10dc21b044e083c747421b84363a02748ceaf044e083c7484eaf9f3a08347575307806201ea982c20f042a3d42981c63503dd4c060e68a6a83db18e40f652ff853a20d297ecae313a2074c50d52fb93a60734539421b84363cfa97cc1c914594bde00c816ea5eb40948d980b8a5e7206420852f1a20a05ba977d2ef1ed20bf478d52ef85f60be479652eda53e037c37852eb8c6a07b2974c03702dd1aae2ec86ab0eb21f92973c80f10221e0c88852e58b9a17b2971c3e123354b862e684fb0bd916862d08558a5bf03ac072801ea5bb022405d52db811a02ea96cc71709c21c3a96bc03d008214fa890c7eb22421fa2968d10525a2441a96ad0290fd54b4e8839105028a4b4601f8168a59f464492352cda056060c0e189070b8a113c27241838ae6060c27292cb8932007a964c4e909ce15cc2e281c2a17b163485e52c78b1a12228d9c037007614fa8cdd2b1233544863da91b32241466e8cd848ba56207040df81830915406e366901aa58b44e440852c381a6036400f52c18f5a1f2a95fc08901e94af688886e7901a1b9c40752bb8f6624aa95cc5c309894ade22780db09c94ad60e48a6ea56707344dc52b1835205fc0de52af8a2a04e28d6c1a923594ab62ed92ab8d761faa954c1a90b914a9e01780baa54b123c26e52a38d621faa8f1c18323c54a863b7876d15d54a7e1ee80dd03814a762b0856322254a6e134905704c14a662da85b307c2482c94bc3e110194a561ee81c0a5270b041e2838f1fd94a46434884c97d31cc43978be896bb1ac41344189828206221e7c3cf16ba0f541e58b6496bb2d741e68baa879f0f3c1e383d316bd0f3e1e783c307a22dca23dc58308f54a3e3588262a4f703140da51d9807e41aa531c0e1026d162e22191d888f715f42c58a6288d711ec2358576a34b192c32485769897172c29c4a6594ca16146254e678c721d925b4c62b24f529363ba892b925617b24fdca4d16d207144fd4e5d81be06ea4f6c5eb0bd20fca4e3c9ed138d2de672e87c51ccd28e62108536941b469486249ed93da28e40e68a6893db074c0e28b78938f271c4f681c914194a360438271046543a612b90e8a4df19a4933879f0ae21d54244926f09014a2e2678236a5131b8440852878d5e40d2942c6e1101d4a0e3be9266925724ac47241718bb61abc262416d82e2003c0b65281a436137a93fc5930cd212028e1c779101a470c408527d8126007a93dc62902a949e607784eaa4ef1ecc1e587f4a4eb1c8c3b252738dc61414273527189fe14045c8526f806a41aa936c41d0b9149ae31c875ea4d3107c2635267904e43aa932c6df09c5454e39b9152a003108480052638efa207492b83db0f4a203440887550c8e4442930c1f9003d497e323862b0c214976888880aa4b718c492cc67f0c21495e40e9178a2a71eb48a9525585521bc2929d073084949468388424a49f18cc21d524d835603940dd524b88a215da8a3c535228e1e4a494c17521be1dd42ac893091370e0444d8928a493125426652478e421d82922c17b00f1490e04480b8a483111c271523f82fa067a91ec6a523221f9291dc075032d46ce35591b2a473123c46c504b8ac2412a91bc6af0a261c5a91ac03b087148ce2e284caa463110c88e51e58b9615e427d842123c948be06d801ea45b10f431984caa38f20848e3522b81c603a400f5229a40e1fb281ac5052069449632d9124a44f206c3bc87a4a44b20543da92238ef2202a4dec55f137948863ba91dea43f18ec835521d8aea067a90dc8c911d548660bc819ea42f13c488e5215883e14da909c3e703794846357850f098a170c3f644af883e12ba907c03b087547de8fb8932a41b136489b87f2a41715d40de51ef8a1247ba904c1850f0a0f9c19f52078b861332902c78507ce204a901d1910b91480601a802f099147fe3c082cd0e5547f62d287f2a3f718448fcc4970daa138a8fbc8c909b947d600c8168a1b7436c29a51d78302475a8f9c7b323e31db43fa51ef888e13928f6cf8523221fa28f5c44309b539de0c38e76a08b411429a51b58b961cd48da51e989be44dc3fb51e787d245a28f2c5372086239c2f651e382fe007a8f0c76d23bf1eac3fa51dd87da07028edc05f08bd47662ac89310ff5475e165814aa3ab18dc21d47cf8e5a1a4c3e751d38922138a3b4c44309bd1d8e3b486010ec5474624784daa39f172c39791b58bda411429c51ad82fe052a8d5c78510194676316843aa333023406051818f26155422e51278f6a202a890d1b51015447624784d8a19f037c865c49109c942563be87a2a10b111c240508380f6) (ReplayFast.packedGroup 6 0x8446c182730452357c637809326bd2d7e9ca80f7156d0fe613d9395050e2bcc64942878bce17a49ca80f70de61f044178dfd26ae398c7148daf050e0fe45b040f784f603dc5798c6516be324e1088cda96bf319413d80f715e62d7c1468d4b03ce17ac2b5856d0bd215bc079935f0036024c13386a308124cfc32b86111b0e16e42f485eb23fe0fca5afc0f71926319413d80f715e64e343828b5f19d64ddc3e28213192d2d7e5af856d0ade0c3c1a089ed0811361e187834107e533ae1088d8698cb09ec07b8af31ac63194675827b19c6324e079935f0126099c382841298cb358c10c8dc895e7179c2f48c6519c64ce402a90911b1e07fc3288dd108120cc46d9837515e62aa43668afe98cb2ef41158cf30c9a080c027822918c92ef699c8055212207fc326865108120cc41158da11c9237ac139939c851b08a41158c9281ef03dc146935719be37f470b8e23177a424432686510e2a04ac81683f916c209f499d502d990a08b470d4e239c520fe413a8b609c2f0a349ab8dfd19be1f042f4882d1c2e08445de4e178ada15bc2ae8055212207fc326933326861e8a5decd5f177a35ba6feccdf051a4ce4049935f1b4f08441148c6e99bf0a349ab8cdf2672024c6b1935f19d7085c63b4cdf9b7a363c5dec371077b2ef4142c3bd05092ef62f485eb16c22dbc1ea8c1096c72d7c6b18c77041a34ca5afcb5f0412084c6354b5f98de087c696428d84f60a3207bc27b0bce17ac07b828da6ae338c67583f916be2d8413a828d2692336a5afcceb19be09bc5b0428b8cee1a62142c5e90bd60a145de83c116bd0a162f485eb07660ed45b1427b9b4e15b42b7828b04f60a146de83cf27360cfc18693a0850b369c145827b050a33e42048b60879f17a42f583cf16c64d4c5da42859b4e0a141088d6e850b369c1458d971bfa09ec3e085e9050a388c76288791152414c71387c51c52387c70b8409105d385e38287091c36385c269902ca0a74e6c2b6856f061e0cfc9cc42859bfa179c2b685e90ade4e2c82986511c3e08043e293431c4d09ee142827b04e2365a142cdbd050a363a145cda7018a4e4c1469349051635bc13d8d6285170a2c13b8dbca727369c55a840927254e666de8211045208ac9cc8d6ea7272aac2f581cf14d934ee69d8db9041235aa9b9c03100f14d8e01293729b4f4e7c1088da7272635aa6d3d39f04564e349cd856f0aba369c18c819b27464d8c50b53a38bd60dac0c68f9d0f32347a9b1c5e70bd628940658a129b4f4e7c115822904224e6c0f3856f0aba369c186819b27464ddc6828251031a4d8c50b53a386624e626d3c5b90ada1cac6d38df326ee4d848598c970f8a32729bbcd7f0f8a361a9b0c64d26ed39362f385e90dfe1bca6f9ce450f8a39326d3c0c50bce15b42f4856f04a209744f6834120a6369c6f98c7b272237aa6f9c27f018a043455489cd06ea04d46d08707156d369e6f98da726c24e729cfd39b0bce15b42f4856f1b724e8418683191b6637543e28dcd13da4e7c1a090531ba14e862f3856f0bd615740cd8d0d031a289450980cb142d4e7e6dc82511b1e0a249cec37515514e6e9ce821d27354e769998d33042208a4696939118d54e6e10582232666358c9c88c76a73308040ff864d009e324a9cbc04f03fd4e566dc9393042235aa9c6d38d1b163764114822b1942013c101864d1ca14e4e6dc8229045632047039391809e4e3e326820296f32de4708538d842237629c5d38b04c64d1c9a48d4aa717179c2f4935120a6352e9c58d4b1a5a08846bd4d4b842a08246a5538b9a6637241078d62995b084465653898b7216b4951538786ea210c11953858b5a1574186830f220d4e0e1d68408a7031e643af536f88a6145a67cc3fb07ee36e2146ccf926de09f4146536fa6de36f267cccf91c4609ec6e8537f8bd629d29bed3790bd64dee53f81d713914de60e581cf13bd2d961e083bb076a2d92948d291013d4dde1019375802e18429b9d077013d4dc62f485eb07e215b42f4856f0bd60fbc152834097830f4c1e38b6e96c317a42f58bb716c20f345e0533985364ce2148c3c518210a361358291051a338c99c8d62a6df09ac13f827919d64ce46b7536d87920f2c5bb536b809e4da63288202a6cf0de419482c4a6cb373412a8d8e877b17a42f583bf077a0ec45b9536384e209dc6af53619b4e09c467c40f38bce17ac04480f2a6bf179c2f5804b01f54d7633d823681e7049c079535b809603d29acc0fd01754d5e2f485eb07e14d56027801ea6a70f145de534f8bd24d3a9a8c6470bce17a433f86f90dd94d3e4178d5a879f17a42f583cea69b1aa4308534b8d6220c29a4c5e70bd21a2c32886f6a68f179c2f4868b0c8e1bda9a2c7a50f42197487e53098eae4c229a1c30f067d03ce02580f2a683363c1278cb4a67f179c2f4840908260aac37d86f2a67b194484853398bce17ac99c533b84d6179c2f5826f04f6369c67c93398126015407d53378b2e1e9299ac2f505f23dca999d3331b9208946995333843a08ac6a5533194d64cbe50a81c915354cb61aa8ba28313064c0c440a18052109483980a0a657016c02a84e4a4ab19fc32886fd09c24952994c47320f94c9e042826d046d461e4119186a64b1b343fb5323888613d426d49b19362007a61ec5830b0230f216bc72305ad4b76017812725b9)))) (q (q (ReplayFast.packedGroup 6 0x227c12f856d0ade15746538ccd067e0c340cd8d1519a3063450f4ca78006227c2b7855d194e307a666c1e7009216e42b6855d03f607e414c82a5054e33343d091ff12d616e42db85e90c221a443519029105d33360f285bb0b7216dc18c91d712d643f400f869104ba026a65ec00304be4ccc4fc83bd19620cc418e8799197308746ad4cb1843a34fa4d8c5f5136132a694881e2994f15b42b789f9061a0d021dec5e90bd60fbc6de821104520ef2651c2111ae5324e108822b1af532161158e1a98cb15bc2ae8c1f83362ef69bf8bbb9612072450f4b778c1207f400f4b6f805e013c03b8205015645b25b0d35110ce0abc4f6c64d040926c62f4882d1bb1227e20084051b71219e027804b055d097e0018cf904bd189611e92608beb16e42f485ad06ef1fa49a587ec84bf17ac53a825f0bd22c42001c5e90736000c1fe937f05232c4412fc3cd15d903de1488b7680570f345f940038bd617a41cd80f707de012416e83770c4a17d46998cb504be094c6e68d8f0c4200ac4fc8327054a0a9c1988ce31ba2000c6d9402b8c4a32d41298d8f04be37341bb8d330bd617a41cd83ef00920b744f68dd5054a0a9c18b8ce31ba234340158ec48beb08742fa402b90e621a401540038e363b1443988691112078c00182c68beb03dc312837707360e840248ca904be094c6a78d31269e19e42fa861d13620a941538cd91aa64ccc762822910f231ac4808699093a356c519870b1a86128c6a345f581ee0ddc1cd86251952097c6a782531a6219e42f585e907de0c9c1c4804904d60b744f68d57054a0a9c198831719b2354c69b8d011d8a04ec43988791112240445482c70be217d438e902f0d321b3c2ea90d68c4b0ddc2f585e907360fbc1938049113e18944f682a505320a9c1988867043a355c66c8d311aa60c5c7628d0110ee00945afd0771919219e16e8d331b6637549b28ce31ba2009c18b8ec51a1a21cc09d88691112078c2f882c68c4b0ddc2f585e907360fbc02482dd013a0c9c13585e7266627e41528299054e0cc40fd82650c4a046410e8cd91aa634dc69880870e3608a47628c6b10e621dc444907710aa001416380cf0006134c0538d47093a1c1c23e85168c4b34cc6c78ce31ba2009c3128ec510ce078a4fcc9b11a66082c6b149b184220874696489f813a0ddc2f585e907360fbc1d080490b6e15b42b785ad0aba1a4c132823f0532352c4f6872d113e1e841a0882f06121c2c3348663220e132c21b89b1094e12ac71649ed8ada15bc1a0830b19d637524d8cd4b0b7215b42f4855d0e5a47fc44f87a1105e1974331896f0c21227e2f4882d1ab637641048d8a86ef17ac2f4839b07de0c9c024826b05ba16ec2db856d0ade0794126825b060e0c54189825906824dc40a582a703f2026c00f84190b5a1574883837719a236ac72c883f1c6d0dde2d685b7099a16ec04d856f02960ddc6848da51962366c29984ab13610dde4f6889f1972329c6668377194527b66f78e551a4633d41bbc71b02763b141bb82c6913f021433c823710e621dc4449077113e00a425580a6913f379468c871b02760b1a07bc04904d615ac2b6856f0b5a157407b8d3f049a096c18a831304b236f46cb8e1f1c4e441c65e822b0452187470d8c8513f24c6c70a43bd9ade3214142c64d04fb013c10242758cf208da07bc21d1b7901262f485eb00920e6c1f8827d01ee09d213ec5eb0bd201241cd83f115560a1413ac56d0ade4e6c9cc8307067d03de2f5828501ee0f541e58b6e81ef17a42f58b7707923042024c3bd01ee012444f939904fa09d413789ed1b06357c11593471af527b613e90a52675227e07b89ec879f072451543bd81ee27b407b83cf273109ee027828c81ef09ec1de80f70826227c41285eb15e72a0451581c91689227e2f58a2f150a07245a4486f842234121ded39b0ada15bc2ae83bd06820c340cd43bd84f601249ca939b03ca03dc2b7855d177a2bcc0cf819b009e0c640ad82030c121934328801f059a09fc1de43f9857a21fc44f8398877b16ec2dc85b70b5a04344e680ab013609443f68aba859b08ac724427b877a4e6c0f380490bd217ac1f8856d0ade0cfc13d82cd045608a470d8c8521664d821dec56d0ade4d5c1a1404980924d5c024827b1b790a1e81790611d8909ee2f485eb050a0ef49b68b60809336e413d83f501ee0b740248ce327360fe46e88b5f1b9208bc63b804f03fe21bc6c78251050e37325afc3f91ba24e6c13d8ce300920fd407b82dd0c9a0804101804f18ee21bc9a08083004603fc477c399013e229683b88a490df3b1443a88a3072a0dc41ba8dbd066236ca1fcc27b19c6012407b85e70bd217ac37993490ca2363c1008203009e31dc1178dc91c9a4e2420583311b660dd460f8bbb01962dc2197c15b23ad0a1e83288ee809309ec6718d6304323724024828f050237449a38d8e8093358c10c8dc9009237447268412809309ec6718d6300924e6c07b85b90b5a19141438ec51b1e094455d87eb104a2ada143c87310de07dc193832f13da36f213dc3f501ee0b740628db915e6358c10b821918ee37249af80810126104c6c78e4d0732374444e867b05064a2a07bc5e70bd209ec9ca80f70de60a1c6718cdf1ba22bcc6b1821718ee4d7c0498d8f05062ada143c5e70bd24e5407b86f304f60a1c57983f916be) (ReplayFast.packedGroup 6 0x27244ef81c913711c663a5804904be15ac1eb864d040a013c00b82a5054e0a640018b79077a079c0fb8c771b1e374467180871d8a21cc43b890d20ee1c6412e8cb501fe008c04f47198f160b742dc85b71b9a1a4487e86111baa1c643e2861d0e711d2e421825f0ad621b40fb87991baa209c6b1874b00920f5c1de856f15ca0d4c1958db3270a0c3498d90f51a1a3704437c533144d21b6001841304bd210e001825f08260ef4421825d195a01249a8874b04a2219c12f856b07ae2d840f381e503ee16dc2b785ad104e21b443788dd08f2328c26384a5164d2376336807b00f2182487a80d3223121b62f3847d02561472421c0030092097c2b583d716f207dc4218b7f0f3221b2421c0030092097c2b583d716f215b42ae81f7230e09ac16e8843082521be1088d7690db08446c5484387ea209c2f583f996f60fe4629474b9b4e31dc10b8d628ad7000c204825e877b097c00183bd009107de12f8003009207dc1ded33313f21934143804f113e0812166c70521590a1e1438d33044631da143c229043a31aa13dc47d00f107de13d81f704ba094400189b116f2079c12f804905ba08ac1148211077a15ac42182cd050e21b43a5840a850f0ef413d81f704ba21bc656827b1b4e012400189b116f207dc12e822b077a094411482110ad60b7412f8843059a0fd4135890906ea0a1c9c2830f19d64c6c651853315c222061aa8b3e90db0a943268b610cd61c1465042cd9926331c70d8d1f054a0a9c0128cf3059a323483f8ec490870eb4205874b0f4f21c4663474ba6a21c14156864d215915ae6398d5f050a36821dec27b042208a411581f704a2000c4d88b7904be0c342b58355270601241de82870d9f0dd456b456b861a09ec1088229045607dc128800313622de412f938300920ef4143837515f50a1e6f08c7b1bd60a1c6b343bd9b2e31cc6af8da1050f0a945b0427b83ee0974128800313622de4024825f07ea09ac16e8d8f196a021413d830d270e36ca13dc9b10ade157413d8ae706a6066c516427b8ade15742b541f7800626c45bc804904be0fd413582dd0ade15740fb830f063209ec6e68db3050e363c1de856b86d60d540cd8a1a877b17ac5418ae715f60f141958dbd0532358a143c67906ea210c11a427b83ee0c3c2b785bb0632052c00189b103ce07940248287077a15ac133827b0bea1b3c3268b770ca20a3438880af26511b3e20c83191362079c0f2856f0bd615741028611009e1d2c0ce906b016a271c2f5836b06aa27044fd427b883201242f4827b002602bc102906b0c9a1d74414822b1ca109ee5bb801f0cd609ea2b5c3bd08320a1c0fb830f0ade16ec18c814b03ce079412f8003009217a411f823d05320a745bb801f081618443a5874911fa20a21dec0490006097c0f389b103ee0c64187856f0b76052c143856b0ade1574204841303360a641338b6f051a1934335866f0e16120a143c1f70632000c0f3825f009216dc2f585ad0d9e0a1c65183bd0f4e32b426684ab14462c940e48a788f4f369c649824f01e60abc323866b0dfe104a1dec1f7063215bc2ae819a850f369c649856f0aba066c2db85ad08f228cc03e8671016a44ca0fbc00313622de40f3825f07ea012413582dd0b7215b42d6855d050e14b49c29105220e1cac20c816502be07dc1de886d0f4e1b3e1088d7e877b16e42d687ed16f20fd42db85e9081620a43678611047e0ef2436c5b90b6e0a6415382670d222dbc308864d05191e9e6498ceb16fe187411482111ace31bc38d84790e7a01f484080fd11020af20fbc55d0b5a441420c856d0b721cac883852d00061fb45bc804904be0fd413582dd1baa37346d987c50c3a1c6c46e873d1b7a242c3d3886d114e0e541ba8d8f047e08f414c861122ba358c31e8045065607da143c5b90b5a000c3f689b116f2012412f83f505ba16dc2f48409082620a45b58dd51b9a1f1430e82871ac6085c10c8c771b924c6c3858dc1098a371c2518c0106aa310a143c299054a0a9c6c78ce3050e37425b5c5e9105209ac5b88b7d177a2dac5bf87c505320814433822919392ef615386ff19252df61148211192e09f46bf4b7184d62dc45b5cb6b07f2300c1aa8c5687f307341fc4b6b8bd62df41aa8b6a96ff08449bb48fd8b6e15ac2d6855d009e015414682b10e1619bc1278483099641aa367c26b0c7a1b7436788fd11ba2dc65b887c5045608446f9864d1afd2dc6675822b0c9a37ca46ec5e90bd623745fb8c2307a62dc247ecc85042219346b748dd8bd217ac5de8c05078a2dfa367c5eb1b7a37546e68dd10f8a187433b869711ee23f446e88a30d9e0e545dec3cd078e2daa5bccdb9045608a41088e0719020a146b549b18006012412f889f87ae10222fac5b90b6e0ef636b869084bf000c024825f113e0ef46de85f513622de418c8c6496f326c42f585e907de4ccc4fc862b03f60a6433582630e0a37622fac5eb0bd2097c1de8dbd07de000c666933313f20cc418e87991bb10ef612f83bd0bea333465e45f5983e097c1de8003009217d499989f903f60a6413190ad0e0a32e22facc1f04be0ef4001889f009216ec2db85e903ca329c0fc8299054a319418c85f5105a2c3c5bc825d01362ef40ad896b003d307e12f83bd0006227c2b6856f0aba0cfc658830d183d0ef62f485eb07de0ef46424ccd8006)) (q (ReplayFast.packedGroup 6 0x2fac39a8c50a45f42ec102521f8c06182433550538bfa414a909c6090c1e1e246dc4ca38c1e183420e8ca2a42338d42558e568ddf182420d860d083a1bba8e7c4eb0e061392078c08901e1127e2f281a50f5a127a078c04b01e147261ef9288a36b0d0c19d878105b146be03a92aea33b010490f45ab8ab216aa8c3c227086d45b6125914d8bfe18143355133807a07c2874c47d0ce1415e14f9056a1cf022407850e1828a0b6286dc7870f0240a280bc2db0c0210ea78bc1ff0402016485d40998132092a0d9d01703663c5a859c5610ac60d021c3c1a50f5a0e1a842c41308120f6c414508188e24672830c57d22991a2631a81f089371724344849aa0a7181435e50458ac2158c19f502d8e421efa800c04b00ed32e63d58cb89dab0f6c8d5415782ae0e4a762c33105b53a3e19d834303020b62199c335066615da731c785102132e665c91e08ec31c8c3b04e598c02182c35e4e5587b61022728c48f09e21b3498687f89c9b13c49724e49903e104a71bc0db026d02f604680bc9c5b03549174e29903e1042713c63903e1388e28684e69c3f113c2754e1b8dc603842734e178bce111c6444e1581da007a703c18d1979371e6e3891e9bfb112432b4df3879624aa6f7c1e504d137ae35186109bcb1cbc6e64625879a47ca159c2b30c4a0ac26f0c7b309fe24aa6eac7ab125537462238b76893f248482185d50afa1cbc29a849f1abd373627d8421208a17b23b0c6390ec1372627384eb088e147a6e3d0e523c1126e375849a97d71cbc3988bea893f127c3e44dc18f6636f627d892a940b13ec5024bf98e6a14e25b9c3cd25752d9683a819887730ee41d98bf8938b2d944e28b7283e709242ff81f29b73106c29385769b6724e40eb897c9b5f196c58c4dab8bd214942ec87b52049369e4ae81cf12f9369605580b1003d36862c8815d2391366e27784fb1661365e9bc937a9b1f156c2b481989b173b9c2998ed49b0f17fc302866e829705dc0a54d838ab615a40cd4d7f8ac246ba6bdc17b00b9298e2868a629aef159c29482d9068135ce09a87030561331e20084051fa10ff620083fd080a3f12637c075198e31ba4e2c3b3138935be24484830c5a41aa6b5c04b005e01e26b3c7b50dc2205c4054d63925e44fc1c04d5f8a46174446b4d5b92ee007a6a9c967003d353e86d845c9a971fe489b92a49a8f05ec03681989a870ed41d78aea96db06141f181c0947317140dd4a378ba228e24e2c3af076a2db24ddc1d103aa277a0e5c9bb0396073c4e249bb946e075c4dd4d3f8bb64842699c5832369246640d891897830eec5e048518c562142698c39b081d34b617287ee9a4705fc0dd4d1f85fa4cd2532c47b14c9338e2f48ce299bf0e7466f45a98b9616a268cc7ab21c106260268188818302340604d15830a484a471c02911c53436393860b0c0e1bc439488129a131ecc1da91f09a0b13a4273844f259534063c1877f222243dc4074c898a4a322267cc4f50886136267ac05108d21142679c179033e43b48a24ceb891e4c8a671c5270836165c3bc857699bf208c66dc75102a933664138412999b1c2c09c4cc78c12180c3378c730cd5234639b88d0997b15e42e9872f11a3234429c4cb9925e24843e44cb58736104a658c779103a4cda656c5111845329e20c860f0c06164429f910502ca1d82651c7bf0b9132862cb9256993b064c2bb4c978f56173c2c1876d1255324e3b692ba990b4bbc1708f1e8ddf1bbc2754c818b8e1faa63dc5cb125531ce28a8c2298df106420d8595090d31ae4be81cd127131964be81c91281315e1cf841298a7144c0b84c43848a098a5bfc5e90a4e106c4d7c78516fd26ae2828170935313b46008171135213c427d89aa935326bc27a89a882e3106420e81709847106420d80750b2a120a602c50d1809307e2779000980b107420d926498071ac41d081549803106420d927e97eb163c29f4bbd8b2e149c20d877d16ff05f42bb4b7d830a0d0a5bdc3db218d2de63a8859722f52dde06a849909c92dc640d922296df4c8435e8681101516a62bc85ec86ff1424842421b84363a3a1bec37f0b520df25b5c6470d0e18425b0c583239d27ee2f690e70fed271e0e48a14887f00ec319843e8e33000c38c8a90938707344e149c18dba1b5c30849b18016003407d490b83924aca47ec08d21d12376348861090db013c03b484380724c0a3d3c5ff03dd1d2e317803903dd1c6600185eb14d616ee0e78a9a8b73193410045b78e360b222b6c3170f4115ae36287108abb18bc01981ee87f3129c54a43bd838e29aa146c1cd1611097e11f823d16ee4dd410241f78c9a0b32079cae115ea0f1c5a140498ca20812001c5bb0006012412f82dd0ada15bc2ae81f7077a07941fc87a30f4a0c3c18c8827029603cc6dc8dc91b6608641178d6318ee15ac19f8dbd06de0ca45fa40f38ade16ec0a5856d19260a34027856b190a0cfc102865116ee08f415880f316f208ac3d38da08ad7013c2dd85b70ade0f5c14c82a5040a43d45bb8b6f01350fe61de825f0ada15740fb918707ea000c024826b05ba16e42db856b07ae2de43a5864d05320a9c1028017009e1c64421825d16fa1a4487e87a1104e08a42f58c9d0f8a0fe2421c7190e96012412f856b07ae1934102804f054a21b42b7855d033e04bc421486d84523182421c5eb0232) (q (ReplayFast.packedGroup 6 0xc3c9f5c7230ecd4fa633187a2a7cf4c6c01a843d0c6e1e8a9f2c6b30a1e132a9f1c6e116e14f86133868904c14f7e2e7857911a14f7620e841909994f6e3d587cc9da33b4408a8f06a7b31eac3fb4e1f8922387a942c81f2509323e8758593191d4f5e2c79108a7ab1b1428153438cc61e7a5fcc58317f12f862789342948f2f84523834b149537462858dd0a7a319949e853d38b9e45529e8c65f0c2149b6293926ca78f173c3e6526ba4d60c6a612d3c718494f3626684c9092214729e3c501140143162e790c4a75f1b7c41953a381c2141c939c49109cd499635d87ec97f3172c5fc518b8a1e1c428acc5e722b110d621a853e9c2b124493940e781ce385289ac06308c1140e24885032481359e3c283db102123ae248850524c91f26286926488c7111c45e4171a74605c4865918b11d6359c22987c908c60d9c585806f0bb6144c35791350992170c24a931b214610f431b87ed074604d4132871105464a420b8d0cb23161f2423185db06ce4ebc9e3819302e22c2a9e3c3672196118c3e485db23164ebc2c8819b0a7e05dc20c8b0b226a12548a253afa78e064c9d753c7815a16440cd853f02ee10648a241718a2644d40b8849512354ebe056896b123544d62ed9134a747118c1b393a2a3170d9c9e38b0a91d74f341b38b0906ce2c2c1b390cb0f9244b42318b070b9625ac475806f1ace161c22985db0a264ebc2af8561032a462c588876d27a248b42e2849523ae4d2a9e8c96b015a049c9a591d715da17145b984e509ea2c129e7d2c3025d4f1e231836727464e2290ad3c7125d23ae1b38b0b06ce1f248658463161244b458385cb032e05346b385870bb61abc4758b110eda2bb41e68b730f6613d48f88b05125e40d4821921491d723ac9e58317032d359e6b393cd86ce4e9a6b3d0cb02fa45246b353afa47e4334037806902b6007c24a80ad245944ae2b4817b22554e96226857688c7118c9d751d9a34a19aa728c5cd1ca1359e1b38b0088c70d9c5848d6706ce2c0c86587c923b20d9c2c385cd09f617b447488bb00be44b458384210cb6118a8ecd0cb0f9244b41b38197029a2c0c8f28b06a09705dc0ad81989acf0d9c58587c906ce432c9e6857d1ace2c443b693cd0bca2c0403a8595247e2c0c5848aed15b217440d287b316e605d486a84f1125e24d45828d5f10c64e9424691ee9acf1f241b390cb035e44b46b385610ae22c0403a85150912120c825866523b1359e6b3817d22922c029e6d12d160d4f2e3da881721c5462e3da881711d6462c40553b5813a4ed29e4d1070a8a163483e4d019a0220329e3d13f07054f16319906aa7870dac1b08a46a43b158490e53c18c7610f29dfc17d07dd0ece1d983c115fd36ae6d58130a0eb176c05a86bb20e94ef601e81eaa7770e8454d53b986a20d7455f53b5825e04e406284ed09b50ee61e083b8a75307941305365844e41aa8adc74726f537962889364922b1d748ad48eb902e1ed48b948bd81c21b8c478485f917a23aa3e4c367161e0d9c5858de5188e4ea41b393b51602196c57685130afa1cbc2e987c910be24544738793262e2c142488557274a1db47118b10a74b069406280e1036a0f2455547c98f5a174c82189210a6a1f2420f93a4a76b432c1b3835527562b629d4c36721962c1c9da836715b24ea41a58ac2a76f1acc13453b5a32a4eba9d9c44309de117a6f2cde5188d4eae0be91489bcb0d9c9d390cb27560d9c581817d06ce45242e78583160e379458050cba1960d9c50f53b180aa08129d5d3ab275f0d9c1b08ac2a75b0d2c56c53aba1960d9c50f93a9a32a4e9e1aa8ad8a74b1a4c26493a3816a2a42865c1c9188f0d9c5844c1d8a0e432a257c48f095d304e60984f5183930e661c84f5188d4e861ed8e28a73f24c446f8792a4d323b446a85ed0a6a13b49345061a3c2233c830539d87b610429ccc435098d4c0e2e99302a72b012c00f53938b2a1444244538d80de065a9c5c38d15ed4e26289813884770a2411d538796822c742108b2aa45b48b426347a782c2065a123c039011a093c3d38246a70b01a49c1cda5026943ee39790faa6ff180c00f52d78a2604d283ac4910a0e132a30dc61b03c510c62b9819e808710c483a91b325ae010a918c4ef24614dee87f933aa6ef0534830c5d320c14dd61a58ae2a6e3073c5a2536d838e073c5145365816a04e2923c089027110ce3b185c30b66491c219863109894d7e370933a9d8f14fc7639106a6af0aec4e64a45839e2d221b4c35106ba0da452251d189e24742015c3d300553136210857d0ba214d25f6cee91d5603fc7844be9989a2fa45f640bd849e02f29a9c8331cc94d46319843697e3161c5f8534f8df21f926b3c7b5102e359c1f5880ca69745140cb53498baa43ea626c2dd17d21cd462653478eb61d2430851478afa451a99fc76d034a0f343d991f1125e24c489f88df0f260bdc17283809183230425651818dc6139a628d07d267e10ea5f8c53511a6410c45e891523012fae6288beb17e14d0e2aa911ca683079c1314e9588363a5299fc63304c52f861b1835717c14cee3c283e510254a263c283e525114ce637187109cb3396413453358f0a202a981c15111a14b2e2478d5ea5671cbc3e552af8eb2441a711c6df1c454a462ff86ad04960992945c6ad0c72099293fc0391c4d49862de84ea98a3) (ReplayFast.packedGroup 6 0x53661729446a9af12e484054d589ca1bdaa69c16f29a316448824427805a109aa67c7e70d2916de09d85b6a99b17a441848e38a6600a448988e2a99700d49274a61895614cc53054c9a456241aa63d06f0a8553164138410a54720941cf92a29a1b343416c54c39a2a171c90254c181ba2db2a5fd1e30aed52f63be8597230a2e1c3d054bb8f0a0d0a9dac443091e4ed481f54b987be38a226fc44309ee137a8f4c6cd23d152de3d987f6a8a7514c2d454b58f6629328c4c825231145de3bc9176a9671dd48fe54b18b0613d4a5793231186232447289330bda16748f854af8b061db42d2859b125552b66d8832b1ac152ae6db87c51ba547fe3db91fea3fb4c5c36688e5118643948fe8cf8a95344dc88e53d78eae4f5aa53c5d90b9152962cb9164a52b05e494a54a38eae457aa50c59719e5527e280892aa86b05e48769435228952761df8e50a93710847ec48d18ba615ec46854598b9a13c4a2c47fb87961b343d987faa453176c35d92288de7138437951d98c5e4762899c639226552662bb846f033d525e3b687f8a92b175c21584c4a92751543865491a01e3eec1418fa6a91f0fa407788130b86171c2758573038545062e9872f22814a2640f9288a7d71df42cb91850f4218ac9f54295856e0a52a46c17702b643d2a45c26115215226915829f2561521e1ce94859046104aa41c04f26e52f6e0bc81ba941f2f6c15c8a0ea90341cc0534ca9820e040473549af8bd226ba627c17b209918863108ca897df39cc0898ecc97d72fac62c8bef0e6e313aa3fc17d02f20faa895c1772255126e2f487fd0935413e32491a5209e10f42c78670a11b19b4335877d211951f606f930ea8f706ac0dd54798eda4e7c31254778446085c7a1547585ca0bec7ae54738daa4902368d3370c56328213cc2790da147de36680c923ee1fcaa38c8c321ca44742aa87f2a8df1df419f546d82fa0cfaa35d0ef239600c40b754698bfa19343b387a2a8cf0f74205546587361022a0bc3e102f24734a0b81c0a8c70f74204546187b21022a0ad4150381517e1eb8410a8bb1ecc1e38d638582358c86a545b813a515aa2cc6cd091e4c34992511b8b2e446a66dc6b11042336a465d0b710cb171c68a45a38bca231c465855910ca168aa2bc26706260992a0ed41d1071016e02d8202a8ab23e43dd8b7091371eb444d87caa8a74fcc472545182f601b4823544f815e02dc00f544d830a06f29fbc4f125ca4fdc472544b8ef22042a1fc80505561bca9bcc29b1fdf193484848dd8a4e14a42de85bf11b93dce316843c886f11c421b41d9899e0762796c6790471365e3268300921f1acc2644301921e081402c857685ff11e4a1f408b8172022c0dd428d85fe4de414689d485ff365c53a42ed8026003403c42e984a21572173c2e905da0bfc18082e71e590bae4e78acd039a29ba174c2eb05d23dcc1788f5c85d30ba41818f6885d73c6c78e82eb1e3d0bfe1768f2905de3cca176c30505fe0bb47f754498026003403b54478e360b1aa22c013001a080c11e81eea88706149fa94418b8e070aa1fc62d0cdd50f62ca8e95003e01b4241543b87c24bcaa1cc0df0a1a501a95fc04b257d50de0bc819f19e650d60959433835206ea922c0ef16d929660bd80d7037528d60cd9245032d1d2e12c874a93870be41708f2e82a704ec0a9420d841a087c7cc41cb839628d44e18a58a85b0034a1651af828606b2856d053215931be637914902ee05ec6d291af169a31bc8a4817b02ee36948d7817d28630d54572542f8b961734591542d81264f82a15c38f27bd50a64b48967078a2572a13c2630fda1ee41254e378a1638daa12d0a303e218bc24354238126092aa10c68904ce07aaa0fc3e11c515076a0981bc9f5307d47d4541b924e23b42d4541982f220743bc9112a82f444c2b09412a82b165ca09c19f0336012c0188090a6ff4dfc0f854118066503e31781f0a81b14ac292816ea4ab131c26692550e12204c414540b9afe0cfa5b2c59102c62d92a04d19b228a02cc09c540782f243b40dd813703524512a02c1a502ea0f140da46ab8f6a205c85b433d8bb21aac19e87e4a2670c648995057a80a09a482b8260a80b00f434481f104ce17fc049829f0495457e2c8915e808716340215403a8063da41798feea8070b7c1708f72a7e7230c87293f2852b07d414a53438ef61ddc30890c92685500636f87b516e12f8687288c30d9a2f843f942498b2e1e820f9c307049a092416c801903e54ffe012809ea7fb013c03d53fba176492a1b4c3f506d22f8a9fcc9c10e1d336e1d08cdaa7ef17842e692389e7b3cf417c8f828a9f1494294876689ab153c26a88d6a7eb1e1440953f389be13742aa91fca74715cc0dd4c318dc64e8a2d1c5a3036920e60bc81c08493003c006824d10720922612cc25186145968b281a919e54fc62e9873711a2152c86b537b839e2a42935d26b063d245e0be904700e6245a942d11126f5199e333866122213b0e41090ea938b1d4c2c78ec287730ee44e24e7b87be4a12625c579189528de2bd8a369ad7049c6b54d478b2a351a428c6ff10a1348e0d48d2281331a3c04c4e6f86620a647378e7b04954bd629292f4a4df164c937492d904224b20c1c17f0305470e40d91c29253178c49448b989de22e28e4c779103a47229f7c4930d213aa63e28ea8a7db))))) (q (q (q (ReplayFast.packedGroup 6 0xf641ee83e1075a27d44fb8ab9157a258c4e68ab30b064a843d985cb125613e428084ff15622ab4557903928a216548d380e5033600c488c49f782ca453a4facaa715720d2c5524999932e0f7455a8a1703a627324cac999132a33624cdcb8908324c7a4cac3dd15520f744cd8abb073e26524cdc827132e0f641ee83e1075a173c3d6899b21a627d418b8165157a2a9c4e6879f15661dd43348579293e2ab24fac3dd07b22a9c1ec83e107ba265c4cd90d30712209c1d68abd0b2e05e40cf87ad21aa24bc49090c50e5a1e7c3349373009606ec55281a31ac5266e50b8b851336074c4fb499b8692074c4fa47cf8f3e1f3c3874997932e0f7450b8b8307ba2a941a4899a9713163c8f64b8387ba2e0c5c2c39b15112e0e4cb83dd142e2e0c1ab899a9477099c51d4b8388260f7455c8827156d2e061ee8ab693370f641ee8aa6932f0f641ee83e1075a266c4cb8b8117062eac5da8bb30f661db42be8c7b17612e0e5c0899713360f741d689990b9615e45c194b506aa2ee25c1c3e107ba2e041aa8bdc97032e041ee896329492e061ec83dd154e0d1c552499b87ba2acc0bc90ed07ba258c48d499987ba2ad20edc1db0c8a23d24cbc17922920f745c4899713362f1c5e884ef179e02d45c2499782f243b41ee91491712265c27683d9280e035c5c08999170613d45584b8387ba2e0a5c0d149132e049c0cb819f006e165c00f8b8102b62ea427a8bad06962e9a5d4cbaf06962ea25c4c4ed02f2037c0dd85c5035213942af841b19e5266e27683dd1712037c4cd9406971326642768179229243b41ec83dd1762266c5e38bd1123613bc09c8bd7179e01bc5e2841306aa2f645c492370d5e3dcc2644bc5904e0d545ec499989da04d41ee817921da037c4cc8ab497871acc389499989da04e40379149132e26645e2891b09f62f4c5e686b3178613224ccc4ed027201bc8a4899909ea2f2448d8bc3a7824a4421e499989da13c427a8bc3121e2f224cbc99709ea26625c0cbcb09ea2f524cac3dd151126364c68353142926361938179253e4d3c3e089951702165c413819f082601bc9cb8b890c0626340f781f51e922e9610e8f98971352941d44b8186aa2a7a4cad32d02f24a7c1938597033e4e5c037934f132a07ac5c049958b2e26548b24b8182f250642cb929f174a2e044ca817922921dd48ef892f124243b448d943722e653d406f8a9b0b9e30e4609915317114d3e5509281a8761e4a8b9d437280d433e41294ee97c34c5c2219280925b24b41e58a8e925b2a34a608a888f272f845508a9b153a24b454f87931516433c1b18a14a19f4d3c8768961219e246c54c50cf92c2144c8c18793151624b454f86af0a5a0d745488825280e1c5ca6d91730e26037c31586470eca182c37b4793954624b454f876d269e144c4b08793104a2a440ea8a15225a460c54c8a890b9625848b291490abe2a4c8fe90cf152d1e4e3b68583269e1abc4b085db29b61f943f5872d0eba0e7454c8a91151e172c1da8d090f6624ac0ea892f1262285482188df229214d43c984551525536e28986af0bb6170c3db84c50e2e1c4c3168b6a925b4d3c4b085db1042536c3a891730f6e24b491b54db92c22a2ca6d94c12a020d7c50a55018efa20842cb90ef239653e4a8091c6a9b72a2c1a38a8ca69f06140bc8a8d142a0d244b08a8b269e0d5c54f534f8aea158c2ed88210ea245cc3ce87b712592f8655095151536258454f8a9d15462a5441094db151652943a88a150b0a2f8454b80df0a1a546ca8e85630ae615d447884e50f3a16c42e1934eaa3b06ec0e085b50b8a171c8c087e9073a0fb2a8dc751104206148ff81bb0f3e16d449654db9546536c50a81790b2e0d1c54694c10efa43bc8e594f92a021e82a6dc58517c2536c54b5519878e2a3aa6dd4db06922a32a6dd47d29b52f8672688e521ca546454694c115122a3c3d98be0aa334354547551787a23942a8ac35515362a345518a950b0653040c2876d0b9a2a2454787b3079651644958a9709f6037c5499513837617148855511926623249184e1581de38528ffc74923fd543e0eb8a90a93352643d1550d82ca150aa85c03f210154261f4883981ba20e2a83c16527ad54160bc81bd037603741f653fb8eea1fe29dac4ef2766017c9da4e6387ce398a938c5710eee47ea6a7c84b27f527ce2bd842109de110c6a749f1a4e227cc27d89f0a55314ac954550388fa147aa80d0b129f94a1e2ed9286a9ff05f4a7ec311068153ee0be819f28be42c2a7cc77b0cba1e92a7bc3d7216107b618a81eca9eb53d47aa82111e8953d6105821d1f2153ce1ee841097030f441e38b80a9e3074c4e554ef87b21042a76c6070f0e53ae16c833ea9d317642c7874f238d539e0e689caa9cb0f8420846678ef2164c33387a49d2751dc74954e38a22132aa70c77928aa4cda82fcf8d1e060a047d74fa58b8e06f245cc42111713c8e2f490a51e2e16fc911430585820e3c7cd82d52206417c3918f231e860c147d254df854e4292a6ec1d51429536e0ea8a90a3db4c7c3a785d9044e47b2936c3e11cf64404905c5c72415449e10090a50f06449a890c1c1037e15d42e3929683ff080485081ff0c12002c24550f9803600740d6926c80cb181c337406180c201925cdc3af21f12e562ec87b522412e465c884f517352e465ca84f11721) (ReplayFast.packedGroup 6 0x2e4639897d0b0625b422184f50b4226143b685a312c61a545b9895d127b05e494f46958b9a173c4b78c531305168e3b687b30b5a1b342cd920c8b4331cc4b685830022007400d80172742354c3b7941f0022007400d80171aa62574a1485a1019652e44b145a182ea110c2f094050b4621842d093228b5b160c3d98df2817325f44ad8975127213e42d6893b01ca05e449e8949239a070449f85b50b8e209465386950b061064008841d003a006c00b896f12ee26144c185cb0eda24ac5c18b61078e25940a68d5328ca35fc1a180b924a9252649d81790bd603944ba83ad13ea0f6406492130b2a25b4a588984927f255c49d493d8036005c40f893e8b5b16b42ca8975091e24ec07285e112b617ac4c489490b6a068c653897d0b0624f44bb8d5f11ce39324c4c93b104a26224a4c94912a70f848e6493d8f661eb44c2943b130516b6635895b12ea24ec24e85190b5a254c49e801b002e05e44c594f301e9262e27981c113ea032478a493f87c249b407a9120927b106449f893d09e2108480e4953904a207c34a852d093a17742be85230a4e25742f58ca303464fdc4be45ad927603944bb859118d6254c412881f194e16b42da894912b5254e4bb893b01ca254c2c8895b131324ec07285eb02f250ec90983d912ad254e4bb8ca70b2225742da85ad253225268798948927724ec4b5895312fd261e39785fa92a7254c6398db292ab36cc4b5495392fa07544a0493b927625fa4a7c75d02d1252e0628b6c929305e49094945876a45024a1c0dd17b524ee4b6897d127625d44b580e51302369c2c08e4d11ca43946848985118648c43628ceb018a004400e801b002e18241a88d52927725ac6d9841912de2584487c513016a243a3fdc527083616444d747cb8a1e1acca4a460987ce510a2fdc7cb1242465a20ac3e7030a07020d6c5791b9903960d68985127603944a0897d0bf62074a724297976a0b94977428187d2092a0d6c41512d60a040d6897f104e25744fa84108503039463241ad8fe203944ba860d0c1209ac36686f7035a25544a185eb0502031414b818517662f1c2c98953129e13d4a2942978d9a0f2c135860f003a182400b82db1296081c3ba87fb126621ec14b8945130e3e7c160837512920e6c7d1498784da0cac7df42978c1a006c135824b052e0cac7da42818c1a006c135824b0c1e00743048017261e0b6c4a5820713120a047da832b1f110a0614082711f2d250e0728c65128506b63f886090c1a09ac37b897501ca06b42fd8c65131517ee0e4895c835b1b341e581ad0bd6004400e818507b22f1c0b5818d1e6d06b61a9896681cb06b449c893b130e506400e860f0bf60c9c16d81ad12ea183400d8609002e25fc413895729e6039410380f50dee03244c486cd13092626785832b1df9261e0d6895b98d62572205c3df08152566a0182f728e924ee20a896a8bf706b42cb84150bf6269c49d899f176607344c349578036005c0bc94f301ea07024a3c54711ad24a640e944a835b10544b581ad0bf725fc3048951128d108e33687a2835b10544b581ad0822209c4bf41ad8832004400e801b002e06b42118bc51ab506b64ab8579075a25d420a896b0bf625643d981ad00ea1dd43d9895b12d906b63ba87f10af214b429185fb0b2e25d40088527003a006c90c819f032e06b42b7816f290e328c2ee8cad131225b44c18443125126264c4895b89ea24aa4acc41512d625644c2852d002200740cb816f103a328418b841292b325d420a896b12ae01d44b6852d12b619644ac495b8022007465889b5104e4cdc3cf84131afe0c5c0b7495989ea017c5d888bb11d216a24abc41512d618244d98827082625444d089570736264a4abc3471339254641385970efa43bca7d94ff224517ee2fd897c928f004400e801b002e354a2fdc5cf0bf524de39b90dc8d2b1ecc3d689b6882b25f420a81cf12b910565e48bd3179225d420a89410f5a17ac2cb81791b721a5447290e5134a43544c246958b9e4c5c34a85a909da25b46118db28d2b17ac5de86948d8f075c4ee46958b9e0e3420c8011003a006c00b898512ee354c86e872d1772108e1a38964882b17ac5e48415136e25645de89a321aa24d447684230bf7172c5e7442392ea4c5c4d6842309da13e44d48c231421108e2d48bce882b2f244ba8419082a4c7c5ea893712b6254c3d983b50af2172c5eb85a9149a24ac472894b0ee61dc48728bb30fee4c942c989570d8e251c4a7882107c6404c210842312a217ec35788f70d2a40625ebc9a912ad2f564ba85eb177a004400e801b002e354c20c931f0022007400d80171ab60ebc2bc85cb1b6626143d98a4d09da13d4611896c97a725045e8c17919c526a64ba84f509da26a460089ac934b1dac3be89a5076a1fd25e7c4190022007400d80171ab64c7c4c14bcd87ce45a25e5c779103644025e4c1d512f92f1e2c7877d1b712f163ab8bb88a7f164429f4bb98b2254325dad2ef05c632125d9c77d0bd606146dc4bb18b02464a5d7c0b3175b01c409c4bab8b6a32025d4c5d922092e9e3568dea8c6318c430848a9915221e25c4c03d062607aa5c2c63927d92e0e2e7941b22a52e060b290bc93eb03945c0499983a627724cbce9d132b043473a48b78886108424793b3116e136a072c0e507ba2aa2072c999132a0f7455a8179132e)) (q (ReplayFast.packedGroup 6 0x3352489c78d0f2215740148259010a0c3448983751b6237c45fbc2730cf608dc43b90772139244e60b8525182a1cb42b3855b0e0a1ac43d08c1b0e5e3062471c7910c46105c31781dd0a52149c6888db71c160c34139867b1bb608dc38d887320e223cc212863d08a62e9c336478d8d3a157404e82668d3b1574189830704b60e6c3c6869d1aca08446d8469d8f1a1a742998d0b11270844681478d8c5e159c2b4864d21620a1446e82a7067d1a7604e85af083e16f4266802904b2149434e8c2706de342c69082b5107d1a7625284ab1b9638ec23e869d0e7b08446be469d8c5e14a4293864d2162184433686d711b90dbe31189130c7d0966292873d1a5e0dbc7aa8f3f0aba504498d825904b60c5418983071b3232bc6d18da91a0e364431188e287ef14a429582d886df1cf469785250a5615a42ad83f700720dbc44983f70d3a1cf46978f4506de364c6c683ff0b5e16fc18c825d0fda36a46d187c50f1a0c347bc8bf718723ce2449c19f02d51a761b78f891e6d0dbe6c98d8d07fe224c3e0869d0e7a34bc1fb8f451b26363429485251086368c3e28a911b5236b40f3836f0ebd224e34e83f71e8a364c6c6873d1a5e16fc2d7889307fe2a440f3878d0fda1fac7bc8f3910a2193446e478d9b1a149c295822b042208a46cf8d5d18e2013c76b8da519ba1e345014a67893a4672449c3f70e7a210c697469d8e7a34bc1fb88431a0e1cf46978f450d3a0c3c6d48893031a36546cc85330b7e14942d787ed1b06299a6cacd8d0a4a08ac1148ed91b3d224e6d483f70e7a34bc6c987c51086368a34ecd071e8a3e4c6c1818d145e521c34e871d86aa28b234ecd071b220fd46c98f4505ba1cf4697831f07ee3e4c1cc88a110b206340a9802d1b1a360c1158525144e229c48088931086368c396813b1b2a17cc16385f10bee1c741b6869d0ba2451a7c9cf451a0e14a429287c124d636b44138d83031a28aa6cacf45063e0fd416e8d931b1a14a4292889d07321f049358dad06df1e6479c415786520dbc0ab81de97ef36442b385691b2a0cfc194836f17ed0fde7aa83f71b1a3cfc1088d5d187210227c4cd8d0e7a34bc2ae8f3899a31e3c54f43f79b1a364c7a2873d1a5e0fdc0f283ff15210fde292852b07ee05ac6684f799b1a08446ae4cd187ee36346c98d0707fe33421fbcd9307ee341c6c68f450e7a34bc29485270a4a15a42ad819d07fe2a44583826703ce08ac1088d9f1aba4c6c3268d99174e14cc3358da90f3236b21fbcd8d1b2632bc7a2873d1a5e17042de85270a560c341ff83f71ee604644ea91450456084404d8d9f1aba0a947f74f738ad2156c0cf4f459e8a3d5663882291b193d1e29285650ab6121c24484b923393d1639e8d2f28223cfe6c68f398456367a79bc73d1a5e00f463881ef0c5e08bc6cf4f338e121af278fc03527893c2e229807c8c5318a4383866c8f23191c3c84d9d8a6612ac5cc47918a52149c31492588f1b03f40818109022232bc6388d9d005e013c13d43f79b2a0fdc2b385691b220cfc1b7832917e51cf610e8d8c895300dca06442988521284254873d0e761eb43c687910b5505660c6853302b13bf63e28aa09db34c6c6384ed7805e149c295808927293ac6689818f19053a6e688818f18fd3a5e685818f18e93a062eb84ca9cfb12ac7154e37894e38c261ac5011869347e2bd913c901315c440484e287d70fac99a83f085070a0c68f8f1d05f63cca6f9c17d06810a0e68f82f305ee3c7a11ac283046937ae81883ea9b9b1e0474d4db38826331ca454c4d961226ee4dd8a2903ae26e2310c72f1899154e013862089ab154c26a4d77811250b2379c2ab0de526a609089a8933720844cd4baf8a222eba4f9c5d113e5357e40f926c99d705f4a5d46d18ef21b42671c06b1c6d06b62e681ac98f714ac63d45b785e216da078c12701e132b624b9472884f188c2134ca380664ff2377c6ef0171210e12e8842938b175c4e24c05980a02e24d5c9ab0171323e9338c8e990b15e49344c81904e49ba63dc5691aed31ce05a93b698a70d9c9e1402b878200aa26fd13709bd30e632694f70509308e3bd864d266d304e0fd8342980305e4985919a97bb00bc92141ed83da531a5ecc59710652f5e1f689f507e52f5601d843f09864b1c9274bd385524cf25e4c271010e09d2379c8050de52f1e5a28a2b03a627825ddcacd1432074c4e744358bae10d2107cbbb041e3d5410a8f78841f083c1048fde97773eb47c882211e892ed65da9033045608a474b4bb58422086410b8ea497672ecc105821104323d5a5d9cbb3043a08947c94bb39e7e08ac7a34a0989e228225b0c00d0036024c24549b79fee0b8c79c49b59cfa0b8c75849b39db20b9476b49ad8b2a01cc0cc49a9823e044c77149a78546423a4d2c1852369268e0fa8abe9343114c228499f933e4db45dd499f94ea284c0ea8a7e933b18048db49938dd6523a4c5c7b5102e203a4c4c597243125d60b7801f02f6246a4b7c17105191fe636683bf0ff125b61df9140926f174c1c889368a9713c42e6854b0aaa17b490d911c92af01d4824494984560894740493f80be19648be493b8b9a123c98694710fe623942a585ec8d2b209ca3340b9817225a2072c5d717e902e60728981017225fa2d0c39b210902e605c85a08b471db42d645a186d6250205cc93b12ea) (q (ReplayFast.packedGroup 6 0x4ffc053822b1a7a045424e8e19061e320c8ce8e2502b2384a09fc0050a5214ac68782db027e0cc41b88d12827f0014687823105ba149410e822b19fe34741878d27027e08d498d8d16800b021416e85290a4a0afc002838906ea08cc18f83ff0322349460b887511460e5411587c11a3a49ac3cc8d28832300141ba808505ba0b2444e8190865b079c92c82668467021416e8233056e0ad49ff88a5072508ce0428233121221dc15d93628323100c1c94005843a00120c6c5290a4e496a002c005057e34e4190818d031f08ac6a4418d831e3562002c52f06f20afc118809d0a52149c2b4855b000a06343218191063e37ec7058639054e194430890b10cfe067474d8a3a832300140c686430a5e0de415f82dd0ace15a42ad83150b6e0cb4328837b067e0a9c858819d05ba14bc3218315065a0afc2b3856906f20dec19f82a7064e040c062809d0852064464d8c670e36009409d82c716be2232214c9bf026608a464f870314850dee024804f29be08a4641432d82060de41bd808503ba14842928c5d1a4a388472f802502761c6c2f8823710e621dc4449071121a41dca2380a3065a12748ce8e33082e188c213853311e6111421445f18cf2394c12d8e61080e41422dbc315000a06342978379010a19f45e98d251c42397c012813b054a16dc19385f08cfb0de467b8ce90ca20a9c39c464384d609c42db86430cfa33dc3288739a16208a4631467d862a0c9c0428bd31a4a397c012813b0be317c4a6c46439c162f4c67345b7a142429467b418d810a0b742db826d1a06009433e818d109a21640a945b7800a14bc1bc82110ace156c6c086431ad235b439687391afa1e443d185b71b111ce630e808504ea21e448086790a4a1ce2002c085182e21dc83b8005042220ec6814739907e1a6435aca671ae100160428c1710ee1b1429783790d6a079c0f287390c9a1cec18a825b0456021460b8879120221dc439867b0a4a00147258e43233a1874853473b810a305c43b90771076344239cc0850462077404e85c10b7a14a429385250a56184446e86a904b64f146888dfb1bfe009409d8417107a011410188e3003d1ad60428c1710ee21cc33d823120de08ac11480050aba31fc6438315027a326a002c08503ba0b7468e8e051c5e009409d83151c961c6c44484170c4620f4479863d000918fe39f8c168b6f101c37d88050fbe20aa297c08505ba14bc164884910760214297821d0a52149c6888cff062a16dc44588751e5a08e41198d210cea09b431a8d030ca218422dbcd270e360b7469682c526ce340c19394df1a250b2626785f3047208cc94685f704da0b1416483270276335435a8d028a5f14bc6928e0b0b6e17e610e8d508b6f009404283151cbe16dc2f8c88d20ee19f2297c0850462149460b88730a5e17c4688821d19fe0c5469382351a2e4c6c31f45f1911221a404281dd05ba009409d85b703be0b24193832b0be217e40f18009008a27b4321cd691b0a0c54695452f810a305c1158873111214bc7028e4b062a190610e8d488a5f16dc250c22b1a39063e29485250c561f749c0413f87fe08a464c8273121104f611a815904b218bc0c7813d03de00f42ad8569033a14946858e9720d904f63c886230052105c04282dd0c5e077429485270a42096c6db8c5b1b9e19ec3f7830d1b620dd438d823910e62224838890d11e60b2431e86430c8204f409f8ba70cd619b43c584530e721cec21287c70f8614bc25047ef8a4a15a42ad819d1a163a5c437418f82b208d404e85af083e16f426685250ad2156c0c7819d1a16372c74b8a60831f056411a945b0c5e15a42ad81ef007a06741b78d0b0a4a14cc0c78a3e86df02742d7841f0b7a13342928c951b3a319a11ac159083e027431785bd0a4a16bc11a84cd04523254255836f03de2e6401e853318cd0dbe64a84ab013a00a41339457060e319c63c853306dd1e3683f80a28d3b1f1463f423582b2096411a863f0f22021416e82291932319c63f8c17061a0ffc43a8c7911460dd41c944a1894216aa31fc3130c5308a463342358e5a14942b4855b029a14cc0ce823504b6063451f42358ab615a40a6819d05ba149418f81db10e2289c29282291d6208441a98c6d06622b820edc22918fd056612c808505ba00cc3c6879103b608d4299802904b202142928629116a109c229863f27fe213442c81588c7f03f415b807910ce2aca314c08510a619f211ac533005208d4a40863e846b14942528dc50e0e2cf20edc78d0f221a74311841704b202140ee8235093a12940ed8dcf1b6e342c6e2867b061a11f46d8862906ea1c6c31e909b0471076e39687ef0066076c1868d1b08fa18a4326889283b70964042809d0b8216f4293852b0ace15a40ed864d009e42c4142801f067e238e152809a83b7305c43988790cf607740ed871b042235920edc8f303b618f46ba847d0c511fbe3c882590ace15a42ad8d251c7a382c18683ff08fa1c1c31490e91be2193482987a106ea0d046c0882306562fca11ac78d0f22157434e80330c4600a420f8259010a027416e85bd0b5e238c60a830d1226131c23e86290c9a029c42688491112133c11a8c171be236041ba87ee982f09cc9ae42359b9e36c46b0867b06ea08d260ac029010a349468582730cf608dc439887720e241dc21280a308a603f408180790096) (ReplayFast.packedGroup 6 0x16f429285af029e078c0ab818f2162013c1378299040a08f4a22906f0c7213340f98e091c1a36746ff41f38a52159c2b481f3067d063e0ab800504b2053c0f1818f045231fc64d824d20de0dbc643418f862a076a0abc00504b2053c0f180270012027416e85bd0b5e08a40c7830f0c7251141378c99192a31e411583ff1922055c9bc82071906318c2668c87053209fc2558aae831f0e240f185bf0a52149c2d787ed046a1844a22826f1932325464d818f0f8a08fc8488abb04fe318a137c5270a5600cc9aa42358b5e16fc1c487ed013a16f4292863b03ce133454c8aa1152a484429987c51c6108ce3e28e4a840f16f429285af233a41ec23884ca83c714a429386850c6a18420a7c2290c9a053c1158c90831f14948378a990a66321a0a7c00504b200cc293852b009e007c049864d029e06361158cf0829f001412c85fd006607bc293852b009e007c11e885d04a21934004855b020608ac723827f139a2adc3888515219a328a013c0270c9a1282013c2dd000a096401380090c5202742e085bf0b7a149c29585670ad216bc01990b1009e007c14d8299047a511440981c31a2641bc31a818f099a2e3c5ad83cd173d009e29485270a4a009c67f8221043e347463393790c9a4c6c66a8d170106040c31381e310d641dc051818f02771a1451e40a7853a42c2004c009000a096434585290a4e029c328829d0c22079c41a40a78012001412c868b0a52149c05386110c5e04f2053c6470279002600282590d160024192814f014e0274134818d0ca22eca004c00504b214a4295813b06420b6c004821104520874695936b18d100262b38569001104ee00282590d16053c5d9800504b21a2c18580a7134e095416e85290a4e194414e86110dea184c31b80130102081c193821d0275063e69084ab1a2d04ee0138cff19ae353469a8d41020604ec25580a3109a214c4448901058e17dc34c40a7800a096434580a706424bfc5d9814f8a52149c92f40a78a5214ac2b38569106a0b6c004c29d05420d0a002c09d0462029c11a818f000a00243818db28013063c002809d0462098454e4005814e053c328818f046a0014118809d0a52149c187832d0011053e04e818f046a0014053823104de0c3c00482670f2204f2004c5670ab6053c37e879100121e8c6938d1d0f1e2e8a0a7c231013a16fc2d787ed029e2a84004870306f6383c3e28e648013156c2b382330f4600245d18e0d0f1e3812137c09d031e08d4053823104c22ecc119c7011539063e00280a7060e09bc0c78405060e08c404e823304ca1e445d94233860e14a429585670ad22a4416d8343080e0e520c7c23302320fec04282bd10fa133c10e82751a9a1e440c7423384660fe2137c005014e09ac138826f088a1944119909119d111161368005060e10a610e8d2a87f3087469e4395843a35620a7cd271a2216fc2d78d210fda099c77e40098b5e021411881dd0b7e14942b3855b07fe2a640a780090fd239943d08aa10e5e2a7a0a7c409152100262928a9912be009404e85c10b7a149c29586f30232360c04d93ff13962854426812f029e00cc422800886f71bf43818e5a846b00140538231013a08d4183837b04ca0b2410e85af013a16f42658d4d1a8a356425386ff1739009e013802519fd0dee0028235060e029c3c882c98456190211ac0a7046a0b243c884a08593346c04e85af046216f4133837b1a4108d604e85af04620b2413385bd09962a5400282dd0a4a08ac1ca830f233a0e6471c8e3f046a38aa1ccc4a51c6d0e560428525072a12942538d4d1c62390c98d821f19290e562928e391c7635142a984ab022a38ac98d8c8a8593029c3c882c9045638e2164c005014e1e44164839384563812164c085004a047404f884f114621344348791013a0b742b3855b05920e4c54e86fb0c36356418787a519a239921c9c7910cfe393c37d864105ba18d435f87c107fe0e62164c7910cfe08c4294852704c2079c3088651027b08ac1088d78800b029c0028231013a14a4293813d05920e4c33f839504c2079c30887910ca204fe09f8de8872b37e437d8a9c8727379c04e85bd0b5e37b4133837b89960fe2164c00505ba343c053813d1bb621c46ef8025010a04649ff884d1092133c1648ded179233946fc84e10e0650fa164c2c90f2237a2164c86905ba0b2430d8d34859319fc29485270c6a1844328813f842a359209ec231027a087469a413d862a37d409f8de3027a064209fc13f02b308a463c413f8a4a4c6c0c840a7800a02140538df102b2343a053c13f014e08446c040a7827e0b2418780850462149460b887720ee08ac1088d031b0a35e401282350d6a029a1b8c2111ad10b26042821d19fe35440acc0250c7d04fe002813f02b234446878307043a33fa0acc005027e0564164837106f60c2c10e8d5486f7087469c4371861e0c1c70642c9800a04fc0ac82310a52149c292822b05920c1c702864d0c5e08d446e86111bfe4674354906e85930094042863f0bf108ce294852b1d8905661188ddb043a34d40c883151bea1934317823511ba378c12d906e827f001409f864d094205640c8c22b1bd104fe002813f05ba21c4012808502b237c46ef8c1710ee41dc9ff8c8d022a339463c82a52161056616e8871004a021411885290a4a14ac16d83311c42305c43b9077043a)))) (q (q (ReplayFast.packedGroup 6 0x17c63dd87bd21fe4b12293c57f2605061e3dd87851d1e359c3288203002a061ca754521850643844ac44d3931a2a321bdc7bb0f7a43dc962432d8d6602d4265430785c63daa12ac00d23e906fe0bc8a592371032e0df825501962b0450e8af912d21eec1838afb11f232c2183c34b27422b5a137c1cd13a5032e12a837b0f76171c2e1826f060e0b5419689530a4e148426980cb07030d8457340cb8b9e177c1c785c30f520b041a58a83169a06941e28381039a22644f18863280a03147118b3501962ae41ef86e11fea377426b88da8a4f106c05c897f12ba1f24635452199621eec47c834715c9134e9ba8b46879307344e8432d837e28ac12a81bf04de28a41bd830714360d2c516881d0582173c4a087bb071e1ea447c91c9142e0f0c196892907c2284c0d28381112a247c3e7432d860e06fc50d825504de0d2c516881d09a50c1e12a81bf07b60c1c7148a2a860f09541ed878502fa0cfc15f83070b2216542af8411103e1ff419685c71a2a0c9c1bd826f071e1ed42e18a81168a2cf45f58b19034a173c5c1889b09da13d41e484e30bf109be12a8acf103e09bc9ce8abe84df09bc1e9c35515a10c1e3dd83db060d09be12a81bf143225943dd8cb111f22b3a12ac26f1586095458693ad04de0f4c29087ff037e431c50f452184de095458687bb0b8e0b5468a840f92de29d21e9c26f15860dec12a8b0d0e622bb41c781bf143e1ed41d287bb0b66103c87083d30a41103e3da826f06f60e940df8a1f15862bb41c78255081e2b0c58687310b2214863b19010881f09bc0df8a1f15862bb43da837b081e0b0456c85bf135e05f43c285e9218e0d041f2805ba176016a207cac315da0e3c1d28ff084ab09bc0df8a1f12d6103c29087790f761ed42f482d527d6149c12a4521881e09bc561837b15da0e3c0df8a1f0f6a0e942f88807218e14822f8c40f04de06fc50f8ac306f62bb41c7896b0f6a0e9412a85218a422b62207c26f037e287c561837b15da1ed41d285c70ffe103c3dd832d05a9103e8638ad92526473453a41bf881e09bc0df818b0b8e267c68a834915b106fe2f8840f037e0d2457141bf837e17c62f883db103a10420dfc40f0c4e0d242f88ae512ce06fc0e989d08c4f0d24309c1c914e1103e56692b50b8e34541a98abe837f1eec8e4886505aa20741f0944b21ee1ef43da85c725c606fc94e840f284645dc1d480b1251517c62f886131599186e0e289de8c2717c41b18b468bf32ccc56f9289156105460a88b068be317c495a88650be22b441ab8abe8be30d8c0c585c706922b9c68a8f9c8aa70724542437b8f6a09bc587837b0aa60f6c1a38ae88aa709bc3da8b0f08221ed41378b0f103e2d3a293c5c70b66163c86087a50c8e248a269c80708210dee3da8ad28593003c03c426f8f6a09bc569826f05922a941bd85530b8e0fa48e6437b84de16dc56642c98f6a0fd41d2826f03c6134c29382c904d6154c3de85c7159a16dc0bc837b0ffe403c0dd94231f7609cc7e845b7839e29ba2a9c26f143209bc297c1d51599149e1d883b717bd134e269826f06ce2b42269c52f07ea171c68a8527100e134c4cf45278b8e149a297c3f50b8e1ffc293cd15065a267a1cac2e31e6909be1ae826f072a171c68a8445868a2b9a1cac26f072a0d9c5a34395839e0d74541426f84de0e443da83f5074a1eec1ca8445133e149c19682d517362b8c0e78a708a4f369c1fa899f04de0e443da83a50f761ffc403825505aa149c0e78ff1058229c2293c39115c614861608ff0888b29cc0e78af6872b09bc1c887b507ea0e942e385bf0bd234541ca8ad715ee075450e91cd0b2e1ffc1f48f17233e2aa21cac7bb0b8e345416a839504de0e443da83f5074a14840ea81d7059211145cd91cd143511162e38d150f7a16fc2f487ff07d23fc41608aa7143611144e845218b8e34541a28ae289a717a45de8254888b165c0bc8f1721da092ca484437a28a0662214c3f5133d0fee0a88a2887f32a3c1d88a8887a716447634399a14644121cac3ad06f71ed41fa83a507f90dbe01e940e865b1eec2cb830782fa431c870819a8593201c3fe8ffe858f3e341478fcc84eb4694228426f8f6a09bc1a28ae884df21943da8a45150909562df85e902fa165c8c2866729c24694a5e423583ae27920f9c38b15f9078e1c68ac082af056c545414f873239f471d413b8ace15a419f40a39a42395c2998e30804f187c041400584220012004c47d0ce500160518027013a16f429285af000a00248ce907b040e132c6bc8473045a31b2004c027000a35f46818025001236046b8861f0956020c47f9077023202a2002c0a3000a0964067c68504a218d483140a3804e10a2041c67709561a62013c009000a0964013814f02ae07cc10e864d01464de42928d5119ae020c47f8d4d0cee033c6a0931b03c5033e11a861f0d31028e29485270275020e0818083004a41dc0678d41014608d624e84a5095635146a687070d0a095485440cf90aa41dc13f81030106149498d862d18d2011c06784d30146351424e843683e7053c1644157829e055c32682c882af053c0ab90b1043a078e1148c68831f2a3455183d314d5055e2b4800504b20a6c2e08299038600242b385bf102602740a7832502ae2a3c5518a6b079a0fe20abc5290a4e08fc3188268829f009c0028259013a) (q (ReplayFast.packedGroup 6 0x2b44158b3f0c4a073449789dd12424f4c5658cd7153120ae4138d12815b31c44128b410f5a173c4bb8ae1015a29f46a08b3f0b061dbc1a58acb19fe05e45a180f3125620ac4ee84f90a022cbc58a924d0b2a469ca28819b0062056c6ad482b92ee46a441594391a71350641383c5110332d454c43c59a362b82056cae111022b841e28c71104a2d044bb8d3d1686317491081cd159624d4a4689dd10c6144ca0280c5015934f657089771232346e1a38aca98e3289c63881c914fa061468d8b430f0a207c8894d1b98e220945a08a27039229f42e78d1b167e1db44cc8c9d87b225dca60947d193a2acc69ccb2f23fa2c5268dcc71144e072453e83d9298931c651389bf86a62b82412c8251a7231c451389bf1a362a6269cc19513ba073453e4d2f87ce05e469781c101be02e269ac5eb177a5292698c5970f4606749c883429a5f0f9c8cd8d1500de171c8e58833216d34b6958922b03812d7605b81e516b9349635981790a26243c05a8d249a5700341254d25a292349409c8135263634a64d38710826306a4098801e9a3720941cf912f28ce346a056c135026e02b48a24cd78736335a692d07b04c9347e28986b3121e4c6c38b4d1da5d204e2678c0750cd92dfe2cb8b7f19e1337e8708340937f434c4c480310b2e53e42f585db1356337ca06816f0352471c533874d137d346e35785db25460e7c3dc87b72312399c6214d138b2e53e44a84b9b9736099266fc6af19bd343e413945e9a0f032c5b84cff903e505a67bcba3176533c61ed8597103a498c4064ceb816e37ba674c90f214631ca66ec4eb0171335e637890f20f631ca668c6110d724d023f9c0b7275115ae2b587f2995f1aa411f826699471de44094c9f815a45fa64ecbaf2335326625c8268992303bc1584c8b83aa2c1a641c3e1101931c60ca899898bb0f340d287b318b931ae0e689dc98d3206c8e1880c98c71b841f4880e98bb0e3c6b14c5b854a424261cc1e31585309e01c940e83e70e440f941e383c62b4a0a8c151143d306e864815497cf13ec5104ba586b20c1a198c0df14d214341988a49826e00bc09a48f18dbe1a8606f850d09ce23c42e293a28663037c00f818314724ada183cc5314920d945f341eb8e3e1e220cad143060e209460c912f032a209460c839f225e07aa0cac41117ba01bc0348193032a503419886a11bb22e944af94fb04091a86208821d06632f747ad822b04223e0461c8f488397072c7b582fb1ff50c1e1cf8825225e0c1c35786a1212e4bac6134307860e209460d870f18320e7c89781eb0822537c5d94307983630641cf8825225e07ac2088a8b17660cc41834c1b98320e7c412912f223e306c0be90ef22a210440cb8d7f18720d0454589230c5649d260dc825225e0e7c60d40658c020192613c9231515306e88f8ba2872b306c16f839498373fc417a8f2e98332dd43e09281266130567dc827f1e0129a620e8a6897d719349d84bdf93820ab25d1cbdf17460a145d2c20b17492f7e7ad822904223a341428f4897bb2e8c7ad82291d192e8e111821d1d552e8620d841d09c602e2269c4d3266126c64d8812e973f174468f4b9793821c4a5c9c7130c8e1c5a3a3c5d90f6e1d1c3f44b9197222e845cb84fb172529a620d8a690171270637180b913812e762f092ca973704cc4d387129733170c98e9190971f09dc7c34b75904a315a5afc525294d0b463c082d1003d2d6e5138a7d03922cea168c2d10e55296652c8a8694d31434272433986720cc4395936094cf165ca7c90c926860922532c195281a3272530c015001605ba52cc1c91461293e915848a949b51f405c919a948b00dc01c829683d707ac5c4938c948744543d0408b805e2f740454a3f812e06ea51ec491263915162ec8544947728ec79382e31f6d28ee17e82e51e49270e30090e0860f270c1838f2093d71df41a149bf8926480a4d2d1a50cdd257e85d91a51765254e00692f692530b9469a49239e7a0bec17e8f2092270f2c1e68a6c921b165c89149098246042476848e38c5e19aa45ac81d1a622032451c64d2162228a452c3db19d5228e0be91cb208e19c244cc785030a0d0c449d4c317a60702446c165032d21c685d90b090df171c2da92aa90d744cca08879e90d3176c9324865807a438430081f0909f3db442782fb05f23ff41888f30909f3db41708fec830f061c8d54845a56206140e089a529da4242406c7790196203241fc5110d76132241ec6bb0bb64f3241dc22304523d5a41ac179282a4732190c5910641102e1cd840a86430c7c190839b03d920ae289817913ea4ac485f94088fff1acc48780b50a2631cc133907b01323a02098c5c50b6a02cc28380df098e00d409847ef8e5e06b23e7c3bb14991f266a783408f8f187ca6786b48de72b441c58afa83970b841728f82838b072c37987c703a607145ba47c78396074437947c386ce2b9a3dec36706ca0d34527473f83ae272a39dc73b1f820b847ac473b85f60b947a747398bb24aba398c5930ef2206c8dd46f3839627540ea81c713d51386151804b09c204ac33e46bf861e389a35ac61f0052109233ec09301e919ce5818b2503aa288a333c7410e55190e2ed84ca8c83163c21e463f8b1e15da318c5d7237918a605c86f1257a1bb22bfd2dd1d6d11ee532847b0af215fc5344627853604ba2fcd2d102d9) (ReplayFast.packedGroup 6 0x1322796c35516cd2d6686a8b8d0c4a2d62606cc09181a1cbc6074f2784263d22792d39b00b53c8661194bc98271e1c6094efd87a2488276cd1b529da080a76ac50d1c5a04d2763c0b525ad25be0d7896e9d8b0f644224eb1806204ba610c7ab0f5a308271dc3cb1be1385e2848e3b1c2d352e36684f30192352a74bc3e302f243c45b28d2c98330f642f58c18994f164465394129cbb39dc70b47598eb2456a534c0cb26bd1bbe05c80df14d21bba68fc15b059646b2682c6b3231530ce05f85d725e92e962eb915e97374e1409b44e78d66347c05a8b9a891b1234273493b89e224ea507c81b1cb919165078c3284f3191413c4ba1974234125c4cd95230507ce1fa8ba483c707cc0f146158c2a0a2a44cc3e7113120fe05a883e83db2e240f64e818ba643ea6cac41b1b29219618688648d6b12ac35a46678eee199a3b0c30f0ec11b4640e86d0960f02b458344358b2210d273ec03b29ad32b62848cac9cf3489436986d9280202e48644e678c0e51a2730c5fd209d32162e58c849cbf1dec9384e5d9742524a729c56f2255391e3c38e3a9c7b42f418b853c9c7715c43c091fa9c73040c73c4e3782f227da2f8c3e90be1389613482610d46092a3fcc6cd2a221fe22f0ce250bc134b60be83e31a5938ce357850f1c525252715c5e70f0e4e92714c495217a10ac287815d2879386e2478e1a886f05e487684369b2b180c3078d94901f0fa437080dd101d2e5640b8b948e73106c20e8cdc8dcf1ed42ec873922b6441a2f8c5f10dcd37e66fc8b6c9c4b15443fa4e2381964f8a6fdc5970eae0594a838bc5032e35fc6fd47538b1e1d4c331879c9c43163c3a993e8865b144c1964e1b89de47aa2a1c7570b1e4f5c90785429c33149482d90829c2745149e7443582c610d237bc29d0ded35760bc877d07c635741a14d999b3241a244dc2e31135346e3668d1a9c171b7c5b84dfb94661e8a6fcc15d02c648aa5bbcb77066137c63669511264937be366854b2939377e5de891a9bbb05740a54dd989ca02e26e4c58f0e9e45ea6d9c77d218536b629e866c916f15ec27788b69b5302e496145e18bc248e26d1d43306610dde2da85c706ed367e36286a09b3b44549a244e7818a139a6cccd4f01de40aa6cac9c1083a49e405c4d5182f217ac926847b1aa2007a6c9c5af0b7a13326c8c6cd28a53636334859306fd1f260bc85eb0b2e33cc3e481a91cb936263be946c9b03016c1a04d6d8bb648f26b3c0b524512e1e0d48b869ac705e41f1833f06860b2c6aec1f9299135660b08d589ab705ec034819e9ab30e840f283249aa31b1c6274d4da8f6007a02dc05b0aed1f260bc85970efa34d4877946b235214ac0a287c8970f0f8ca2648558f422e1c3d240cd90aa03326a4c66d176528365068538912705f41f3889316f9351636f91629a831ae49a64b7d8f0a0f9c5be4d3d87d2204495880b9149d20461f4899301de15d40e040f3902203cc4094d399e0644347d742c7858e3c0a407c811101e15d4a204a3f8dea269c51f4d1b81920a52680c263184e099a640c01502ee492a635c26324fe099a4adcc6b123230144ad4c6b97a22462634c81b07ce398c63486df017130762358d4e92ef07d47cc49518dd602e487f4825a222488a363c5c1037516b635d91708b0f037c60e447ba49a03ac00f43c5893a4b72079c7b5106502b60568b2301e6161c53e847b15ea25dc41a83d90d8e2774a0c8b4315c21dd43d98b3d167613fc2e689f5075a39444958b2f0b022c5464083c481e7161c53e8af5015a2c8c59f8b3d0b5a2d04a1d90cf032a2cec5a180f3254227742e685831bc116b659e8b3f08f6161c53e8af512ee02b459185d50f5a2094570876f1676160c67f8b4301e624ac27f84fb0b5a2772412c0ad1646175459f847b0b0e29f457a897707b2245c59d8b1509f64c5454c88e7124210248aa839b1595161e2c38b3b167a06546354497892e1a422c3cd0115ea2cf42c3882708f6165ca7c895115c22d0469e8b4318ba20922c3cb3f15ea161c689c35515c1161e5a087ad08f62cf40568b230baa4e849d58b43162a0f343b685871b7a2cea680c9dd039a2cea640c5091901338e018909900f1335e96d82629907491c09b4c19977a20d25b7c50d1c351e9e03787a695670e6ca3049bf8ef24c645b749998eea545a28dcdc90a3511ee51389bf16b611ec1ec94c51679220640e8c828b43032c76a447b967611ec59e8a27168230644cc447b944e2cfc66b8af50f5a2cfc513897711022cec0568b230baa11ec2d08ae103921dbc53e8b3d103e03cc5a181d312562a644ee84ed09f613c458a8b2f01be338c69193828b432cfc51385a1103e07245a18a7d0eda26640568b2328fa53045978ab3079639422d0c7c10b422a62440ca27167e220466bc36315952e664fa8834844f141494382271731137e36680c909bd0dee1bd8d00993b0f5ca3740ad893a02b459d4c8b903a104a638cf35072a0bf48349010815b2c8c57a80ad1679209654c8cb515951b1e5708977294a346a2d6d1a9162902b62d68a27015a2c1c0e78a7d0d8e349454c45ad991602b64bb8c7119ae29f40568cff168502b60568cd714fa0f646388977104a2d0441a8b3f122e2c542c085cf0eda32744ee85010bda16b44748ab3117638548ba8b2e99af02b466b93a11685335e4128b4118e2))) (q (ReplayFast.packedGroup 6 0x16fc40546158196488a2f8c1cd150115fe0028cba89c32c0c5808b0513e62c1a23fca1f13aa074c58442e980f201f42cb8c4e84f338346ff85331a2109ce11582291d6908de08f899483df305413982711e2102a64f082b7156d029e20d8cdc813f114c21d408393c22adc15c8b0a80473f447cb809f004607bc8048083140a3f442ae825d12223bc4229847901524012052c647014d008e0f790091fa2403c0418023093a027c11b8fbb10863bc408e8085014a305a11bc1ef201e027c11b87150106094454e423783de40240418a051fa2008c24e82e90aba3eec12e867b1de208dc08e8085014b029443b41ef8106027c31a8a05004612f477884b7200a3f4424e8279201e1bf433f827b201618640f78fbb010a18542298f570066013c32890b100f20a9c283862883df281404f80830c6a00cc0f742798106027c31a8a050066008c25e8ef1096e40140148fd1093a09e47dd81ef84a207ba13cc08517ed029683b80a4810709e404144198c72270213cc09f140a008c317855d04f2099c23f864704f61a2c264841926360bfc30887430b1e290a23fc279013e2814a08862f0066008c7078e1108fe1c4c264931b08f219b43388e61260e4f5a23fcfd1140a027c31780330046138423f451980963ed2270c47d009e193403c85130cd909e6502809f0aba18bc0198fd10046383c70880b504f211fe1088fa684f711f45044279809e087c3268285216201e403b846f08fe05f42bb908d0f022e5a10fc04f04f5008e0118083a01608ac7e84023813e3f44011808305d215745198fbb04ba4014778821f201221342298f931f3d087e041809f0046157412e8ef114664014014827908fa03f428c409f9f723f42011ceb71fa2281c04f90091fa2008c75b821f09c23bc42f8868520de4012011ceb7043e1384778809f201217c47e881150046020c31a82510afe1a147dd8849200a02142678419233a305c80786f90c8e4c843a390288be341f480284a508ae2c4a04fceb71fa2138477881150046087c3618a071de2020c31a8fd11e6e1c1c3608fbb010a027c4249077099e220c11b8c170cea403c32389e112fe142c37886ed04d617c415e8853839e2a02361ceb71fa2138477881150046087c28c8a068aff094404f80851f7514667788fd101061c1c3608fbb010a027c42484cf182e244480744e1843e210c041421f843e3ada047c47120f9020e0478ef1201a3cdc7e880832012129c7c48a950e261c5c5c9826709c228cc802861f0d8613d459086e3155e42c44d38fa704ee3c4a270c08f1de240347e8808320123e2438985191d6e04cc5e982131f4d020e28c808f1de240347e8857f1d6e04ac78988a926524014014861f09c2323442989010106403c7cb8a098e023eb2454c57f1d6e023c778900d1fa23dd41348a950956401451988a88aff08a47e8421f9fa2087c7ba45199fa2023c778900d0a3240242bf84a713b114665048eb71fa2023c778900d0a3209a4994900509c23ebc28f451994123adc0478ef1201a3f444e58a95020612ac7c38f13200a147c28c8a3325b128260478ef1201a3f4408a8f7913b2272c80484ab1eda40142388a07845a402a05ec4a31625023e8068fd1140a4b74789808f01fa02f47ba80c11f762f2413884cf10fa331c15e40bd843a3f42047ca0525ba3c4c0178fd1201a3cdc05f80bb011a023c7dd826304e202f4804857f13b227344f084f12302276a502cfd104523ada454c221201509e63839502817b00bc09680bd1f763e5c33c812d08fa09ec28f85191ad6013c38084d11e263e9c8078bc9115209e213dc02f025a09ea4c8ca0511ff13fc61a48b39412281a426cfd11de24024054c4a5023a00a436180a90bde1864424900b099e0ba411b8fba89c3114c7c3861f0d6a3efc45986c30c2a040c47f9009010a3c4c2708fba8d8700a408e84a524a602a230ac02929021092270c47d09c2402c30a900e8d0b114c75b81151f7e403431a8029083e402424284a5015221344249071099e10942f78623202208dc7dd86850d820944361865f13224d1c97c4237810a4c9c11b8fa704d609c432690911e253efe01484ab0d6a41cc05440a1822e12940504fb5825601e27c9c0291f263ed4426884920e2133c7df900b0c3211542124fbf8df20ba48078fbb010a305a7dcc21d1ee93e7e0428029023a3ed47cf88492016133c7d68c17201d3ed608e8f9301513ebe806861f1fa200a428c8faf1e26323442989010106403c38086db0dc6402c8588f569f5f00cc02580789f5b191c8d14a05940a281a7cfc455094a18640504f978456402a7c9c4a7094a4034a6590049f13129c5934f6d813a403413484ab1ed93e1e25384ab201211cc8024f79894e045c4ec4f6da0fa40127b5c4530a313d668a089dc9eaf08547d34f558eaa41aa7a7c02f20010eee7a78d4315fe0eec56b4f4f95da2c441e38ad88193032458243b79e9e0edc55483af154d3d3e5768aab07862b6279ccf391e933d241d883bf15fd3d2655483b515790ede1d883b715ad3d16514834915993cfe0b88b0c8aff047408881230afd3cf62108aee81871a1404c80c304950ece85a85c885230ecc1484f3995562bb41e58b109e6f104c6638b089e632c343978b069e5f17549ed457f9e2615fc778468d8d1a1efa4c3c76d0f56261a3a5d06f0e96) (q (ReplayFast.packedGroup 6 0x261a021c39b00864cc20b3c8271b65010e1cd801115460e6c0218061a9e22852021c31507360184269839b0b9e0e241ec94c1149a43c40f680ad02ce010c54f874b0b462a223a5d0f30b8a0f648788a4d28fa13b45c88ff5273107b654f8e07142901862f5839b104e53bca79901d0e9602b429287570b1e1e7c0f68f170cd2018403e820b84163a623a5c579104e0e6c3d685cf07122eb4546877521aa24ac49784ed124243149ed872d0d261e7c33485b900c227c403e8e990e96082e1058e8ca03b0e6c269501999ee09f45ee50138dde52922b6d0d523e62b9a2aec56d202615741428cf6a0274cdc3cf83171afd15b62cb921d0ada065a808c17d02b60b2ca05500d82fa487470f8196975b0f1c1e58aa690c30aac38845ab8a2a2eb218ac315168915666238b4689af05d429181a50af6110c2ac85ab10c2135ca0250038b6a455a41ad29501de02e441a4315862a2d3a7fed4a504693fee276892a9fef28ac0ea8b0a9feb0f640598a4c9fe30f643d38a4c9c0f1eac7034fed905253ba7c4c01116210c5618a8af89e53075450d4d3183ae279a5e8c1d514610c56008831516a2073c7678a8112fe2f447f68b4c97a3073c54083b50712450471b8b3c9783073c543498f879e2a0248cc613143510a64c794a513dd103e008838914b62f0452b4315953a0e6c5854011862a0044207842912fa24645bfc365145110a60088b44881f00442078b46861705f46c4830b1a6100465bf87790852165c008831517a2214a214cbd108520c525e8cb7f062a3ca47c48bd11fdb075ca5289e09f131de440d90d3062e0922794c899062a07541a68a1a9e3b075450e4ecf83aa28aa5bfc315081e2dfc5d1c1d713c52dfe18a840f16a62a7c5bf8f290b9e46a471b8b1b167e16045d188e511ce23a446188bf11762d3469288f116522cd421093b4974716042f684fb169a34945944b7f862a103c0ea8a2c946b2a140e689e4862b3b3c51a8f1d19420c5440e8b7f174632c251acb0b1d9e3e242cb87790023206c12490eb062e004451a8c051231004600889189d9f3b3c4cf8fb991323e7a7dac5250b1e016a7d7c7570b1e1e727cfca1f06a62b627cbc7571f27163c84a4f89881e2c327c3ca1303a627227bcc39b1535154e2a98a2e9edf269c13244e78a26139a207c367081d3db67269317144614f45104f3791260d4456b440f8f163c74207878b1e3a0d5479b4f578a022c0279bc89915b12f0e2898bc29e5f073c5424f29839e2a0a149c10f05253c761cd8a9f153a4e84789c35515193c06a738a6a974b1cb43978ba484df29cc1378af69ddf05340b28cbd01592e965d280ac9d9f0e6c54d8a15153a0724a0f8a6a9d9b074c54d458781be161c2b981c08f870d343e14ead98be001463a48b98af622e2738c14d1ea6054271cce391ce13a4e3d587b315f930760be8c1d06813a163be8df29ceb069457644e7874e243c83d84e687730ee40154a5f8ba6297a734d3550c5139763d983829c77056c0a54be3a5862e6a523ca4717c532a60c588ab06a62fea5ffcb5515f60f345414bef8f6638ea5b3cb6719522fba5b3c11f021a046473440f78f664852015c02b01ee2ffa015c02b16cd37466e88e5c9783294c71e8a50949f4ac45274b6797822d9a736c3e901ba3834058848a9c4f2b3c1b18a2a9c3f0c2419f4e11925e24847974e0d81ba04ba45cc5d1117126a64d48ea3023639aa4a2ca27128a287252fc5d5164528362e98a0c94bb044408e8e68822f045c7664a5794be29748a08a569bb3174c9594aad92da2ab269ccab916aa1b3459a496d963e2c6c58e896d1629261e2be89869a57114c337425184a241ba05fd029017d33764598a0a8c2f013c917415f82be185a65fd00304423dba2afc55f0ae24c62646c127257d30de61b8c3b188213bc6244c5387da122a61ac14705a51a7e4dd869f143d265e8c8872b205120264cb88091869313620d841d1bb1265e4cb8ece986b3c0c0828fc8932f3b840888eee901304740818f0c8ddb20244cb8fc90dda3aca4cbc117023a3a72404cee10dda39b234fc1d318991a6e33480788aff15fc6db444d89c62024226925c817f1a9405f45ef8ca20a7485c41ef83de34e2139c2731f9608bc74e42378d3617bc34f4107932e08dc0838f028a3f114c28f4c15809a4132136c26d20bd2fde0198e268227044c76781071cd91466019827b08fa147403c85191c3d2e5e851875d23392e3e2c7859320f514c62d9853096d716cc9034b698376267a589c197133d0de62da923286530ca41bc8bf2948712cc75640a78c1e10744a880a6940f3a4ca3b820b1d0907162f581c4940b2814503820b1ee1282617c8f5d05c63c7217cc2e105f23ca2503d3051409088e1118f71045e3a12111c223044a3ad20f9cc5303e60d7c52d41138202044c73a463f8a4a18fa502cfa1044a3d0a4f9c7b716d22daa4cacabb03ea2ba2488c1d5145d22a60ea8b169107389c6958c6a90db1a2c65f8dd10495213655b82b5161518c683e863120f5212642482b526ad212655582b713a9202e7988b0e8e8f191c32787a48dfb18bc84346f7a1fa49fa378c5eb297d06e68f181c281f7024c0dc80fa84db1bc4780826d1df51bc61388b8e8ddb048c08a8eee8d87269c345809929a91b0634586510ded1a16019886c8c5339dc1a046198ace) (ReplayFast.packedGroup 6 0x2d2400881ed00862d5a0f6c1ed00863cbc0f6804306122aec1768b53046a010ca60835515d10bb60f6804313063ff4176430983da010c1fa83a713060bb418a801107120c244f28463235238dc692943916a625b45958b370eda1fe2184c1d703d90bb60f68043122107b60218aa107362c3c021c1ed00860c4c2ac41ed808607b426b81ed074e010c4be830b09a61df42cb8315291a43bc8e58161062e0c24734890d212a4714176870b17c50dfe0bc948d1a990c2e0f6837f06160a321bfc1ed09a6165c0218315002225f41bf83ed09cf05e4a0e437fa1de472c18b830906fd0c2e269801103da010c80983f10616135e571834d16110c2e0be877d1c3e0c2a0f6c4d303da0c52269c31300862dfc584431380863de20bac3cd0f56174c0ba87750a46178c26b858a8117073c53540438626010c045847b839e29ca207d0cb14e90c8653981c914390c4e189808b0086075c4e94313862646a404583f51c6e010c18a8af5074e25a45778d25294a2bc43f78afa8627022c0218f1c8117010c576839b151e010e008831306422f040458e3706420c4c0088d310022010c207831301160c548d4882d16aa2d0c58f84e70fde2cb2207c3130022103c5e08320881f022c2cb831300220c844c291651a610c86190831388f60c4c207808b09a6073c53883511505134e1c481cf076a2a0c8a0919514f911ee1898043051a0c4c23d840f039e0d34538447b81164c24189840f039e010c18a83a714fa4c243be817d0b2e43d40cf9149029a4f9c53b91e5121e29e2189c08b08f60c4c0bc840f076a0e240eb89f71eb2278a23dc3130116103c0218315002246a42698e37105a0ed43d685cf071211ec2738943034617145b78543167e2b845918b150b0613ec3e745438a4615e48a08b2927ee2cd2269c08b23520c4c2078043062a0044a60919508f71bbc41683b50f5a173c1c484e7155a160423d876d228224ac27d8b2288f72ae4594943917de2cd2231c1791a6a523487a816108c50c4e021808b074e165c0bc840f0f5a173c18a838903ae37eca4690f5243205340b0831706120c4c1bf8463127227744e8857921aa1f3c49784ed2086248429b93db083e128c34989d9099202bca1e801f13ae012c027805109ea06ec67b89db0b8a473a231c597243205e48768069069a354a207c08b0086173c18a8a9112d6103c53a83cd034a25bc1468b0d1bf65234583857908c62b643ba90d502ea2dcc49a84ed10c649ec5cd4463960e165c0be877d21de472c8a4814d27ce2c048f2890f1605103e021808b0f5a00441c4840f161a118c4ea847b161a160c3b687ad0b9e0e2456c83bb21aa24ac497850109fe24845808b03218a38f4798447b8b06173c8ca8b071bb232f4493814d11da43342f685951ead118e0088043105a022c18a91a91c6e2c042738b071e6206b4581440f8116010c3d685cf12d652944ea859702f20c540088dfb291a486487a8b0702c20c5c184857906fe2b641dd87751256140427c84ff16022c14581847b20710dfe0bc8d350efa4714a4183408117010c4cf808b00222f44045832180863e22045c08b1376010c23f808b80860dfc0458315081e0ed43d685cf071207544a08a2d0eda160c4a28d0921ae24ac49a872d09da23b41908f6d144228942a180df2216060c51c440f80860dfc207842986d62c32207c04306fe296c20783551495103e1bf804314b6160c3b6894d062a022c008882d0b9e0e240c294c114820f2c2d1927714ae13b44978935124223b49ed86930e2e2e4c214840f14a239343328e1714a90dfe1bf89bb06fe010c23f437f862a022c02187ad0b9e00441c4837f09a6075450d894121aa24bc49a892111da4f6c34983211442145433487110d8a150c8cd83ed10c2118c7638a25127619ca2a1c0b10b550c862e783212629134e1bf80431f3d0dfe18a808b0006010c3d685cf002206143be94c109a6150c7a481d5142e289c2bc837f1442157447290e50fee4c9436286a11449157619085a886ff0e243348593191e471448f89270e5a439446a8535264a107c1bf8a248643075498b84fb064228922a1c7ad0b9e287c2c28aab1e722c1c2ae8b010a86239487287f7264a1b143508b048a87150c2d4455d871219a42c98c8f238a247c493872d21ca235429a9325083e0dfc5824543a62e13ec5828321864219ca269c77d0a4a3e5c6d9858f0eae3884334870b1b0238641848543027110a698b84fb14aa294c190c0df1d8d022e1d3804387360c54008804301162a8c1cd87ad0b9e0e2421481ed153e160c777819709a62d644978935124223b48628dd90bda1cb45d280ad13e227dc5dc945108f205dc837832105b6181c1028bb289a71eb47779195219a02b42ca8dd91526247c49390e511da18942d4850113d110a61cd87ad0b9e0e243d381ed153e1db42c18eef24762a4c32d85fb130e1cb45d280ad064246544fb8bb902ee405a0f6c39b104e20ac2ae408b80860e6c18a801115460e6c2e7838903da10a40458a9f1c6e02b40bc87ad1dde37640cd891f124e165487288ed21aa16a44f785011715022e214817907361eb41c483d921e6403487885c501162a7c71b80ad02f23bbc3978dd90336249c2ca88ed190a27c42d444298736209c60c855c83db38dc056839b071203f48d48ff1131a10a45c58b8d0cb6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27845a88acf244252346fd8745126624d405682db10f623b47c585a906ea0a4a431c96317310a56063859724ae22d440e83df1e460a540088a6519ed15365728347159d0a5664580c7852a031c2a683d916ed1536063829502fa2d1c4f18981039a2a0c87890f30382245c6538b1b008602b4280826f97222b42063c29502fa031c44c83d921e243cc7f692b10382329c02180ad0ec6102442283891b2a48ac20e8c9d1932172c2be87ad0e5e28d46ec8cbd124e053447688d5032e16a429a802f024a046c6c540c7852a32144b383ad07b609bc1eb817d190229fc4ef8b4b156a06948f080c7126a218c0da854d06c22b348ca80ad20c231c40a6865b0336165458b4c8187ae0f6c1d6817d0b9e32a40e68a6d150e168c8f984ff09f214044978a8114f229ec53b89210d6632042ca8cad20724f4c0cd942328ae29ba654c58307b60eb40be89e7146a4654056906118e2053432d819b0b2a275a64cc361159932161768c98946b0d844e74967946a2d2242ecb6f168910761b08ac0852b321414a8ad715c62b9c538841d13ea51941b08abe883b05e42f58ae90b9e2b9c2c189d112ce2174273819b075a0f840a692a115d637842d1906115ba14040568ae5083a2b6a42ec5cf12ce165456d85010b462bac67f8ae4852b32141aa8a83168e278c14a83dd05da32a214acafb157221741f082951c6e32a61a38ad0852b2d5486a893310f60e8459a893511da0f0c05685a909fe043c2808b29052a4f5458d485d95f6217455c4c9d86c22b4a42ec3c310b93216642890b039a0d544e84c9986c20baa1ccca650731323e5308196990b278c0e68b4699035144873903898e31db4397939f23c130ce7e183751f65149e3d685268c272f047ce834b0c2530b6515834915c9149e1c7852697cb394456f80df030627c25efc011001a07940588e24954f2aa455383cb15d5217615b81f51f1e217485290a11f623f541448f0495532aa41e183d115fd2aa655483c715792f0e571835314512f065718acd06962d1a5c8cb5317062bea12ec5c50b6a131c12e84c4841b4ad450c420b84162e441068f26975b07345a24ba5840216e478b85fd0ef6153c3ce4b919d5608347ad4b8d896e32625c5c3d11f512e0651681d313c52dde5a389e3039a2a0a1e4c3c914e12dbe54081cd13c1242e1aa8ae28c372dbc485861b14510f261e48ae296df3e1c53f46c18e061b04995936881e303c40968c4d1b49029e05c80e1014d23f626288fd098d2d661ed80cb16b24fd25aec0d3015608f46b94b59914a1e142f4817d2756353c375805a8f8f17fc30287c6962b02d4359890f17863b1c8518f6e95c3207c2d044238b1e1df40be8d8922a2051418894ed0845257e9cd8f2512be3522556c26904ce079c85742c9802a0b22406c3df101927060088cd08c072e9c00881e703ca270430882b3047e2f7c13381f92275029e30180a694cf05840cb803300620c92532d13317ee065a1d3c5971ab605f4a35877d21de0064007801d028a327431483a70405295e008816103ca419c192802f21fa08fc1304855902a1ed429e8854883b2e0420e47cb89f64c522a1c4810ae2471229ec597086739e48bc441d8b2a150c28785d7085614f420e84c708661f2c6194a558efa3b0a529d0bf26b60702528c01119d5260e4c18436949b0e944198022948f05e487694c11a3e1bbc9a54a4189f230b203fc5eb1b720c5ca6481c30b8201fa51cccd704d121563bc859723521e94868885493e3037ca89452382f243b42f58523177a1f224f7c86b19ed27a61ee8a4e935700cc9bf498d801600542ae498b8bd642843638f16930f44cc851803d25e1260e0bc85eb035246b40dd82d501be181c39384d692eb0ea420947458a521ddc17485970e8a1ddca4c496d82f20f640e090f31fe242d4976493d87b224f47f88844929b06141ec85250bd6163c3be946f25060d0c8608d991f691b6e36d86d51835203640e880c928b14344a2857302fe2dda4a2c0df21da368a4a0c3d912730ea420449158b6a445a488c0110bfe079c3568c429147004437d934113811fce0088cd88f8f44449fa868b0cfe098a21ac3671e59028622b80a0883b107421a45439356150a113c22721c51d2e008911a830731340c1469f989a4b32333c36519510da61b48a4685f303f434f42f385e60be207dc05301f5183e00887f28bf7049c7a745d3802224522d5c01121150c8e0088322863f004418f432580220c9218ec01106390c6e008831a875300441d443ab80220eaa1d1c01107450e9600883a48b171edc333458580222f922aec97502d1156616e8c7086730ce42dc430585ba0c1218ac31521090ace39c82b2886b10d47144543886a38ca291c17d1bbd089e4d5822689af14ac64044d380622992231c82114cd0fae45185b8830f0f6c0c343a78ef6399a1d0c3d11a350b4630782d0873b00445ae439b89561f1a18bc0ef017248aa189cc4d1492466a184c3dd05db00442044043a8c200460088043277504c62488507256e45640d5813083db0f2c72e404380220e8402181cf14d6004402181d706120bb435583a103da0c2e1a88a8c83db00440f6804303ae0bb45bc83a1153d0c2600883a115390bb600883a1139600441d087c10f2508d640b87b507d6262a0f6c01107425374021c011073a0e8454840118086) (ReplayFast.packedGroup 6 0x4400b8ace82930524001801101520f64a608844802f263c0a48003002202a49d5801721de0e9c06384071b12270c21140c78efa05f479094fd1219005e00b8af9036620a420883ad018d06ce00b8b508293000c008854c818f220c5a6401b85260bac6118cf6802f2d3c00180110152005c1ed801b24124ac4a60947d1a19006e5a28149131d005e0a480030022032c00b881d0ef24a5c00d886a814f1cb439b840a8037083448c83491455005e0a480030022032c054801707be006c94f881101ba15d469e80a70626204c73686e900e209f406385168037000c008801b0c263e741a58a1a8037000c0088ace802f05240d983e103fe031c1f080a903fe000c00880cb070e0fac5da801b006601ec00b919a80374ac403580711356006c8cd43eb8dfa238c3248812870f02a45d9921f215a4b8c00680b122da0992063c3e10152161c05c92e3175e19c40638bb484df33dc9cb8bdc8367000c0a480111456184c2f88a6e8293000c00880cb0152052440e880d2446165c3688ca11962356c3a38cf1032e067c2b981770a7642241498de510da120c4df850b04ca02e46d241498006004406585e901520e1c1ed85a116f622949fa83f70ca22d644b68591036602c405a80ab0bba43e413781f90936052400f426f802219449b490b1191d06ce001801101520e1c5bd83f716b216443b180ad01960f6c9fa88a50ca225b4637838907d60aa409a84ed04de2d1c33880110ec62fa453f8daf036509be33885a911ce24841378daf1bb21cbc3d681b314e50fae05483dd8ca22f4c858812e870f000c00888fe82eb175ca684003800610241f083d9082620a40ba8315015210241ee83e10dde26241c394a125ba348a0bac0a9000610241f083d9082620a405a838702ea2f0a1c3c0a908120f741f086ef21a65284a5290571a4505d60548003082610241f0882907ba1bbc1ec8175062a434c0ae94a082eb000c20483e1082620a41ec80ad02ea0c56515835315c905d6054800308120f841ee86ef0826434ca52814d122d000e0018af2803b003c00e81450c51000e0ba8315000614b40b2815d02c60fac054889f0b2e356c209881d070e1ce40558da51aa62f3c4c2896912ba31744b247398152102439c812e87d705d4001815d02ca149418a85970152356c209881d08120fcc3be817d247e4eac0789057026a0fac2eb89c5130e257a1f5c5170bce360487088651cb1000e5a28835062a05d44b18e9307d6000c5a743eb815220d43d38315291a10241d68413103a227c4b380ac870f03846d4400381521e9ca468003015a165c6ad8409075a104c40e83f30efa05f491f8bbd2756017c078801f070e13b45cd929b1c5a21946c08095186e16bc916438780062ef40be877d0b2e15e42e58d5b029a16a449588e511ce23a42aa8895208622ec625872d0f4619641f5846106822bbc53b830d070d258e18a8413103a2d4241ac0ad02ea05340548315082620741d38917106a2d2248bc81d16a23a4c48b8af928562b3a0bacaf302ea0c546fd896282eb2d140ba898e8a4f28940e48a7a82eb02b40548409075a0c54209881d247643bc0ba8b450b9615e45a88e9315ca2c9c58c87751b7905d618a80a90826207420490ef07e6149c3d3923b291a02b41d6896716962d2453f897d15c62bdc58b8be30af605d42838b3092cf02a42e5857916a23a4c572897f0eea3fec5f14527815a258c4c78b4914522bdc2938acc92c70c540548413103a10242cb90ef271a065c0cd83f302ee1ce40968127189a2e6a39cd3e1047a0a7c150873922890e1e431831d1b4a0afc1308231070d0c564b18b4d062a50c24b1c4131052395447fcacf09fb2d341a58ae485e713f44c88a0a85ab221c89482d485bf0bcc17a82df1e351f1e8c892d4873316441cc40a981520e7ca4280a916ea0e7c3e38b4d28c202a45ba94308f8f1f1c0548b7515011f1e3e380a916ea2eb23e3c0a916ea278227ec8ff187613f4620460d8c1a1f1a493cbed1c72042408a8ed2922f209c5a748d592b2440c14148b5903e32d2441cdc727a521ae7a28ae290c70c940a2831c906b2b8c53f8b4b15ee317456645f183922f02275c4eb0ae6113c48344eba07a13ac2e281b88817430405643c98816032c73d40eb9106310a063c033176502a607580a90792031c1ec80430822209c2f88745959a0d845a345f187b21044413804303a628d44f143c9815227840e98b44815303ac0548a291372073450983d907921044021882717760d8451643c9815228aa14ac36b06be2b42075c0a925fa03ac0548bc7104e32d41a38bba81d702a497e80a917860d545c040c78c3602a606380a9183220ac42e40a981522ba40758011068e2b4a075c0c719b22d3a054c0c70b2e0a5405485f1002203ac41394f905d74064149c59714ca1e7c3d09411243903ae5a2801104d603ac4fa82eb068e0f22075c8350526004407592fa8be302a40638cd908122d1413589f516dd0a4e4e881cd14e103ae2f889c913ce31744e740a9852a031c14980110b2e02a441394f9082240641f990d310d62622054c0110b2e02a442e817921a626244c5886301d6101c4f740eb806205e44c592b1038242fc52980eb1aa62aa48b54293818e336414a8409075a21745a28ae510c62624869803102f2165c4c585eb015207d47c6834715f2)) (q (ReplayFast.packedGroup 6 0x2a3c00d93ab19b22a4c54f872f0cb651e2078c0030f82010c1d48cd901e1059e3e08003128205260018f0081f7389c5a640a78006029c0089461232a4cc205ec7ab1275029e05e80a70f82000c57083a9151e2a2c54f8aa311060f2c1e68a8928c629aa078ca8b06c22a7a05ec0a70f82000c1d490848153074c50a40a78086209c0b3894d00064cc4415804380062a7200dc00314d6000c4e34017938a36b2001c01b0152000c0ca8b49002e00440018cd900362d1c021836b1451010e00d800300864e845a580a9002e2acc53f8af7079a2d1c8f9892f208600446379195113e2c5c3ff80ad0c422c92021c01b0006005c57187f306aa2d1a00dc017002202a400181950292507c18480430fe60c5400d8b5316ae2bf42c191f3126a23b40538b1d0ffe4b8459540a795d246a41a98a2e803705240548003283e005c0218309062a00442048bd70fe6173c05e80f10ffe03ec0d987ab014e488449a88ed06ae006a0d9c1490152000ca0f80170fe6010c008840906122f5c2e780bd01e21ffc0ff80fb9462287451680fb0b4503c60a480a90006507c00b804306120c545ef801108122f5c3f98515036603c4106835315ce2b749508be4841b052400180170086507c3f981ff95d60d5c5aa40f1817a0524001801700861fcc38e8a1a817b173c0a480a90006507c00b804306120c54008840917ae1bbc3f991a91c6e03c405680bd28722d545738b1b29662cd20a4c0170022000c66c81490152000c0ca8afd150a2d4c00b801103fe4e845ab8625126a07244768a2f18de465444f8b1d015a1ffc2d484fb165507fe0548003032a05240c3cae906aa2d4a0a4c149030e3abc00b801108120eb400193a114b21eac2e785830eda24ac8f0892f126a23b40ff836b142507fe27680a900060c8400b8011113e072463281ff0ffe03ea0ffc0a90006005c008889f17be24442c181b31446127c72680ad0a4e391c6e841b3802e004400180a9016a4e2448786b31d8e099c23c8d28830f000c0a493a10152173c00b801118de4654176889f0ffe02b41d68579017a2d545418afb1636006c59491e5084223a427d814d11762dcc0cb855523b502f62bc85cf0e5e061c3d5876d18e2478465c892b125e410c29a84550179061e58f81ad165905260a48eaf06aa24620a4c0a90006173c00b8c6f116a0bb41f983ad0292061c57d8a8315ce2c6c2b687750b0224d45b988ed09ea006c6188b34830f05243d5801701520bb41d68003116a0fcc63785cf0b061db4495835515b6029c27a8c3115bd052600b8003116a2bac1aa8b5481f72f9c51140f1802202d46398513121e1acc763863120f6099c07d89f6814f2b9c56d8add0b064a846de401b96361f2c5944017814e2b3400180f1002e343c0a48003002e209c00d80f1814e2b3407880a706be28a2053c003002e209c05394f3030e343c0d941878006005c41380a70037343c00d40a78006005c41380f1014e10441ec8187157e0d4c50c41878006005c41380f1014e10441ec8148814f03c40548003032a154c078820d0b9e000c00b882703fe1df40c380f1014e0d7c50b8a1d142628c41ea838f0f5a4b040d2891f01f222548728e5d24ee1fdc2ab8289036907fe07881b3829208320c3c003283e03c41068003002e209c0c380f102930d7c1a38a1a81e3000c00b8827052620ac13740178e8a03c4054801729820524757814906c20a5450c414981e2005c1eb80a92982000c0ca814918de05f42048411071206cc5a98ad117fe2a0c4c08afb18422c6c2e781a516ba246c05688d10e6e226a0d9c41d193a160c2e781b30eda0d845378ac516e613ec27a8ac718622b220d9c36115a90526001881f079103c63a280171d8a02a40018195029203c42a98a591d5e0c8448988831d7d0526001881f030e005a078c0a90006065463781b305d6005c49e817d029216448a8930b1ab648fc0ae8ed9075a101c58a81ff1d260c4c4c08ab9165203c4a2c8ed5166905260548017036631bc0018195015a052458a840702fa02a400180b52712243c037806920f610f476c801925210c565538aa915ad0bae00193a1002d06ce00b81b3015210241d680031c9233a46378195015a16448a8923f02ba07fc74982eb062747c449a88ed06c22b4c56287cb158d0bae674898115722c6c59491451be235dc59a850d173507fe5ab8ad516aa2bfc58f8b2d0b9e455482087ca836702a40018ce918de06540a4c14915a62b1456887ef158d05261b08b91163613ec5944017802e0e0455f4017868e0f4a001cb450292005c00194871699005e001839f002e518454083cf0152000c1cf80172262160c3c58c6f0812227c1d68149225a02b42e58b510eda2c6455b81ff23fa41d45994017862a05242c1878b00060e7c0548c5718de44b42048819015a0eb495085cb002e27d45a881ff20ea2ccc8fe8b18802f000c0a4912d015a172c0548c5710324a841cf8409075a1e9c3c58c6f0b060fcc00b81b303ff2be45938dc1163106ce05a85db0d764f7489680b50bb61aec134826720f608f46b384cd1c260c3c18c85c5029505265678003073e0524a3081b28293052461641b3931e0526001839f18ae1024411814907b213f20a4c0a90006315c4118c6f002e2d3461e8a8115f236bc99f40178006315c40c8b5080072d145a780030292) (q (ReplayFast.packedGroup 6 0x1f22312c0b9193d184e05c8c1a88c702e42314611817244521bdc0b906f517c605c8c008bbb02e46e6455d817215722ddc0b9174d16ce05c94388b4302e48c645878172397a2b6c0b91729153605c8e2c8a6b02e49a3452d817250d2293c0b923c5145e05c94888a1702e4a5244fd8172394a273c0b90e95127e05c9454893702e49fc448b81724f4223fc0b921b5108e05c8da4883b02e473b441b817233ca209c0b92405024605c8090882302e4967440d8172466a205c0b90915102605c9190880f02e487e43f9817245121f9c0b922b90fae05c88f887cb02e489c43e1817244421efc0b9120d0f6e05c86a487b302e481443d78172184200fc0b9003d0f5631682ea87a73f9c10c8f94879f0a6410143cd82d205b401f8ba8868f0d1c1b08bfa84d309a402143cb868e0d641af8a4a87930b7446a43c388a619b21dec9bb08fd000e00183a487670d641a38ad887570eac4948d5487570b8417d8df4875305f44cf43a78b2e1e8a1d1c2e105f63baa1d0cdbf115e342a1cfc3f707650e1e860824902d90e0617d82e11f6d0dae1b582fd05c63fe21b5cf3b05ca3caa1abcf6105ca3df21a5c34b19ba13cc27c8c408697312445984ff187d0cf63bc877d07d90c863588042862b068ca2e4313a51e010a185c86f00850b7e16f8a0884c7098c021400380060ea2184cf7b1efa1f6c7bf430582f61e54627819e85db075450c42eb8b664ae2154c0b924f90a5622780db1af50a260348289032d0a4e4d18aa4851302e4009898c84df02e42734267919e1882106c3bf23e102e64bf80b9036625aa05cc41b0172083445e8c050dde369a12bc58125c108d666d8042841b25540d9c003008506561338042831f095c8cc41678926424c26241578b06324a07bc4012281022e27d91be80ff0f3407b91f28087022c50a815715220ef40ab8a9100fe010c54683af151d010e0ab8a9100fe010ca6083f882af01fc021815714d6059c551892d02ce2a8ca8c807e82cf055c535941f1539055e997808b80fe010c0458157152206540b3818e832b0eb441c893d0629055e0458aa300fe0ed4547408b82ae29ac04585bb1521059e00d8a9a8117022c03f83ad1271055e045807f0086542454783a915120f0c1d88a8d28c22a42045c07f075a010c9798a91011629aca8483f881172a6c03f83ad25e64dea03fca9d00fe2a7c0458827008606544ba407f811601fc54d408b95362a440ab8167153e0e8c04581b3153a251402141b389da2a5c27a8a93153a19a42c98a8f008625840ea81cf142a29aca528075120a2e24291817913162a2c9de9103151a0e2c1608e911eb9059e1b38a9082af2a440ea81b315422a440ab8aa302ce2a2c50a81cf14d62a3c1d1838b041a0d7454f420d8086542454481790b2e2f3440a8a8d1316467a0d9ca9102ae2a8c0b38a8b142a17a402189610f820eac0e78a6b2a1205e45448a8f17062a6460083e7151a0d2c54f87791f6a07d41824167942a022c0218961294a224c1858a9e82af2a4402189610fe2055c9bd8a6b03aa28543c994a5192e2a7a0abca9106b22a2a054c5cf1ba9010e0b38aa313962a6c0218a930a02055c54687750b0202a454483d1046a02a45448157151a059c55183d10eea272c54d8043152614042c0820d153a2a6c0d98a9f12c2173ca748aa0846b2a642e5820da5762a3a0b3c9cb153606cc54f81cd14d6059c39f88811521059e54d89cb039a29ac008873f03662a7c2068a9082af272c54d801b2a1d010e0d98a9f0b26010c22381571536179c4e58961039a074c5358a1502f226248698577006214ac6a8415783662a7c54d8043139625842ba877d151a07340e98a6b142a49344c490f50062059c549806d003e0d1c0ab416781522a240d98a9f0ef22a8c3b589cb1536075c5488a8f24ee24d4476877b0eee25842c08501262a16a49728aa115322a5441189c50e9e35b2054ca9b13964c0402180ef1536272c0b38a91252a02a20d9ca9b0e7e06ca0ffd3af105906ce54d8a9100ff006c789404393962a6c98089cb00fe2a5c54d84f902ce2a7454d8a9100362a345448961151e06cc55190d5126a23b40ff85a90f822a6402185d913d205e45b241ff80362a3454783c70eea2a841d485cf2576160c34a8a9e8367357c548407f952e272c1358ecd142a2a6c0e68a6b03662a7c39f807e8367272c0b38a91283230645478aa3151a4354499887b0741059e39f8a9a80ff272c54b8a8902f22a445478a9b0b0613e400d8a8d0ede0f0c0b38aa328760f845508a5306964c4c54588e713ee410c03f9377032d059e27c87b3295e47da056c1bf036e466a03fc0ad1521018623484770aed016e3da80a700c217642928591135e1fec3c285e902fa059c02d86e70eb20f9499d86eb02ba53441a18d4f19ea0aa403f8e9508ca36ac42e405b8ff6029c3c2817d02ce14942c885e903662a0402d8b7c83671fec053816722624dc458541678f6a44c4355881726be08d45ca86d307461ac419e414996162b3c1c58af881e31e1c3038cde814f05f42c8912d0bb2149405390bb0c9a0e6499940a782fa1e1c303912d068243848a840618bb205f45b2404380064cc43c980608037029c00d90cf0085029e00d80030292065454e401b8036000c550401b80864e840b38043014e02b42bc8003154603c4008946114d6) (ReplayFast.packedGroup 6 0x42e4cc8b04817b2c445878b03161202f458241058222041473540fb821603ea08bced10246045a1c3c1b30519032e06590b680b7016c001425b87ee0eaa02dc25b07be00440d987e30fbe248c0e590e122061e041c3883f122e016c3a9491787be1f8c3ef89230022072c0a2816f00622f72489c41b010520fe1ef801103e51f960d9899e855b191c32682ac8ebb1b8c64842efa02a3ddc1778ff28a071d742818c248ebb2d1427f8a008a072d143ae850318511d765208a008ea70c84075474b8c623cfa2fac6311615135e5a6896f0ff5125e190877d1042165c52a846304924cdca7c85ff0f7208fc36b84970bea23748b784d720d23072318c35907bd17660ae801e8a7b18dc9f3854f00c10f7e0088acd07be004421bc1b315850f7e1fa83a506ce004456883df10422b3a1efc011159e0d9c0088ad107be06bc29e84370e9e163c2ec83f506423e143f285c708121d4c0ea81d714321df4a8289ce8a7b0f7c0d7836700222b446e4843687bf073c1ef443787be00440d98ac3086e14f44e7863105d914f600881d7158510de008843715aa14f400882ec8a7b0fd41d28011102a14f4567443780222afc56083f51596172c2bc87f10f6607543e781d7143213b44e7950502f2165c87681a9086e0fe468e45ad83ae273a1efc01114dd0f7670890d481f7242476880ff1dc502ce487832d07ba1ed4059880507ce537c2d6875d17ee428c41f8fad176902ce1ee874b065a1aec48785db016a45a40598011214613342e281bd02f203ea059c6bb121e1ed42ed80b5032a02cc1ef43dd865a02d43a5890f035e244c69783dd156e1fec572884d12ed244e489832d1fed1d2e4878d3d00661d2a1efc5eb0dea0264009800d035617242b483de8167269c059491596924e2c58440b381660652489c32d16891f5e1da8af68ebb004435d80b510da05542e185db0fae1d7426694e320f524462cb8436921f0cb407549078a4e06ea1a7cae3069e28a244dd1d707d9104e302849308250cb6196889a920b184431f434995b2287c1a48ac291ff00e40198132905318bc388432d8d6621a419685d720f602d406e90a300220654a1180b5032a21a4289868b0e224c6c414432d81ba1acc1968869016a124c85180112846065247ccbd11695238e0ea8a2491ab285c0ea8ab491a30c645c291ac919f17ac954801f0c4a010426348bd94f22c9445ac1cf1605214e3bb877b08120f643f6458b8efa162c1a081fb07ad03ae0d980ea82930f8c3a340eb96161fbc4f08b4501d6052457c8b5101d62d145a68d09125e24840ea8a2b10a62d3c74081cf167a38dc540485396a21fbc5a289e101d62be45a6883103aa28ac684892f2086160c8968b3d0b96073c54088530e5a0d4429c8ae5029a291a429c011122a54141978a67037d05260ea8a2b0a16214a075cacf01d60d745a640eb8fde2d145678b5113c207540e78a2b1502165c40f81790a462b940a48ab713160fb45c5404381d6010a459d3e50085097612e80428c1b183402147a78f4e010a457ca5100851e4e3c98042865b0cb402148a59472010a451cb8d0085180e30180428ec71d8c021489f9146010a3a5c74b00851d163a280428e7f1cfc021489b9d8e010a1bbc3770085220e68280428d4b1a9402148819ab2010a43dcd01008521be63580428b5b16b4021486da55a010a435ccaf0085183e3078042873b0e7402147ff8ffe010a41fc83f008520f641e80428b7716ec0214869921e010a432d22900852176a2b8042908b415c0214835a84e010a415cc73008520a66f28042904f314402142b38566010a23fc47f0085108e2118042904b300c021425f84be010a1ecc3d900851aa635480428d4f1a9c021425b84b6010a0f2c1e50085093e127804284a7094c02140b7816e010a126c24d008508fe11f8042847b08f402142418482010a057c0af00851a8e35180428d671acc021426584ca010a35cc6b900851ade35b80428d5b1ab402141e983d2010a0f3c1e7008509861308042815702ac02140b18162010a411c86900851aee35d80428f8f1f1c02145e1a1ca178205ac0b500851f263e48042818f05f48779149018d207e0d98b450ff6073c58547fb8ff620760d98b0a8ff71fec5a88a81103a0fd45ec881f0fde278240fc3f5169e34bca848ae515f20e941c6881f068a2b3a40fcab715ca05e428591a9169a19c46d7898b03ea3e8240ec893102a2d3440cc35115c920363d5839127e11fee3f883f515021fbc4f088310a460d34572414987ea250c57c814906291fcea3d801e8fdf075c5a243fb8c221e8a1c0c3fb159902ce059840c834b0e047a582e51e9901fe0d2807e8f971a2c1eb40b98efa10741a140ad817202b23e3c0b90f8d1f2605c8aac81cf02e407344eb817213aa0dfc0b9037d1e9e05c944e8f2702e44e0478781724b7a3c2c0b925091dbe05c89828c0702e430147638172295a36dc0b90db50dfe05c837e826302e40984759817239a23a5c0b91cd91d1e05c8a4e8e8b02e45f1473f8172265a05fc0b9017d1ce605c89f2889b02e4226471d8172314a37bc0b90ded1bf605c92e68c5302e431446f181721bc20dcc0b903711bbe05c88248dd702e46ce46e981723a5a21bc0b9086d1b9e05c8d2c8da302e46fc46b181723542352c0b91a811a5605c8d628cdb02e46ae46318172)))) (q (q (ReplayFast.packedGroup 6 0xe840958005199d10ce17a8525160e2bd41c68b4106422cf21cdc00504560844662828519550bd6008857e82570e84002812a85e302ec26380110b7e16bc3f6852505e22c8c5a082f5199200146e542f585ea12ac71a87c51bfd0bd665d87c5199d0bc605d82f502560bc405d42f5999e0bc600283a0825732942998cc0817702ec17880330aca156ca08848105ea093409585a11b060c0a095c5c10b7a14ac035812b0136007a181c1b307790bd61788bf705e200cc34480bb0b420c0c0d982f1006614ac0ca82f500ea01b400f823d10910bd617894110b8206cc2b2855b090200cc2b4899f037604ac80042f18366168405d845305ea093412c82f105ea093402d83df0b42363c2ad8565090e18bc29485250eca198446e81f100160f2c295852905b204ec63d82a7271d0bd62ad8565090e18bc29485250b5e153c2d08d8f07360bd4219454f8a9e1d943cc86610f8d0bd617b82f51a4d0e6e29282791d36289a181c5251a1636dc1d08dd306062b2a178c05b03660f7c294852b074a0b643e0860f0d5e0bc433c839a85e3329466782f1196d1abe6908e5705e237b2307ce351a2e0bc46f144a98e02197c46e40bb895200e42b2855b017650922eac7c5168102ee2b2855b2822120409684c7007202ec6c194488a3319e42e085af179221e4480869706ae085411944c7898e16842de85af0baa133426381b30ad216b44d68688898f16f42d785d5099a033c35d81b3098e143c28885690c1e14642f890f50b591466292852b0ace15a42ad816b0632067c28c83a71066375c312c22b1c9d17c64198dd7000a334a2eac52b0f4e51442dbc1b30b59131e2de85af098a210c26345ad8b8216fc2de85690b5e0ef44cf851121da06ec06b88ce8b4300f4a06455f9f061e3c7c0452f8506218c0a2895905250c8e2ea8b4885cf0c8c173829289c7059429f422f845e2522141c32505060a4a19ac3350f11113616e89591d7a0a0a1a5c30d21c10bce276834b206e0bca076c44f01da139221bcc1500ed10ce0658ac286631c1c13442279b1a19a42848593124a00d44cd822726c90bb63628ba08527032c21b421f8c0a182c2d041579c16170c40d86df141e138c2af844c81972b342db852f1432087c065815702f21f2487681a907f20bb44c48ad0843f2b3c14980cb1036087a176c0cb06a22afa149c0cb043e2b341768293159e165c219829302ae2b3c06583df0f920c845d54293959a055c56780cb157e2b4c2e781d514320a4c5c4880f107213b428a8ad5075a2b0456287750b024aea149c331159a075450c8597019617ac5528293174a0ad47cc43318196087e9dc8ad082af273c0eb8acc81972b3c1ef83f502ae2b540658817103629a456681d7043e273a0abcacd05da16b43f187f106622b243e5818507ea53042f8852315822a947a48acb081a06f49588ad1105a1ecca2c85cb0016055c563862509da1abc1bc47e38fe20cc456487cb0fc6075c4e794c1154a3d2480d47e38f9606147d286c506622b243e583df0fc63ffc1ef83f5158230e43d990e312762b1a3f1c3b515810cc656681850f9616b406f81c3205606ac19847cb8f962b1456681d503ae28648d489ce8f970f9c56a8ac10f660f8c55283ad159a1f2c56487d98d9a4c944998935119223b467c859b262d1f2e07589450b59104e2ff841281e30044078401d80320072290c2dd0a411f260d995048f7b06cc6974741a8420982122c24504c511161ae84448e5301d49c94171836605c2346c7290d190a5603482948867205c219471d83661c7239fc6b70e7d113622686fc86ef06cc1bb46999e7a2bd2081c11f020519de9a8919d246a09a22d0c5a108121faa081c8b7020622e2333c5bb0f9117de45587bd0bed03260648aaa8c8f0ffc214c429143d17de3338a5a86af35f46c287c51ad108ce2df85bd06ae08cc70244a7894e3b9c0928ef2894f046c08c8fe2820b012c15440fb81f60004253810484cf099c8f045f386ce0d945164105820a39ca17dc2b51575045e07d8c55020a0bec73940fb81f6045a183c0a5060d0b0e31a8828800f133c2f982c3058a001c2fb8238847719ec043823a80ab022402a801e894f0bec4848000878b317c63085c886af391472185c885f7242452e42bd8c8e1f2a10fc18507ce232ca61840d256220cc51f86fb0016108c0ca41f38efa0e9a0d2c35d2759029616e81f2804f256401383a304a6069439d82fb1ed2016c7b2861d04563d8c108835904523d04741864d043e42c41ab826b014a049415e40a58cf221f443f84cf11c22f2434c83c51de9009e4ac805b013a099417d895900b63d9439d80a51ece08ac7b18741004e240444281190fb1009e33b8f690c3a0a5c34c8027093a129c7af950b06ad1f6615e821104fe3d049bc8ef48e83101439d40a58e760bec052822b1ec5029639d82fb042208a47a080a51d05162e118826485f70b8417d821d1f81125e24b82fb05c237da24bcd5705ca34da1d1c3a30fc50ece31589a4818f06cc06383b307bd031e2cb8011036605f40ce83a50e821d3c3ee87d90e9a46140d983a502fa1df402d801121de438453089531be60cfc9c782990b160a9c9f78265092e031c810419da2662fdc0ce4919830a30d248bc7290f7d20fe229807a8fc73b6c1728edc8ea7087475241239646277427f84f31889) (ReplayFast.packedGroup 6 0xc641868029008a1a4c0f385c10a5216bc033822b0452084411983570c9a0f5c04d90b1010208fc46e409b8d3a326a040c64d050a42c4153813a80cf131c05d82dd002200941868029008a06cc040824f04b206cc1158229080a30ac04d80671bc637a463c84a308fa379a04dcdff072631fc251847d1c050206229809b07fe37fc0408cba81371a4c615822b0452026c6608e2f190e11f40a7409b894612ac6618cc508fa317a040c2bb1f7d019e0d98375181e0e5c15a81d9113900a605d8025063216fc2d780110fda033c12c81dd0a520f6431e87c1061a0b740148dd31b7e36dc6d8871b082e188c1ba83971142227444488f3000e4d9c33d8327295a36eca6f8dce805316fc05d8025061a004418c85af0fda033c12c88430366131c014822b045208446368d69195635946b88d7908fa0ffc08840298b7e02ec0128011063216bc3f688430a520f643e0803d05ba14ac2b2855b0c9a121c027801f010208ac7028cc51c5e0ffc014811911dd011605d8025061a159c2b4804502760d040338259019e0a646e5822b0452390c9c88c9480cf02ec012830d008a0c9c0f3831900220b74263845300ce374c6df8db71b62372c38d862306ea210c00382c5196622b444580850052109443a84a50472375c6e286751e65019e05d8025061a00440228319007a0b7426380671c12210c1c982310ace15a41a0813b0b8216f4295864d18b6026c3ac81da80cf04ec1d685670ad20d04193803d00ce37b442181910462159c2b48341027617042de852b0c9a316c04d875902b1019e1ff81b30a4a14ac1ba822b181e30240038a5f112205ac0c5836d0f161cbc65c8e4b1cae30443c881f70c31011605d81e7036600941868319002214940338259008a210c7048e571b9637b41ff8375065208ac6068c0f17e63874721866106562374a6f835680cf02ec0f38025007a033c6e5873d0a5214ac2b2855b04be16e49cb8486808b131c05d8025061a04a4008823110ba15942ad804500ce121c240827d20a61c2431240678a52193414285bb03b605641ba81db03660ffc6054045898e02ec0128319061a04a4118885d00220b742298dd31b7e36dc6d88cb30e3600a41ba81530f222fac4f682851b9e33840228c7501fe08ec4398889108e0b141a9806682a702ec0088db7004a0c346d883750632374c0d985250ace156c3d187c3181904a60088129027a04fc6db41298366028c23e8011019a04fc1088129195504fe6d894ad0d9d04a61ff82111aca35c4088cd7506ea129460340cd86e236da051c011014636dc6b4821318fd028e0d980a306ea03341ff94ad15ad03365f994ad065608a463640a39b6231e41098d64805b1f0c5a9835517f9009606680bb01460c3c00882dd004a342c6df8db71b6200b4067811104b1009606680bb01460c3c16e84c708a606cc09482590866342c6df8db11b9632cc01284ab0d6a2c0c458836510b6054a094c0bb0022028c0668db7061e0b746858dbf025236c2088c375022104a61ba802d022306cc5768365069a054c0038856819b02ec051830f00220b74229852b019a04a412c82711dae210c2a7813f08fa04446888dff19ce3824701802d0c3e2f24251925110e5044605d825903660c3c263818d06ea378c6f68ce51bce128c08883ff13fd06360d983ff0b7e16f429489fd056e302c5db848b08321a4209fc8431dae09e42508ed70afe04fc0c68375251a21cc44481df04560cac6bc42799a2237fc7028ddb19ce38240168bc9042a21cc6b488590d0a062c0a942718176028c187812904b2001465b82f506ea0ffc095c1b315d904a606680bb000a028c31c8433194a04a40678cc88253330401684530a5215942ad861f0252120466182bd0946332c21287e7051504a623e812384563312066c5bf0b8202ec00285bd0b5e033411483c4819b02ec0f2852b019a0154114821118d903362b490490245011e1388bc90212011c0668876824706cc2e0856916d1028e0518dd3024608a464d4123814638d4095843304b2374c4218e570c3e349c01684531dae33ec5e4887320e210942518e3f08fa08ac72540a3825602ec05183a1002236dc2df85250b5e210c3f685d51b95028e095843304b200e405d8011014637fc4218e310c3a1f1481788f7099e2f24676852b1dae015464382131ae1028e09580bb0022114c2e085250ad2028c6888279084e22b4267812305e204b40948d8f03762d6a178c52b0aca156c2a78482824702ec00885250aca156c4ee81230906380c76b811119cd048e29289dd0866096405d80110a4a15942ad81b31086079c70482f1179212a46738ed7090d028e311812b0866096401c80bb002216fc2d7884303ce048c3f680a30a661f1433c85190aa63b5c66a8bc910f2240434b45538a5615942ad84870906319c2548a110212335402a82131a0514662e0852b0aca15a42ad854f090e120c2548129168a363c0dd85528867131c0604123825602ec00884c70b7a149429581b31086093c0f384331dae153c4ee82f123de048c23e85190aff360c342451984b215942b385190cae237228cc7031cb6146467e41238b7e16f429485250aca156c240848b0d221bfc0918e408a9f01ac21144338366170429285650ad2156c243848309520bc44ee81291b1e2da2178c2bb185d04ae05d82f10866)) (q (ReplayFast.packedGroup 6 0x14412c899d05b1096600883030b0a504466640518022503c3cb879b0606002c02d8585282206cc1ef8139025e267c2f58e0d01be4e3c1e58051030a0fdc199846b04e9094661a89190751016e008836f00b508ee958899e831b06345154159961a2c1c39a84e081432084075405b8c620f7c00181b30476016c40a9209068d016e1ef824d00061f7451d858502b2021402d836b002250440d9865916122c441288b0d10621db438580a1160e428c2a240a18e6a172c8a389b5136e187c05042518366004411d858528221e5c0cb8349077a0614a60812f1fde0d0211dc011282206cc589415982b226ca11cc1b3040e198c119c003102a03aa109c28d0e9629d2103c63103b9077e1ae83de83bb2c341b083de83b702041ef41d9836620ca0c8cad903ea2aaa0c6c1d51689061e172802682b30bf41718eea82a7007c04bc09720b1053e0a7829f054603ca0a7c12f051904fe28b8d22827b21b435d8b6a81870984061826882770bdc1728fbc82531cb4412401b83ae006a073c0e71741048e16f831b052504463908411014e1d9207fc7d10f7d03b637180ef09d103360d580e3037502ee14982d705bd02962b08571090646c2051c5930f3a37f4203401b93ca006c4f3409b8b2e1baa041c31d05250206222834680cf07544dc4051879602940c289ea808b0914016c68b0cfe098a014c1b313a900961c78aec8047012c00f401b839e0fd41de89c926fa006c4e88023068a032a011c0231c6e2772011c9d11a3224d4476892f2086173c011835113c5008e2d484ed0af205e41fa87f10b2e43d4a46921904de05340b085390a6e1cb420f802303760dfc1f685c528a203b44eb931713b5008e27687f10f0e012c4ed931701d6275c34d854280371eac3e083f50fe2274c1c683b50036347c8ca89dd0af245044f1859721de472c3be826f029a058402f86b107c628344ed89cd0e5a4c940f9890d1262196441788bb176247144eb401b93a60ed41c681790f56032c1ae89e30b2e43bc8e5877d029a134c01893df0882159402886e713ba27340ae86b1003e276c0d58def264a06ec4ec892f018a022404a85d7124247a42e493c709da1a4c2984007800e0f7c4e881b3068a2752003c0070c622752003c01b13bd001600387c1004a0104292919d0a52159c2ad90a30366004401184b70d661a940168479000a44cc3d18029106604f46eb40298a4a14ac328816b00ea20cc7078e411bae0ffc2814005804a00b423c8525233a14a401186a500821acc128843f214606cc00387c10c76159c2ad80670ca2011417a8259005200140914067804a428c2928023087e0bd4016825104b2159c2b4806706820e6c09f40678ace1494012919d004600b423c86b3087e428c0d980070f82156c022c30f0f4617c2016c0250046094412c8525233a14a435284b7087e428c00881b30aca15a42ad84890c9a1984066802d20923ab432382171ac100b62b38569061a0d040514023804a06cc292919d0b5a0094292802326363dca011c025004614948ce852b0f4e06cc05d8f468047009485180110366001c3e08525233a18ec2de85670b5e156c10384cb116611cc01691330f4620cc03380450045019e29485250ebe4d4a022c7c51cb5001e2958525000e0044012804102de46742c285bd0b5e016c04084ca805b15a42ad819900ce0092003c525004a467431d85290ad2001c041931b036600b43b3875f06320112016c0250a4a4c6c8ce863b0b7e14a42b38569036600b435d886d0f321d9482e83192092214446e864d068217da041c007004a0104292919d0b7a14ac2b285670ab6020c244809b03661aec32187a7015e01b493f86bf0ea21d642fb409b804a14942b2855b010612248ce852b0366026c3d380bb80da16b204dc0250a4a46742de85af11662d3a041c0070a4a00948ce84730ad2020c18c90490b6d020e012852b0a760094040c1b30a4a46742398569209216b2022d0670b5900a66d88d0b1966373c33d891c800f1494012919d0b7e16f42b385af0ab601143d180070fda06cc0148f47116620cc7278e650f1e3162014c029008a159c2ad87a3000e16fc2d787ed03661494012919d0b7a14ac2b4847309961e9c0278343169e220c4208716800f1494012919d0d6616fc41181b30ab6011421f85670f46001c851830d0be10116012855b000e14a4014852526360d2c8d0804480cf1494022c5b7233900b612780cf040d001e2ad80250a4a46740168007008a159c3d185bf1046061a022c0cf04b21494012919d0a521a9498d864d0146428a003c525004a467401686b30a521a940d98007008214ac2b285670ad20d040fd864d21460c7c041872902d500b62928025233a16fc41181b3000e16f42b385690b5e156c014813b068200b40ca820729c622cc14c87a30c8a20cc727878f1cc900b62b38569068206cc29580b50f4e07e417d8bbf056e280a014c525004a46742df88230366159c5a791c50059001e01280290a4a46742df81b31046374c6db8db11b960bdc067800680531a4c0d985bf0b5e1fb42928025233a16f42b3855b1b6e36c46eb8029040e22cc3d188328053093c12c837515f9009626380bb05ba00440128319061a06cc014804500ce36fc6db8db129562cac2558cb3049e001e12c8375181e0e5c1a680071139019e05d8011004a) (q (ReplayFast.packedGroup 6 0xb960018ef685c7000c7dd42d780063c0a162c0031de10af60019008854f000c805429780063e9a145c0031d6d0a260018fd08507000c2ed840905061d243f44283800610241ed916681e72544079426382ee007a130c00304c212f413142818006098213ac0b5060509a62f9842881e70f94079425b9a622c4212cc6bb03c505ae4a7816a84a710241f0882c84a31f0c9d38b0c832b000c0258c8d0cfa0652126c003140909260018a068103000c040423988a61472119c1770335078e001826283bb07745a241df83662d1458581dd839e07543fd8a2a8397348c3f241b99872078c01241878006331a0bfcb0916222c1c2bc8a0c82eb000c141408380062564041416f800609a20b4c0030329058e2c891b309f9021e27f8b44800706cc00181b8808f021c023414383662c3208ed21b04ad042e0b4817502dd008e01780890045031e4d381c1054228fa001c0030c62287c1af83de804b009458740a18c0e180420488228103205c0aa401188da0ba2001c0c70006243400883df04921e7c3bb8d7f06de408c0e5407f8eea02a2028c2990c5100f60138ad91556042c588402783aa23e450b8a251332286a003c6e32621000e0018163000e06cc4cf8007023a08c40d987dd004e0f7c1c4863115da2c44078803d28ba07cc56c4007823a08c40d983df0102001c02880a1088901461dd83df07122bb456c8b11058201fc86a40078bd60474129824d0fbe1f543f087dd07be00440a183e3013205fc73782590e760a5c1d180510b9204640d481b7000e3ac42ae417f823a09340138bb2828706140de85c5023a2d8495885eb049a1f543f087dd00220f7c0a1824b073e411414b826f0799050e0d987dd004e53041de800703e6061c0ee4081823a1f540a188150101050e0c283e7240a269c0e0411d836618c457681430fba009c1ef8389023a03c453a828d0e9620540f98b1128ba2b6208ec11d0c6206cc01387dd028607cc0ee411d8c6206cc08e89d50286077c40a817e83bf2b645768b0907be0e2458883bb28ba43543ba81a30b3e169c49991cd17b623241f680c501de2c1427c84db0a924aea08ec1b30c622bb40a183df0712058c588811d15b20c543e4411d836618c45768143023a02c4206816316221ecc1d680b516062c243ee802703e653044188aab0b66516458241438c6204740d98011077a267c05880b5081a0eb40a18b0915da0d245888b030f6653045559459160a251407541438366050a0edc0b10819061e0eb81df168e20845a2411d8c62076c3ef8265023a061c0d98aed02c62c443d98b090fbe1f8401383df161a20c43b68233160e2fe469988cd09da43942b5423380220e6208ec1db0fbe09940d9811d046606cc1ef8a1f06c62c32119c1b300220d243f28b090fba009c4108f93160e42542c98b8f16024794581890f1079076e3ef826503661f843ee83df029a076c31881511ce24f240d98b0d02860ef4487840e84273c7457b42079e522b8a0edc187037306cc10341879042207a0bfc81709ad058e0d988170be9056615081b8829f0e2c86c41438006047640b8b0a81e339d453a40a782c6176203fc89706f900f65888b0d15da01fc53a4027804e00f439185aa807b06cc1d2803d046602060d981da80b703746914051a04a016a01ec0510fc2009c119803d0366029c0a283bd01020b240cb4081836600f401382330fc2029c0a283bd028e02040cd40a780220b643038065010205fc1de819b208e00c417f94d2810316541de405b812e0992028c027046606cc1ef801106b20c1c0be8051102e19c44ce90e112ad01460138233036608e4418870b00220f7c32c93ab00ca19bc8d882d90c9a029c0078e8f087a21a402883f10b660562028cb890425009e119803d036608e400883df00061f7c3ee87e10faa0eac24b805b0e760994522902500a21bfc04081db01e2361c0c38027060e0b8403a82291d1502061ef8265052e40849f7808081e3177420e83410e5619341eb408187be004404083070bba05f41a0828d067e0f8c19c405180061f5401e87dd0fc2016c3ef8265046606cc11c83df092e0a5c078805104b6267a028c0110ce203c413a805081e30044335867104ea094202dc3df007a000c3ee87d50fc208cc0d98239029e20c438581430e56016c07883d7023a411404040f187be193419d808080b7050c39583df052e00440ed828107ae193407890b300b601444cf428187be1cec12983a3092e0eac11f868f05020fc20a1c3df0e76094c1d184970756050c0ed85dd047e1a3c6f582818b9206dc09a8119000d050e2b083df023a1774040411d87be1cec12983a3092e0eac14b8011047e1a3c12085c9028646bc2fc841b000e3ce408e82ee829f0f7c00187dd007a1cec24b83ab052e1f543f08233036608e40088817029e15841f2823f0d1e09042e48143235e244c2fc414fa21e0af41298813229a443c1ef849707560a5c00883d70c960a0426986710b2a4694a3f8051029d0a061ef82970022267c12a828084f30f9440942758b2a16340b64233836608cc41083a484e30a2487a8145084505fe0a3801102fe30d40be83cc84b70f7c52284fc84b30f7c008825a84a30f7c0088607234a43841d5417f87be0a5c008825080b705e49df405182fe05e42fc403d80225044a07803d032e0044a07800f00b6) (ReplayFast.packedGroup 6 0x6cc3e0838d1e3a24520edc5070dca076c402818683b70be416081db05010be60ed816885eb037c20a42c18c6a1af20e1c06701be06e43bc899309da0b040c283e70c12070c34f86e5035623fc12580b105010b060d9813b03720b0427680670ef2264c1db82d105a7088412d42d181be29246918ba085830e3457c425b86762014144422183662132033c2210372096c03389de844306e40eb822083732d1c0ea8a2d11261f0a09dc13b168e06e45a4422183a228a40a28b4483732bdc5e68ae323ce2ad40dc8dc9167620543da805b04421d441bf91270bb607d459283c508423eaa110cb3b019605b41c0838b067106e68f38bcd102a165c0bc8b790196262c1c58270827706cc02d81d503ae04ec1108a2f13ca165c0bc81450a161ef4a848afd0ede26544c580cb03720b0457442218366075c0ea8221077a096e0a289e0844321540408a2a82772d4c5a6881707960f6c5948b3f035a04ec39688250de5016e02d822116320b440a2825a85a3016c1b38b1a8443088458f42c18582440c17a4221962e016c0ea82d1144229dc02d836716361fc411085970a46106c0d487c885a3073c02d42978a1a2084190843322dd09c60fa829684b722a4510425583662932110c1d713ad063e5a381d5039e28b48d48a8282ff0cb4250414592b6010a09dc453093a10841e28370822b06cc555410b9d520bba05cc02f006605ba03ec1b3161d004603184530bd608ac1a182ef017201f40c2877d0b2e0044112803305fd02e62f5834305de01f42cb81790432185c183405b83662c02028c1b30042208402182930372016c08a80512396042a028c1b300b60a4c0218021104206e408a810b21de00c40be877d051a04ec0b781e3015609c402880b8827706cc02d811500420a4c1468075008620840dc810b21de00c40a6877d0b2e0094384870529961d143d1814502ba1cb409d8429036606e49c381b3080a05fa05cc17d0efa0cfc05c90e106221a340fc82d0821706cc1f7810a822b009402d81b30086008441081b90526045434987091712146412d801b160627545878aed09fe2e0c1ee8b070dd22b6208ac179019a165c0b7811525ba03748108198822b06cc0f1816f02f2033401088210372348c0e0829904920fe4953405b8366008401282930fca0ef406e8d23031e05bc02d8114831f1c2437d8a49026e04d40c788670845045622682df110e2e1c834405b84aa408402d8eb8804b06cc25083bd03661284359816f016e078c012813f0519042e1dc83f4804b06cc250828d0526008425086b302de02dc0f187a702f6165c01285eb0cda0c5c0638bdb05a61c442e08445060a042c173402583661e641e484db089a19b4146402180420be401081150cba0a4c012838b0722088457e40258366008408a865d0526088401242f9851208741a3422d86b20a4a110c321062608fc1fb4115836608b419081b900420a241538221068d00860108115045b1c3c36e86d707ee08b4207879e85c73c2478c82151dfd08b60d9829d03720a241538215052d04560d9802105261974208836f281e08fc00783f703720ffa042c1b305f100860d9832103721a2401980212146033c4218289058a0b8c1b8828b010a045411686f90e0e0d5c15e8c17094a1e32116c28b045a0a9a0a8c1b30371010e0a8881b0ef2341c71186d3244e1e8437c804282a3054440d818682a30204149881b0b1e165c0d9816d0372054419c4081864239e404042e18e621b64369840682770ca409d82e1062a44cc17f453783662c0a299c1cf168d14be0bd884a8a432c6459984f5168914660d9851916120f8c28ec34d15c514660d983a91611140e0d987d7161113a60d9896e89c31e7c3d2877b080d02867738ee50f8a0bc2001c00301410b1e00182c68277000c09d40c38006030a26dc0030a5d048e0018122808b000c02240bb800602ea09ec00302790b9e00182e6805b000c016433180060cc2113c003044d135e0018676889b000c226421f8006087a269c0030ccd0c2e001830a899f000c42944c780061ffa254c0030c19128e00188648943000c415431380060c4a1cac00307290b5600182d48087000c021449780061482236c00322c10f2600183c888d7000c45244458006228a219c0030db510a60018cbe884f000c4044273800609ca111c00304451096001873883df000c0f7441980061bb2083c003020d044e0018112882f000c8c7437780060dda208c00310f5103e001886e87ff000c2ac43fd800621aa1fbc0030c250fd6001884e87c3000c3a043df80062eaa136c00304d90f6e001856c87b3000c42243cd800620d21e5c00327950b7e00182de878b000c8c343ab8006209a1d4c00307f90e960018c1e8747000c69d4245800609121d0c0031a7d0e7e0018e008737000c76f439380063d0a1c7c0031f410e260018f7086ff000c3f4437580063bb21b8c00320090db60018fc686d7000c3f64155800605521b1c0031e190d7e0018fcc86af000c807434b80063c421a4c0031f450d1e0018f748687000c6db433b80063f1219cc0031e690cce0018c7c8657000c6da432980063ef218fc003200d0c760018eb48637000c7e5431580063f3a183c0031f190bfe0018f5085fb000c7e442fb80063aca17bc0031df50bd60018f9a85e3000c77042ef80063a72174c0031e1d))))) (q (q (q (ReplayFast.packedGroup 6 0x48200ac1df002a04b43858272802b09d400a80c1017200743f282730156149c2fd836f00d6013c02d83ab014b0e041088219071d01ee108838e803b09d400a80b90156077c37f8c2700f604dc3f2840d0d42037406b81b7084614ac052801d1a2a06e200ed38f0c5e0ca41f9906b00390296334865d0f361e5c22886f0803b029400e825a80f702e4055807b0a4e1f9203dc275002a03040ef86ff0bf602e410e83b700f6219c3f293fd0bf618bc37f80c1081606ec00c825b0b8a171c34885dd072607743cd8417051d00560ef81470e1600520a3c0b90156088c12687e50bf6013c05dc52706dd005610e81e3017202ac1838015009a107429381890846051c0914015843a02e40f1830707620e8c2fd80ab076e01ec00a83b30f36361c3cd87e50b3206ec00c824b0b6a171c14794c106d6174c0b580ba876717ec3f2840b03760e4c81385c10f2e0ecc04143b780d60dbc3f243b1809e193421183cf04750c1e1249379026d02e60ef821d017200e4111824903c61c2c9bc8a4885d30c6c08682e8843308ac10c8306872b16543f24393824e348c01785eb0156108c29386c71829076e0ed8e86871311641b6421d843a077a090c2fd02420bba17dc125023e0bea17fc10d06c50876382821d10860bfc112831a843b0874382884304560e221c0c2fd063611541b6437b8a2a016a1b7cd230fe50da60bb87e486af05ec00f4029888e016a00dc3570052277c00d8029045a00a4181834709ce0d221abc349005226ec0148145068d0d2610389e085470a8c14041b9803206e414a91a906a6019a170c4f10165028e334881b0e621de42c98f2305c21d5405186050ddd06e61a691a903710d1e1b38130840f2d1440e8ecf068e2a0410380ea868f4dc440e41c5806642c443885fd052e07c20d9c1b30389094e0d9825284d306cc13440f3836603ca128c1b304a108ee0d9823a81e306cc07841918366064201ec1b3007900ae0d9802a867f06cc9d3433d836622f219cc1b3116903260d980c8817b06cc05e432d836617da0d2c1b303490ca60d9889a862b06cc405431383662452182c1b3067907fe0d981fe85f306cc62342f5836610d2172c1b306d10b7e0d983ba852306cc14842d383663ce2168c1b30ce50b260d994cc852f06cc38c429583662b62147c1b310590a360d9882e84ef06cc418427183660fc212dc1b307d908d60d983ee80cb01941574227900e0dea101c5930c810016292800520f505b6190816f104208d40aa874f040605b43a6829303e2003c8348394840709c410181b3064208d44108155008600845fb826504b6089c52a806d00e619f438e828c84b720841908155046a2fdc12d42038b2e208419081550e9e08d401094f9032e44cc5308203041509c6410832102aa1d3411a8021052e05bc89981f117ee003c48889b084b7208419081550e9e08d41648ce310420c840aa8235052641a416f42558cb244d2114c1b314e908860d98b10842f06cc8ee421380ea016a103d1a90031077635f834082b3269c34581590495076e10b82291f21063e242805a8287051c0a081228263063c59a8143168e075c0e781d513c62a0c51680df02f22f6c4f881c115f616d42e085c700b600641d6813116aa2ca412b88e521ca52dc6cf8b4c8387351400c418f828614cc0c741ad89ea2f820c7c1c3031e2a0c26881ad1a71063e54181db168e063c0a141db968e070c0a18ab900b6006427a858116aa0efc0ed8cf90b4a166c4fd41db918623244728933262e167499241c382861f0c0a18b4703b6070c54141db8a66050a0e1d4c11745063e0c78ba281031244920805a803302041b38018810306cc44c8ad901020d540d64081836602040a28fb8837f09dc1a441b98366081c56c40659b0e0194326862f07ad06b60d981b91619063636f94c2810302040c6881d035a0e345a741ad8102207400c878b04a904ee42f8bb082530b941478392819706cc584408181022074065808103b9032e06587b5216e020440c80811039032e04087c102762072040c1b30f82032c09d80811619032e355881707960f6c1e2805b01960dc468986ab0796108409440cb837e1aac0c6805b035a032c68941ad8d560f2c094c53706a22b72065c81703860e2c0d681290195070e0d986ab274d06fe0d986ab15c60d44584418d8256006479b8213025502ce0d98b0480cf06cc50f401982761f040dc80b300321b64033818d071a051478e418d83662f2c0a28c6911aa0edc15a825a80cf06cc5e5881b122a2ad4634820104e22b8a00cc1b901662f2c40d801900ce04ec731818d028a0d3a0c6c81b00861de402d85cf037e13d498b818d11ce0e3445f84c7093e2bc43878faf091e1a4c34c84ac837f0514471418d8b9e2dc43dd87a910364c5c47389210f9a1a4c1f5870e8167006403381b90276016c2908b4515f22ccc2c085cf26260e343d688e511ce225446189210f9a1a4c0df8ab7016606340d7850b0ff61852059c1b30762110c3628cf9242e169c5938383016a02cc2c541bfaa12063200cc06711e2019c06f81b90ef2264c00c860905a2063406f859702f214b44c58d23025e0a5421140198366070c0dc87791326019c17a83b7003206fc40282211fa506fe1108fe4803306cc0dc8779132604ec3e0806705ea0edc0ed86f5001a00640d581bf05a6) (ReplayFast.packedGroup 6 0x16a091c59300b5044636085ee81d7412c00f407d8f56179403e850d070d02562b2926081230764465408f89520912043c6cd27f501d60bf801880c347fc0be82b1182608fc2698535049e220443182b280a72e5c851919d008218ec73f93c900ea023c83e858d000a008c186808706d6210c07d8053099e198439f405386d60c8414b91d900a601841f94087810e41f403a863b0f721ed43db84090916198413b4087808218ec73f837f104a021a03ac0410c7639fc03a8b9702aa0dfc19080878f6a03aa03acb970c7646740208e7f20fa1634043802300ea02441b584090ca62ed2048c6a706420f9413b4075804601048ce907d0c7639fc03a93c901221f4c2c6808706420b2404a858d1d821cfc18692d281f703ec067c13300350256190919d008218ec73f93c920fa163404384651912050404a805300c2007a04ac8430046015a048c58d010e0dac3da84091d8209dc28a8302810f1d3c26787a280c3024404a806080eb467489680410c7639fc1cc406186fe0b245af4023806a008c030863b233a39fc896839880c3008c519803500c21cb447d863723aa39fc835807508e611dc08880cf0d260c843ed808702be0c22088cf53225a04443e882d50245033e036819b0a4a15bc0b1817702a60992030c023006a018489684391e3e049a030c0231466033c35386b706423c7ca6585250a82164403a847303260864098808700c2157c0afc225203d0186164806104ed033e0118035019e049e03a846a819f00d421d8601092e0a4a011c0cf006a057c01180ab024e06cc8ea806b037106ce01a81b68047008c067816e82bf033c011803508d5033e19082070605008e51980350c7600148ce907d0b1a11a40af86a70642033c01181b304320b9423f8c89030a186a10cc74f07f5008e14b8023086d033e0af80cf108641f48ce80350c7639fc994806b172e0f849e483f3026a03443f2415fa0fa467431d803504320c0c03581f102be108a10cd07d233a00d431d932902d20c0c0f8815f020a04d2108c5bd000a13120b5c48500b6084410c816b1d45086622a845b1d410846242805b1fbe3a9422b8fda836b2f6c033417f804204c20b6c0ad043503e629b84ff0195021e00d8087164d01f607c90e50fee1fd436285570aa206d424688d880332d245a7807d03ae006c0e78a8502fe01f40e78a8503aa28bc0eb801b0b662cdc59585cd09e205b402d80190b022d5c6f78abb29822ba474987ce82db01f40e78a8503aa28bc0eb91a9003500b611f802c80f7086403d831a80c30f9403040218642084410e816d10421d44010927f17ba0114096916e843b05b419082110ea2208410e85db081e49fc04692a717b9087641082110e9a087c231830284232084190815484130c845c9828283c303f41c340a38b2a016a021c0431796028c00c41df8042165c3cf84e10eaa182c351849a83bb079c35681e283b73f9420182bc817f36843f2402d83c600b430586050b76081a016c1e30d52078c14086a30c16181405f8681005a076c14681d919460fa41c341db83c61a8c00d8683005a076c28d82f303bd076e14081dd03c2078c01685ff03b60a9437e801b05be3aec08f8fd683c3078c140802d055e076c10541df9e2a04347f241dd8c1618142ff878503c6182c30285bb01d5076e35492dc839708fc0f141bf845e20ec3a98e888373072c21141b7882e241c3f2419589d204c20c4c5830afa2cea01ec03d05a105c61b882c5094a0af20b5cfd908b23f7a0a5c99d04ee4534079412f890e016a094c33914f10496287805a82430bbc1c4831a821f09e414740c188060e6a05cc28f030d015e0978056815b189c14d805796ce006a011c611058211fc19640158ac610746cb401187ca0a3a003c011002a077c10e80b9000e008c093812d00d201540248057015a1bfc9b4824d048e09b2056c71106be0d2c9c781be80af1b1438881ef271e093c1638129041209fc17b405582f20dba024cab514da073c08a402384e6001c10e81df0022008c12380b9002a1c2c2088c83026e02d402480ad003e153402a817b00ae0684098817114f603042ca8d6f02ca351a060ca7903c2016c27781da8093056c0cb40238092078a003c01103be087401181e3000e0126111870b060d001e008821d004602ac05a801503be04b403a83f91712016c052813102e2196c0248a79063e001c2778a7a814b5234028404997120fe40f18171009201961b082928093012417a815b219a0b2c8594049850a0a648084023802202d405c821d002a077c12780230e161bfc2088b890e8a523409881710092049c03a8064809329e4531904b1b4229ec1ca84d714fa0e9402d402384e6077c008821d000e093c05580b501720054096807500d20fe45c4871100b60eac011927f009204c40b8865b14f629fc27a831e809307cc02480a480471b8436b86dd113e52340ad82cf051e052c29a8416802300541c381790bd60484017801b03be087406092a70022008c76b8d6b25621654287810f024a1bfc33491a508de11e48e986f1032a200c373828f03d60e82092c31f024a0c6a087cd6b0a1e19643888bd3043100460bc801b06de01b402d810f0e160ba400881478cb604c2087c10f05fe0bf2087c125021e0b5a090c01b03be09cc385801c8183004c044836e802b0054181401d85f6)) (q (ReplayFast.packedGroup 6 0x1414b80b5008218ec10181270aee0dbc06e942302d21e8c07d86b30c96005c1414193800a0a5c05a80410c76080c09386050d5205a412085270de20d7c4d080fa824f305406b8056821f1f9405a85750c221de43be86a907fa05a418282170476035c15440fb8f4608742bb40b9810a000e14b80410c7600141fa81cd000603ec117823f042601b4087913302b6064c11987a7072a125414284cb0d52129c30883e501720c52087c00301f601b40af8213047e043c42187a702ee43d431d804107ea0a5c0028177072a0bcc1d7864f0c7601041fa871704a62004147846d219a07aa087c00301f6057c109823f039a18ec02083f5052e001417986b30742132c1bc8493092a065c71d8177059e0c3c1ca83d708da0fec1f2864f051e1c3207dc63b00820a0c1fa81652a0e433471b813109d20bd204bc31b0f8a3fa2001c2f30c760104001888d0505000e04b80410c760fd409280030dfe0cd2001c1250006025c02086b3039a0a5c31d80050746081c10c80fb06f2093c27e83bb215503ee14b863b000a290c2e4816901f6124c04c829f021e03fe29a846c8007025c020863b111a0a0c00183a3040e0864129400380821acc0928531049e18ec1fa87fd0dfe1a1c113812701fe000c3c9409780821acc31d80970b8e0b1c4468283024a0f8438b8425044d0f86020863b0e2612e4092850502d2249c14180932a0e103c1f08ddd003d089e2e380410d66073431d83f5052e00143438227122e40b43df8e3b22be1c94141812502661e9c298409780821acc0e6863b07ea025c389841102d213f40cf4411849e269c07d409780821acc31d83f5052e001425c812502d20a0c04b840f01d50cd6218805a8023184400841cd896a130425f85d70bb60bcc19a80190b6a04ac0b4841126360ebc4d3842706260e340e68bdb045110460b480190c76010414183f50256001420c80fb071a269c1d18713043a086414789af067e04c219ac63b00820a0c19a42338c7601041fa82330c7601041fa801f02f6067c0cb89f70505103e020863b07ea05ec81d410b82163a9a163c0b5058e0e82206c36102a100867f287051fc20bf4010879900321f147f1440b89d208a2203c0cb1fa63f5c28084f90dfe0204059412f85aa1c2c09743ff8432093417443f98c5e0cc21eec4f707b9021e598808715c50a1e14390aa87ef0ae455a43f581461644141436185260bcc010836102610fce09282f287e3196c0bfc17f05e5065e039819687df02c400d43ed81ba04d20cbc06d003d0586a46801f02c201bc0cb435786ae067a18bc179019a028c1f6904b033205849ac831700ad0fb60bc80cd014601cc0368233003d0cd6109833487d716c42e1836a826705ec09943e182ca44b416a85d72296138c3b0844486533684194805701a6007a19ac22506690f762808b30824f049c02d43db896e027a1e8c70f05e5039e37180e6879f2ad40fa8ae28797084c8e5439187220a4a1e4c0df026d0f160f184c305010ef638b82f28777094c9f7879307ca1c7c001828e877326a400d408d811a4d62119c15b04650ede60a883e876700bc0be841d00ee02aa162c2c505e50ec61c6812a875f1c4417943aba3020bca1d2c21905e50e8e09286b30e210e863598530873700a4475438984da008c02d4075a92e4f6403a412b95ee0e24095439981ba2db2095c12b15ed0c360278078810f137c043412b943a04ac1864091831a0242095c1d702550e5660a857700f2087a1c9c2f304320bda1c7c705282205ba1c4c1d502550c36186812b069a2b5c8e5813106ce04aa1c3c2c705e50e06164818e86ff0b24179437b8156007a1b8c6e305e50cd605a801a861b04ac19a830c86bf037c1b7434b8d660bca1a4cbb9178a1cb48928130866b0cd4095433980d201bc0bc80dd06dd0cd657b834d15ae11ec0be806900de347c1b780d1003d0ca606c8056826704cc2bb43238146084c0cc431f8426028c90c430d86b22b02184c14505e50c1e01082f285ff0fa417f4303842604da17fc0dd03810bee1e582f285ef0934014826c85e70d243f7881c85d3048c014805a85cb03bc8e040fd8052139203cc0fd00f10b5607e8f6a859703f428f423981fa08e203bc0fd00ed03d607e80f4827303f4785401b8272006a09ac135003504de09b801a844b089400d407180e2006a164c37b003501ae035801a8427084c00d40b5816a006a163c51300350b16286801a825b04b400d40e181c2006a06ec0dd0035035e06b801a81b3036400d40db81b6006a06fc0df00350346068801a815702ac00d40b18162006a034c069003501be037801a81ab035400d40d381a6006a0a7c3af029d0b060d48328853b30cc1444111853a0442043c3d1010d010e6348042844f1ff411340ff8e4203fa15ec727066908462d78210827f003c09f42a58b9a0c8a142c6bb0c8501e622980788507114c21e427588a610e2139c4530ce1016e244805a84db120402d42658906016a126c50900b5091e238805a847f11cc02d422f8856016a112c51100b5088e23a805a80e301c402d421f88d2016a10ec46700b50866334805a840f197c02d41b9885e016a0dbc42d00b506ce332805a82c7198402d415f88f2016a0aac47d00b5054e23b805a80d701ac02d406d80da016a039c07300b505062c6805a8267112c02d41278892) (q (ReplayFast.packedGroup 6 0x554385809f01f500ce01d803301de0782019c10500ee003c01d81e100660cc413080fb04720a6c0aa820a820b0ff401d81e1010a00cc1f491cd0546171c13c40778076078401d803300ee09840b786b3022608e40398d3d0a2e0412089c81101de041614680ac80e701cc0424033801e00ec08282f30d66400c0b4823d02a2043c019808502260a7c8e6410f8a2e241a082c00f00760794042834b200605a428b8bda81f70a3413b83610ea2128a046c2a7011a3c6207ac38d0511033e00680f4816b305403c40ad815a3c240808ee8815b04640868ed2813f08e440881e0810702cc065813b262901de056821a80770e1c01d405d863205ba02dc06f0fc901661a58024809f028c109826480770d2c01d404d861e043c71d87e4807702d4012c1d90991008e22780db09c9005e0258078802b01340bc80768023003c0028011002a00d408b821a802b003c00883af000a005c02c8023002a17a414b803b00a20a3200ac00500222ecc0078011075e016401181eb002e080c002802d009e184401280150c0e07ec02d922f00ba059414083c50d7a050c00f80ab00a201dc3ab83a680bb080c02d804f245e00140168611047a097c3788368802b003c0f5801704060164002802d0c22009402783d7040a14a42bb801503ea1072012c5730aca19540124059802202fa00bc00f00220ebc002801700b2195402e8bd5015901760028011002e016499981fd001e07ac02e815307ea20fa02ec00f002207ac00b8607000a01640fd805b0ca607f432a857700ba0a040a1801f015601dc0bc81e080bb00140a1825e80b70014295852504be059202cc0051765008e35d802280771c5417940178022001400b8bb2804b15dc1ca821f19ea027c0709272802f0bcc00781eb000a00b41eb8011075e1c54359832120d6027c0a08025002e17a414740258ae21e0413e805a802f003c00883af0d6600540f5906b013e0504002802d07ae14a42bb821f037d005600781eb20d6027c0a08005005a0f5c29480110ade15cc2ba80590602016c19b83b303020a0408282b28023003c0f58005005a00ec00b8025146641ac04f852500ba00441eb8083019e15bc00a8bdd047a07dc0f140cf8a4a0a1a008c21d044600140168b6304160b340f183d704a608f4067857700221c7c73f836a819f2d8c2ba841d065a04cc131405d8076003c0f58025013e0892012c017001e07ac00280251a5609cc3268a3d0d6605bc05a803f87ba53d2012c005078a08f400b803b001e07ac016822302be087401282250cd60f5c359816f0e2602d425984c104a6021427e803f0bd6078201fc5770b92004438f8416804b15a42958529003e0f5c0fe805d040e082c14f814a802f00ec00781eb000a00b401285250a520a0c00b4025800a003c0f5803b007e033c012820b0f3209245b1802d0c220f1411e80fb010a02d40b140fb840605d4141813304c603ea0bac5d729461032012c00f03d600ec01f80cf000a00b430883c5047a080c0af931b0a4a00941eb865d13f20edc60a82631cc100962eb85250c0e1d0c1e18025052e457c1db40cf800a00b41e2823d0406003c326829905360f5c067804f02be4c6c00f883f02ba1d0c88440cf819e02d43a381e0807f00ec00781eb013e0e9201dc00f03d6001401d8035007e045c0b7821904161c140a5879902e9089610382f281071c7c39380828433003c002816f0502427c14f80ce822f00ec01a82810536033e08b80ce81c7038c11e82b083eb08f41e241eb8c6618b41d741cd8542078a0b6c2e7064a1c9c16c416583c610fc140413f82f20212056c0ad0501003e0078247047e02fe00281be811b0e34064403d807a0b440658b31156a1fe45a5400f800a003c04681cd03c50236007800500760a02007c1f5000a02340078165027e003c0e68005088a05bc0f58275025a02fa0b2c24b0bfe111404f408d83ea0014046803b006a0594198816d20aa05ba0b2c08d006a00ec0fa8005088a05bc02b82cb26de038482a408d83ea059400281cd003e1114046816f013e420409685ff0c0218dc10d824b03f20b6c17341f5801a073400281f5015605ba0fac1cd03d5059601f81cd02ca07ae00284450119059600281eb1cfa05920f5c03f039a0766002816e839b18cc1ed419f852208a2046c16f03c600ec0464093812605ee02580f482cb04b40df4163810a006a029c0cb09ea02ca020c24d05e50016851816303d600140e68003233a058c0b2863b0082027c09882f909d208a40eb821306463684194817b06f500160e681630006467431d8041013e050410c800502be091c0988da1033e0be40bd84e90092007c11482b503ae02ac1dc400584320734001919d02c6059431d8041013e05040298297000a433478b813105f213a4024822914e20ad40eb81f504263e644de81d90592016a10cc16303d705e4001919d02ca18ec020809f0282066a0e6c003233a37ec0b1c00304d2058c03387e5233a1d5c31d8041013e050414b800503261df40c280fa83270d4c14a4163800609a431d8041013e46741b2834d14360e947cb412787da03740558d23026e01ac00f401782c60f5a001c003002e09a2087d133061e46b200bc0030fca02e405a8297008218ec0028203021e049c0c980d10a4e007c00b87570ea223420c9c13500ae0edc11240178326) (ReplayFast.packedGroup 6 0x341a583bd002e000c00c803b03c6026c0ff90b1015a021403d8bb307a6165c00286f7012e1f140ec84551fb9008600680bf00020d2c0068009007605ac0c783dd0a0206341fb80ca80030024006803b004206fc0028001023e05aa010c021001200ec0f0834b001a0ef404280af016e149c00b880500060a3c0128597002e00340018009008a096c0028211038a3a140f9831101ca2e12012c00900760d2c00b8021015e02dc0f0852705560734002825d0375008601d81e10696021405b8747002e0024022800504ba473200bc00d00120d2c1d7401383a228a2006c6590006002401d80770bd6003403c83a500c602142cb8013004214041ee831302660a241778343002e480405a40138076018c0018019015a0aec09d83dd0105003603b8003003204ac004803b026202141b380cb0b9e160c00685ed11ce24848aa835505260a5468f8013015a016405b87a70d2a0f8c0fc86490f020514a7a40138256000c0988367001a0d5414a807700123f9407a94c3051d00360658077007602140bc85eb0006002427c8501016608940ef8029014604ec040828f05a61b0c0568dd703d20a7415e8576800700ec00680ad05f60c1c00486bb004a02bc1b088af0076000c1d7809f012614d407f840906ee05940ac81e08007003400486bb004a0c1c09882fb06c20a5c2ed803b0026000c127825d010a08441758117225a059c07f82bb03120ab4112805301962c1c110812b075a172c649401380121aec01f8360801b002435d8361001a004c026803f839600fc07f83d5081100fe004803b0c9a08940f1803e809b004c00682fb00121aec01280af06c222bc14b85db0076000c127825d010a18bc10884c505d613f40ba816707d603d429a86bf009a0ab4324864d0682007c11a80e9055d004e00680090d76009417d8361115e0a5c2ed803b0026000c12e8085042213141758117225a13f40b383eb0a6a1afc324864d044a0d041ee808680271aec122803b00121aec012800d015e176c1e680850132096417d83070c0a124c69588fd05a6028c0af923f0b72096c74f400d80121aec1de83af05f60d8401d800d031a027c049853501fe10241f582eb03ce05940db811107ba083a006c03b00121aec0128085075e00340f0804506c21aec2ed80090006097408b8c8d17b500361b08009007605ac05c81be801300ec27681f50012004c0068361225a0c1c17d813106ce07aa006c03b001a0fcc0318013001202b425e81f5016e02bc00c81fb011a3aac7528051028d023601d800d016e002400983f3003207ec05681f50976003c27681e1061a323404680fb02562ecc127800717b605441c685c709c607ac08a920503223be2046c0ad0512023409541fb80c602b427686590216020c1d88288811b00640468151071a196c27181eb03ef0c2409841f5810a00ea043c1eb03ae2d2c0438ab483d7045406480cb160e02cc6c8822081ff03fc179402180420bca0f4c40705e501f603e82f280eb01d4179404380860bca030c06105e504be09782f283cb0ffc17940e781ce0bca0f1ca3d05e5077e1cd82f2836706cc17941dd871e0bca0ecc2f705e5070e1c082f2814b0294179418da6720bca0c0c18d05e505d610482f282cb0774179416383860bca076c0ed05e5055e0ab82f282ab0b0c179415389a60bca0a5c75d05e5051630182f282872184179414194d20bca09ecc6305e504ee70a82f2827316ec17941338b0e0bca092c6ab05e504668fc82f2822f40d41794113a2020bca087c81b05e5043640b82f282171c2c17941058e120bca07dc70305e503d637f82f281e71bec17940eb8dc20bca04fc6d705e5026e36a82f281271b7417940798cc60bca00bc70505e5002600684bd0076127400480170f820d8416e809305e60494385806305163b2c03c8eaa81270bcc1b082dd0f82003425e803b093a049403183f11d4a0c7476480798576419411b4017807600340048085097a02dc057801905e614140928063002e196432d813103be08ac028c59718ee31d40858795037e2ed493f852f01d5005e03184ed01060aec755870b1d4900260068009003202dc01d81e105e60494186807901d2005c3858703055e093c5d94017801a02dc057830b120d00261f98017025600b400680b7007604e41868bb300120bcc331870b01360142004c65900be13b401d82730012141404182bb01e9005e00b800d016e00ec12783f302720c34157827b05e61c0c0ef82e30262196c0868fea802f003405b803b009601e41f9400d8076003435c809f05e604941fc809302de05a40f4829b002e2ed2049c03b05e6049400686b900c6141404f816f03ce18e41b08019015a05a4049810a815b0adc15d8114813f003c00686b9200600cc01d40998eb60d82019c08517b60782006c3f3001a004e28282f2801b00ec031808503c2026400c8033001e13b411c86b320062f6c00681451a2a04c432d808303ae242a006c063010a07840bc80ad0026003403c809e815b018c04281e102f205ec04fc1a1003213b4098828f0cb6061c04140998066003c35d85db099a02640b44033801e00ec01986bb06c2128c09e90031b260a5c3a887490826027c13b80f307d2078204fc00f00661aec2ed924920060d8401d839d02d2043c0f0407783c200ea019c00f007601dc0198057015a)))) (q (q (ReplayFast.packedGroup 6 0x44fc271814f052500f6000800900162c84596800d018a00f406880dd01ae2abc1df86cd00ea24cc49a88c911da0b440bc803f014e0c8c27a8768807f0004a179317063d00f600080090251002e00080090016037c19e400b858a002409a8137005e002a00bc18306dd002e00082d1008a0cf2004c00d001600241628017026a1f9401284fb000f076c2008006802f002c00480db01aa1f9400680170262009e0b0822c802f0d9c00640098016002400681cf14f5002e00485cd001a002c06e8b6d0256005c59c802715be1ecc27d85810f9d005e06e8d23058a014c1b88135005e2e82005c00d002e002c16280df00a6348c017803d04ae23940ea90e5007e01160348054807f23e450b8ba1077e1b1403a403d81be0b1407e85c50932241a005c017001200345588b39077e002c013808901ae00f451281790646053401b80a7003e2cbc0ad8293101a0d740bf8018807b07540064027801a0094471400b80122ce40068ab1077e005c2e684fb04ae239444a90e500ea1b14013812b0b4604c4183801900160e3411881ee804f000427d800d077e173496e81d5144a009c01e8ade804f04ac8e585a30261005e2f580090b9a003400b80df01ae2ac44b9897116720efc0138327025606143d9803f09f6160412b92bb0b462394473876b0ee21dcc098889521ca2484183807500321b241c69349278e1a4c30e816911ea08c4a11888f07060df430281a71342511c31f8737165d00fe006837f0036084c47140278012005c06f8b39001a2ac41df8adf007a0dfc00d8213004d00f63ba85cd09f6160495d812a802f00040048135058a0dfc59c801715be085c3ba81790079005e09a82c515620dfc12b88e521ca23a445d858100ae017c2768d230bd61734095818524ee168c0dd8555026216d42e085c70116118422f80c3165e196420f858f1f2e261c5fa400b9dfa2b7c0958185071a06ec0d181ec80130034004803f008a002c062801700ae017c09a837f0b02095c47488bb276613c48be88e521ca00240068b6d0256350c0238d0911f1011e062813506fe095c4738921001a04c418380190f5a0e349a493c70e5a1a4c255816901420dd414c82150181011600487e4802f00243f2800d0012005c01fc1d5007d005e0d7848f0b9a13c404e800d0012002c062801706fe095c47388bf0962239444a8581025a2db40958d43016202ac48381a3008e0064183832c802f011409b81d50fca00bc093803e80170024278800d00a20dfc0ea87e5007e0374783840306c5002627885cd00120314028837f0426006c04e800b0bda15242c191d10262231400b88bf095d002e02884f10b9a239447388c3117e474481f8441083e013a004c4f1091e13442e6800d004a160412b80510886239447388e9112a230c87288bf11be22ec26c8045009a40fc258841f08421a4c004812d00ce018c0bc8bdb038204ac0d183ad008e006418383df0262042c684835116862bac89683e300162af2023c7ad071a4fdc1c18333008e0caa033c1cf0019018e53e8da10b2202c405583568013160402b816f00be01bc034917d00aa196432d83f1039e04c400c8a8714fa34641a4800914e10136012825711d222ec46f88e71242110c2c084f10b9a003404e805700be01bc034917d2766022c02a841f09560fc40e78019150e29f49ed8349072101162c08135013a018a012c37f06050036000804d0a6e0a5406585df0b9a019c0c58025016600342478045045201b411087751332045406e812b036a016416f87b3034624bc4a392ba80db019c1848131009a0cfa022c0250166032c0068067009a00ac1848194805700040d78537091e032c2e685df052a0884015877509d204c418380190f56437c0548933126a151c2a488c911b606c48e840258002019c065804d052a14dc1628045045213a4098830702ae009400c8221005613ec2c0807e808b019c026817901be014c0228339042d019e033804d0325018e12b88e91176239c45f88e5118613ec2e6848f00a248c425880c50d8a1a4c09b893f075d016686a812a80a3047470d404d809a04c4028812b030a01641108399022a032c00085370b9a168c00684fb01be06ec2e284ed01f901660008051030a14dc46582ff298604941f3818101961b1407980f5018e0a940e080b3011e05a40628c8d000a06b40e14051809a102c098404d800214dc18380cb054a006409587ad00a208a4078804d2396084c18482570442067c47285e100fa02ca026c229009a032a028c0010a6e032c095818500860884028825711ca230c872805901660b1492280df00a60b4c09a8d23296e00bc1764059800214dc5f78e1b12960452029c2c507910146000804304420c1c1bf805303ca04dc05980bd01ba0142029c001044201ac038835f024e02cc05e80518d9a0452026c1c900cd0036000800c808b037c0b1403f942e37bc518403b84260e9405f8016804b084c0f2402182460e4a00bc3a503850036170853680170a4c13f812102a20e2c08680b30d9a0882004c59702fa06740f940018012000402c40038016033a000c03b010a00ec0018009001a0d2c05b81e10002050c3a34001815e000401d801700060dc41ee8021032e07840bb806d016e0dba001c0010076000c1ee8021015e02dc042817b00da065c0bb836f03c1000e01080010012) (q (ReplayFast.packedGroup 6 0x47440d180c50065004600d80090006004c472801d0d8a004200ec001044214dca3880178f6604aa009c0090196000c11085a902562c1c86a86e90529004600480030442004402c82948023239c00883e301c604ac00088c3001214dc06585cd091e006c00580a3000608842f180050f66004c06291d1088215242aa84d504ca09b495d81a3032e4b741b9832f03ba05c2009c3e3238240ac0d1819711b2315467781091b85002e0008005001214dc06581e104ae239446190e5002602cc2478cf90046002a009c003001208841b8812b01de435496483e30529002e00080090a6e032c12b88e521ca00140f0801b00060884028800b018a2c1c09590d5052a003636891c10b6a14fa005c1032935002600280850016002400f800316960efc0138367002d002e00f851d0002003400f8b25000a002c2798b310026006c00a82f902610056000817d0052179c18383a500420ba43be9095006a18fc7aa853c8027007c00280a30025002e0008015003e002c5988029001a046400281e10bd6002415c826b00063f946e2828f010a028c0bc83890aee06cc11285dd04020f3c7c84015803e002c5988029001a048c1d2802105d200d400480050572007c00681e11b8a17ac00a85770efa1472005c0010012007c0018b4b077e2c940058004801b0004004801f00062d2c1df8b25000a13b400680411662002e3668d4b0aaa002a006c005010a0004006800505aa005e1ac800503c205e40988597001209ac0018293034243d4a46826f0062096c3be86b0801b007c0068b3b000a006c0f0817906ba27dc149400d801a000400f800316962c9400483bf04ce10842e884ed12f625e400282b91a12083403a85a50f621ebc3658017173e2fc446982431181005e00787330e6a23d4453839706d90036000801f164a001449888bb12050026004801f156900260008005003e000c0f08b4b010a04ac0bc83b500120064189800d002e066c202833b05e2046c080801d05ae0c5c1ec401d80020bf417882d5020203bc16b40178b2e164409880f71675003600081e1010a05e40669359005e00dc00e8107033203bc16a80a28013000400f80031696001409583b5060e04c48f98931117607840428b2506ba0a4c896831712062cea001c01b03ee000400480070256006c0bc800d000a1e2c00b83e7024a0244a6188cb038242fc00c80fb000605ec9ac838d0831007e0eb800480370214002400d801a005e003804304a100360008537000a002407c8007008604c4065858325ca239446181250122032405992a50d8a530a004c00503c200240878131001a0a4c0a081a4801b001400b813f0019005e00083e91022002400280eb0b8e06ac0d488130ac215c43bf87830022054c09c9359005e00e401b812f005a05b41d7862b07ad00361f481bc8013001c089813d07d2482a003c1e1000b00340028007021e0d1a003c1870019001600b87e50012005c53f81950012001401d8007001a2d2c00b8a7f0782006c0128ab5004e036c06a801f1b422cec18391cb02c2006457189370525009e0008b251662366c22186cd0015009600080050076006c00680091696005c53f83c1164a001c06280e101a603645988d9b003e123c2218e1b02ee368400588c5118e232459d86c5117e410c45d89330ba215ec51b8421029a12b422e81990d2619642cb8025051e0f42002c0010076006c004801714fe2c9400380c500be012c01e84e90262009c02480e101a62cc400f8161116e029459d800517ee057483c4027800200245a5801714fe00f42748131060e00643d580070096006c00683c1164a37c459880d5004d00f600b87e48077005c02d8001003600340048b4b002e29fc5928007018a0fbc1628b311c36232449981c71452009400c83671a3204c48e58ae2804b0c1c0958d090261008e36280108037002400b8a7f001a13a4098803b26d9005e0008009164a2d2c00380c5001a037c06880dd01ae2cc455a848f077e1b3403a89331192137470d84ed002e02c400f92b10002001c0628009164a037c5988b4b001a037455a83bf0d9a01d449988c91c36006c149835b068a0d745148ae3079604c200dc00701ae0344004801f001a0374160815b16fd005e00d821316fd001e0048b4b00120034003802316da00f40008023001a2db4571812b21aa24bc49a85e30eea00941bf893311922c9400b8b3124621b143d980570162004405589070b6a068c5ce834516760a4c271834e807b0ce41a7402580022db4571801716622c940068137067228a40b980251b36110c2c48837073e100c6e14025826e04d401781268047000400b8b310a062c9455a803d00321eac6f88024802f0b140298135005e060c00b81bb0b8a008a01ec00d060e0d1a012c37f026a04dc01780ab00d602ea003c007001a09c41d44007800200340048b2514fe4db42748131007a00946cd8597000e00fc096834d06b2061c5718293020a042c877805d212900fe8e5851c800f001c09a403d858a0dc41d58135026e1264017806901ce0584052815503e1002ea54807480130004004833d000200241688001007a00240058b21165a05e401281c102560eb43d9803f07321f64557403f80020024596803d02f204ac3d98bdb034616d4012858100162c8427a800d042e2b7419c90d50f9e04dc497942f001e) (ReplayFast.packedGroup 4 0x6439690c5173e003c0a88bc5160d003600080110016010400485370196095c47290e5112a000c1108371001a0c1c2cb80190f56001c0bc812b01de435404a829507c60b947158d89029613ac0d182bf04621d8c0a88384801b0004008800b0082002429b80cb04ae239c82188e521ca000c11080050262004c00c862123c22c1c00781e101de003416f40138002000c00482210eda0dc4008800b008214dc06585cd0b02001c09580ef25760b7c1d6806100c90046000800901f20012005c001000600241108537000a002c08a80110166032436693f311ca032c05e8e4d060e160c09840118002002400581150036000c1108537000a032c00882570b02239447388e921ca410c49088bb00260c1c00c8efd052a04ac93b855504aa07cc39690c5173e05443ab8b068027000400480cb0a6e173400581150006004c11040118002002429b80cb0b9a002c08a800304420044009c1310b4604aa008c0010012032c29b801b000a07840bc80290232004497288e521ca028c005811500060884183801500323bf414a40118052002406585e70b0615e40988b07004206e4482400b801200140058011016600a407681e0802300140f08001001214dc24780030442178c0028011125e24cc49a88c911da032c2e68e4d0256151c2a487b311ae))) (q (ReplayFast.packedGroup 2 0x14dc0028d4b0a96032a003c0010012001c0a48185001a0044005800501960b54039801b0dd20c5c051819923962c1c149814d1a6604c2006c005010a04ac0008009001a0454008800b008214dc065825711d222ec47389212086239487285cd0b02000c110800521aa49dc2d182950aaa04c412a830703e6) (q (ReplayFast.packedGroup 1 0xac2e68229002e04ac86a83c7125e24cc0e992bb1192151c2a488d723a2068c06281b4800f00240018007022a0b4c00080030012088400680b30d9a) (ReplayFast.packedGroup 0 0x80090a6e000c1108005001a02cc00382950eea123c00885e30196)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35244 : (runProg 6 (evenMask 217) (s35244,get4 s35244 0) p35244).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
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
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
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
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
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
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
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
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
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
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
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
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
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
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [40, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [54] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 30] [40] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h14 h16 h20 h22 h28 h56 h64 h78 h81 h84 h88 h92 h93 h112
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s35244 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3242,Z7776,(R u1 Z4 1)⟩,⟨(R (R Z984 u81 81) u84 84),(R Z4864 u56 56),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R u28 (R u16 Z1637 16) 28),Z5685,(R u28 (R u16 Z1637 16) 28),(R u28 (R u16 Z1637 16) 28)⟩,⟨(R u113 Z2508 113),Z6577,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z194,Z3548,Z194,Z194⟩,⟨Z1160,(R (R (R Z5069 u14 14) u56 56) u78 78),Z1160,Z1160⟩,⟨Z1884,Z5996,Z1884,Z1884⟩,⟨(R u113 Z2712 113),(R Z6781 u88 88),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u16 Z355 16),Z3817,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1325,(R (R Z5148 u14 14) u78 78),Z1325,Z1325⟩,⟨Z2067,Z6176,Z2067,Z2067⟩,⟨Z2872,Z7098,Z2872,Z2872⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4180 u14 14) u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1489,(R (R Z5420 u22 22) u93 93),Z1489,Z1489⟩,⟨(R u43 Z2247 43),Z6390,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u107 Z3041 107),(R Z7482 u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨Z35,Z3301,Z35,Z35⟩,⟨(R u20 Z1002 20),(R (R Z4912 u14 14) u78 78),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1742,(R Z5751 u93 93),Z1742,Z1742⟩,⟨(R u49 Z2529 49),Z6618,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z269 u14 14),Z3601,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1189,(R (R (R Z5100 u14 14) u22 22) u78 78),Z1189,Z1189⟩,⟨Z1950,(R Z6028 u64 64),Z1950,Z1950⟩,⟨Z2762,(R Z6822 u88 88),Z2762,Z2762⟩⟩,⟨⟨(R u16 Z371 16),Z3874,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R Z1357 u92 92),(R (R Z5165 u14 14) u78 78),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2102,Z6218,Z2102,Z2102⟩,⟨(R u113 Z2924 113),(R Z7201 u64 64),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R Z4496 u112 112),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1563,(R (R Z5489 u22 22) u112 112),Z1563,Z1563⟩,⟨(R u45 Z2306 45),Z6432,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3101 u92 92),Z7534,(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3328,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1078,Z4969,Z1078,Z1078⟩,⟨Z1784,(R (R Z5828 u56 56) u112 112),Z1784,Z1784⟩,⟨(R u49 Z2586 49),(R Z6670 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3675,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1255,(R (R (R Z5116 u14 14) u78 78) u93 93),Z1255,Z1255⟩,⟨Z1987,Z6074,Z1987,Z1987⟩,⟨Z2783,Z6870,Z2783,Z2783⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4052 u14 14) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1410 u92 92),(R (R Z5181 u14 14) u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2204,Z6322,Z2204,Z2204⟩,⟨Z2973,Z7400,Z2973,Z2973⟩⟩,⟨⟨(R Z775 u80 80),Z4739,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1582,Z5550,Z1582,Z1582⟩,⟨(R u109 Z2324 109),(R Z6468 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3158,(R Z7641 u88 88),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3463,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R Z1142 u88 88),Z5030,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1862,Z5956,Z1862,Z1862⟩,⟨Z2662,(R Z6706 u64 64),Z2662,Z2662⟩⟩,⟨⟨Z336,Z3739,Z336,Z336⟩,⟨(R u28 Z1309 28),(R (R Z5132 u14 14) u78 78),(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨Z2032,(R Z6122 u88 88),Z2032,Z2032⟩,⟨Z2822,(R Z6973 u88 88),Z2822,Z2822⟩⟩,⟨⟨Z499,(R (R (R Z4132 u14 14) u22 22) u78 78),Z499,Z499⟩,⟨(R u28 (R u20 Z1428 20) 28),Z5225,(R u28 (R u20 Z1428 20) 28),(R u28 (R u20 Z1428 20) 28)⟩,⟨(R u107 Z2229 107),(R Z6354 u88 88),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2994,Z7438,Z2994,Z2994⟩⟩,⟨⟨Z883,(R (R (R Z4764 u14 14) u56 56) u78 78),Z883,Z883⟩,⟨Z1608,Z5588,Z1608,Z1608⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6504,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3200,(R Z7674 u88 88),Z3200,Z3200⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3255,(R Z7786 u64 64),(R u1 Z18 1)⟩,⟨(R u20 Z990 20),(R Z4885 u56 56),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R (R (R Z1672 u80 80) u88 88) u92 92),(R Z5711 u93 93),(R (R (R Z1672 u80 80) u88 88) u92 92),(R (R (R Z1672 u80 80) u88 88) u92 92)⟩,⟨(R u113 Z2513 113),Z6586,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3557,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1164,(R (R (R Z5088 u14 14) u22 22) u78 78),Z1164,Z1164⟩,⟨Z1888,Z6005,Z1888,Z1888⟩,⟨(R u113 Z2719 113),Z6788,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z359,Z3830,Z359,Z359⟩,⟨Z1339,(R (R (R Z5152 u14 14) u78 78) u112 112),Z1339,Z1339⟩,⟨Z2081,Z6184,Z2081,Z2081⟩,⟨Z2880,(R (R Z7117 u64 64) u88 88),Z2880,Z2880⟩⟩,⟨⟨Z559,Z4220,Z559,Z559⟩,⟨Z1519,(R (R Z5439 u22 22) u56 56),Z1519,Z1519⟩,⟨(R u43 Z2251 43),(R Z6398 u64 64),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3047,Z7498,Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3311 u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u28 (R u20 Z1006 20) 28),(R (R (R Z4916 u14 14) u78 78) u112 112),(R u28 (R u20 Z1006 20) 28),(R u28 (R u20 Z1006 20) 28)⟩,⟨Z1756,(R Z5764 u56 56),Z1756,Z1756⟩,⟨(R u113 Z2549 113),(R Z6628 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z273 u14 14) u22 22),Z3613,(R (R Z273 u14 14) u22 22),(R (R Z273 u14 14) u22 22)⟩,⟨Z1193,(R (R (R Z5104 u14 14) u78 78) u93 93),Z1193,Z1193⟩,⟨Z1961,Z6044,Z1961,Z1961⟩,⟨Z2770,(R Z6827 u88 88),Z2770,Z2770⟩⟩,⟨⟨Z383,Z3879,Z383,Z383⟩,⟨(R u28 Z1361 28),(R (R Z5169 u14 14) u78 78),(R u28 Z1361 28),(R u28 Z1361 28)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6230 u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2937 113),Z7239,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u109 Z657 109),Z4592,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R Z1570 u78 78) u93 93),Z5514,(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R u45 Z2311 45),Z6442,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3105,(R Z7545 u64 64),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3372,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1093 u81 81) u93 93),Z4988,(R (R Z1093 u81 81) u93 93),(R (R Z1093 u81 81) u93 93)⟩,⟨(R u107 Z1818 107),(R (R Z5843 u56 56) u112 112),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2603 113),Z6680,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z310,Z3684,Z310,Z310⟩,⟨Z1279,(R (R Z5120 u14 14) u78 78),Z1279,Z1279⟩,⟨Z1992,Z6086,Z1992,Z1992⟩,⟨Z2802,Z6874,Z2802,Z2802⟩⟩,⟨⟨(R u65 Z449 65),Z4072,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u28 Z1416 28),(R (R (R Z5185 u14 14) u78 78) u112 112),(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨(R u43 Z2212 43),Z6330,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2979,(R Z7410 u64 64),Z2979,Z2979⟩⟩,⟨⟨(R u16 Z784 16),(R (R Z4751 u14 14) u78 78),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1586,(R Z5555 u56 56),Z1586,Z1586⟩,⟨(R u109 Z2328 109),(R Z6476 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3179 u64 64),(R Z7654 u88 88),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨Z172,Z3491,Z172,Z172⟩,⟨(R Z1147 u88 88),(R Z5048 u112 112),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1867,Z5970,Z1867,Z1867⟩,⟨Z2671,Z6713,Z2671,Z2671⟩⟩,⟨⟨Z343,Z3760,Z343,Z343⟩,⟨Z1313,(R (R Z5136 u14 14) u78 78),Z1313,Z1313⟩,⟨Z2047,Z6138,Z2047,Z2047⟩,⟨Z2831,(R (R Z6981 u64 64) u88 88),Z2831,Z2831⟩⟩,⟨⟨(R Z506 u78 78),(R (R (R Z4148 u14 14) u78 78) u93 93),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u28 Z1432 28),(R Z5253 u112 112),(R u28 Z1432 28),(R u28 Z1432 28)⟩,⟨(R u107 Z2234 107),Z6366,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2998,Z7442,Z2998,Z2998⟩⟩,⟨⟨Z928,(R Z4769 u22 22),Z928,Z928⟩,⟨Z1618,(R Z5638 u112 112),Z1618,Z1618⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6514,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3207,(R Z7680 u88 88),Z3207,Z3207⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3262,(R Z7796 u64 64),(R u65 Z23 65)⟩,⟨(R u28 (R u20 Z994 20) 28),(R Z4899 u56 56),(R u28 (R u20 Z994 20) 28),(R u28 (R u20 Z994 20) 28)⟩,⟨(R (R (R Z1676 u80 80) u88 88) u92 92),(R Z5716 u93 93),(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R (R Z1676 u80 80) u88 88) u92 92)⟩,⟨(R u113 (R Z2521 u81 81) 113),(R Z6600 u64 64),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3581,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1168,(R (R (R Z5092 u14 14) u22 22) u78 78),Z1168,Z1168⟩,⟨(R u109 Z1918 109),Z6010,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2731,Z6795,Z2731,Z2731⟩⟩,⟨⟨Z363,Z3849,Z363,Z363⟩,⟨Z1343,(R (R Z5156 u14 14) u78 78),Z1343,Z1343⟩,⟨Z2088,Z6198,Z2088,Z2088⟩,⟨(R Z2889 u88 88),Z7142,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u28 (R u16 Z582 16) 28),(R Z4340 u22 22),(R u28 (R u16 Z582 16) 28),(R u28 (R u16 Z582 16) 28)⟩,⟨Z1532,(R Z5473 u22 22),Z1532,Z1532⟩,⟨(R u107 Z2272 107),Z6406,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u28 Z3068 28),(R Z7506 u88 88),(R u28 Z3068 28),(R u28 Z3068 28)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3315 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1042,(R (R Z4920 u14 14) u78 78),Z1042,Z1042⟩,⟨Z1772,(R (R Z5779 u56 56) u112 112),Z1772,Z1772⟩,⟨(R u113 Z2553 113),Z6638,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z285,Z3637,Z285,Z285⟩,⟨(R Z1198 u88 88),(R (R Z5108 u14 14) u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1967,Z6052,Z1967,Z1967⟩,⟨Z2775,Z6837,Z2775,Z2775⟩⟩,⟨⟨(R Z401 u80 80),Z3883,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1397,(R (R (R Z5173 u14 14) u78 78) u112 112),Z1397,Z1397⟩,⟨Z2171,Z6300,Z2171,Z2171⟩,⟨Z2959,Z7257,Z2959,Z2959⟩⟩,⟨⟨(R u16 Z726 16),Z4628,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1574,(R Z5527 u112 112),Z1574,Z1574⟩,⟨(R u109 Z2315 109),(R Z6450 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 Z3119 45),(R Z7570 u88 88),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3378,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1128,Z5012,Z1128,Z1128⟩,⟨Z1833,(R Z5858 u56 56),Z1833,Z1833⟩,⟨(R u113 Z2614 113),(R Z6688 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z328,Z3710,Z328,Z328⟩,⟨Z1296,(R (R Z5124 u14 14) u78 78),Z1296,Z1296⟩,⟨Z1996,Z6096,Z1996,Z1996⟩,⟨(R Z2810 u56 56),Z6895,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z475,Z4092,Z475,Z475⟩,⟨(R u28 Z1420 28),(R (R (R Z5189 u14 14) u56 56) u78 78),(R u28 Z1420 28),(R u28 Z1420 28)⟩,⟨(R u43 Z2217 43),Z6338,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2985,(R Z7425 u88 88),Z2985,Z2985⟩⟩,⟨⟨(R u16 Z794 16),(R (R Z4756 u14 14) u78 78),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1590,(R Z5567 u112 112),Z1590,Z1590⟩,⟨(R u45 Z2334 45),(R Z6484 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3185,(R (R Z7659 u64 64) u88 88),Z3185,Z3185⟩⟩⟩,⟨⟨⟨Z180,Z3517,Z180,Z180⟩,⟨Z1151,(R (R Z5061 u14 14) u78 78),Z1151,Z1151⟩,⟨Z1875,Z5978,Z1875,Z1875⟩,⟨(R Z2679 u84 84),(R Z6730 u64 64),(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨Z347,Z3765,Z347,Z347⟩,⟨Z1317,(R (R (R Z5140 u14 14) u78 78) u93 93),Z1317,Z1317⟩,⟨Z2051,Z6150,Z2051,Z2051⟩,⟨Z2836,(R Z7008 u64 64),Z2836,Z2836⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4161 u14 14) u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1468,(R Z5266 u93 93),Z1468,Z1468⟩,⟨(R u107 Z2238 107),Z6374,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u43 Z3011 43),Z7456,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R (R Z933 u81 81) u84 84),(R Z4804 u22 22),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R Z1622 u93 93),(R Z5648 u56 56),(R Z1622 u93 93),(R Z1622 u93 93)⟩,⟨(R u49 Z2492 49),Z6522,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3211,(R Z7704 u64 64),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3294,(R Z7814 u64 64),(R u65 Z28 65)⟩,⟨(R u28 (R u20 Z998 20) 28),(R (R Z4908 u14 14) u78 78),(R u28 (R u20 Z998 20) 28),(R u28 (R u20 Z998 20) 28)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5729 u93 93),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2525 49),Z6610,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3595,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1185,(R (R (R Z5096 u14 14) u22 22) u78 78),Z1185,Z1185⟩,⟨(R u109 Z1931 109),Z6018,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R (R Z2757 u22 22) u56 56),(R Z6805 u64 64),(R (R Z2757 u22 22) u56 56),(R (R Z2757 u22 22) u56 56)⟩⟩,⟨⟨(R u16 Z367 16),Z3861,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1353,(R (R (R Z5161 u14 14) u56 56) u78 78),Z1353,Z1353⟩,⟨(R Z2097 u112 112),Z6208,(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨Z2893,(R Z7166 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R Z613 u80 80),Z4396,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R Z1545 u14 14) u22 22),(R Z5482 u22 22),(R (R Z1545 u14 14) u22 22),(R (R Z1545 u14 14) u22 22)⟩,⟨(R Z2294 u112 112),Z6422,(R Z2294 u112 112),(R Z2294 u112 112)⟩,⟨Z3089,(R (R Z7511 u64 64) u88 88),Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3322,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1067 u22 22),Z4934,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1779,(R Z5803 u56 56),Z1779,Z1779⟩,⟨(R u113 Z2557 113),Z6654,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3653,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1209,(R (R Z5112 u14 14) u78 78),Z1209,Z1209⟩,⟨Z1982,Z6060,Z1982,Z1982⟩,⟨Z2779,Z6857,Z2779,Z2779⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R Z3980 u14 14) u78 78),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1404,(R (R Z5177 u14 14) u78 78),Z1404,Z1404⟩,⟨Z2178,Z6314,Z2178,Z2178⟩,⟨Z2968,Z7281,Z2968,Z2968⟩⟩,⟨⟨Z767,(R (R Z4733 u14 14) u78 78),Z767,Z767⟩,⟨Z1578,(R Z5539 u93 93),Z1578,Z1578⟩,⟨(R u109 Z2320 109),(R Z6460 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 Z3139 109),Z7602,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3415,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1138,(R Z5016 u112 112),Z1138,Z1138⟩,⟨Z1853,(R Z5869 u56 56),Z1853,Z1853⟩,⟨Z2628,Z6696,Z2628,Z2628⟩⟩,⟨⟨Z332,Z3722,Z332,Z332⟩,⟨(R (R Z1305 u81 81) u93 93),(R (R Z5128 u14 14) u78 78),(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,⟨Z2017,Z6112,Z2017,Z2017⟩,⟨Z2818,Z6915,Z2818,Z2818⟩⟩,⟨⟨(R Z485 u14 14),Z4116,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R u28 (R u20 Z1424 20) 28),(R Z5210 u22 22),(R u28 (R u20 Z1424 20) 28),(R u28 (R u20 Z1424 20) 28)⟩,⟨(R u43 Z2225 43),(R Z6346 u64 64),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2989,(R Z7432 u88 88),Z2989,Z2989⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4760 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1604,(R Z5578 u112 112),Z1604,Z1604⟩,⟨(R u109 Z2361 109),(R (R Z6492 u64 64) u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3191,(R Z7667 u88 88),Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3525,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1155,(R (R Z5065 u14 14) u78 78),Z1155,Z1155⟩,⟨Z1879,Z5986,Z1879,Z1879⟩,⟨(R u49 Z2688 49),(R Z6747 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z351,Z3811,Z351,Z351⟩,⟨(R u28 Z1321 28),(R (R (R (R Z5144 u14 14) u56 56) u78 78) u93 93),(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨Z2058,Z6160,Z2058,Z2058⟩,⟨Z2867,(R Z7083 u88 88),Z2867,Z2867⟩⟩,⟨⟨(R u107 Z545 107),(R (R (R Z4169 u14 14) u78 78) u112 112),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1477,(R Z5304 u112 112),Z1477,Z1477⟩,⟨(R u43 Z2243 43),Z6382,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u107 Z3031 107),Z7474,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z979,Z4830,Z979,Z979⟩,⟨Z1627,(R Z5662 u93 93),Z1627,Z1627⟩,⟨(R u49 Z2502 49),(R Z6530 u64 64),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R Z3236 u64 64),Z7728,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3244,Z7777,(R u1 Z5 1)⟩,⟨(R (R Z985 u81 81) u84 84),Z4866,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R u16 Z1639 16),(R Z5700 u112 112),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u113 Z2509 113),Z6578,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3550,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1161,(R (R Z5070 u14 14) u78 78),Z1161,Z1161⟩,⟨Z1885,Z5998,Z1885,Z1885⟩,⟨(R u113 Z2713 113),Z6782,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z356,Z3818,Z356,Z356⟩,⟨Z1326,(R (R Z5149 u14 14) u78 78),Z1326,Z1326⟩,⟨Z2076,Z6178,Z2076,Z2076⟩,⟨Z2874,(R Z7109 u88 88),Z2874,Z2874⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4184 u14 14) u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1490,(R Z5422 u22 22),Z1490,Z1490⟩,⟨(R u43 Z2248 43),Z6392,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u107 Z3042 107),(R Z7488 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3303,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u28 (R u20 Z1003 20) 28),(R (R Z4913 u14 14) u78 78),(R u28 (R u20 Z1003 20) 28),(R u28 (R u20 Z1003 20) 28)⟩,⟨Z1745,(R Z5752 u93 93),Z1745,Z1745⟩,⟨(R u49 Z2530 49),Z6620,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z270 u22 22),Z3602,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1190,(R (R (R Z5101 u14 14) u22 22) u78 78),Z1190,Z1190⟩,⟨Z1955,Z6032,Z1955,Z1955⟩,⟨Z2764,(R Z6823 u88 88),Z2764,Z2764⟩⟩,⟨⟨Z372,Z3875,Z372,Z372⟩,⟨Z1358,(R (R Z5166 u14 14) u78 78),Z1358,Z1358⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6220,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2928 113),Z7206,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z618,Z4508,Z618,Z618⟩,⟨(R (R Z1566 u78 78) u93 93),(R (R Z5503 u22 22) u56 56),(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨(R u45 Z2308 45),Z6434,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3102 u92 92),Z7536,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩⟩,⟨⟨⟨Z87,Z3331,Z87,Z87⟩,⟨(R (R Z1089 u81 81) u93 93),(R Z4975 u56 56),(R (R Z1089 u81 81) u93 93),(R (R Z1089 u81 81) u93 93)⟩,⟨(R u43 Z1789 43),Z5835,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2587 49),Z6674,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3680,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1275,(R (R Z5117 u14 14) u78 78),Z1275,Z1275⟩,⟨Z1988,Z6078,Z1988,Z1988⟩,⟨Z2785,Z6871,Z2785,Z2785⟩⟩,⟨⟨(R u65 Z437 65),Z4056,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1411 u92 92),(R (R Z5182 u14 14) u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2205,Z6324,Z2205,Z2205⟩,⟨Z2975,Z7402,Z2975,Z2975⟩⟩,⟨⟨Z776,Z4741,Z776,Z776⟩,⟨Z1583,Z5551,Z1583,Z1583⟩,⟨(R u109 Z2325 109),(R Z6469 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3165,(R (R Z7642 u64 64) u88 88),Z3165,Z3165⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3465,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R Z1143 u88 88),(R Z5042 u112 112),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1863,Z5958,Z1863,Z1863⟩,⟨Z2665,(R Z6708 u64 64),Z2665,Z2665⟩⟩,⟨⟨Z340,Z3756,Z340,Z340⟩,⟨(R u28 Z1310 28),(R (R (R Z5133 u14 14) u78 78) u112 112),(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨Z2043,(R Z6124 u88 88),Z2043,Z2043⟩,⟨Z2823,(R Z6976 u88 88),Z2823,Z2823⟩⟩,⟨⟨Z500,(R (R Z4136 u14 14) u78 78),Z500,Z500⟩,⟨(R u28 Z1429 28),Z5234,(R u28 Z1429 28),(R u28 Z1429 28)⟩,⟨(R u107 Z2230 107),(R Z6356 u88 88),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2995,Z7439,Z2995,Z2995⟩⟩,⟨⟨(R Z908 u22 22),(R (R Z4765 u14 14) u78 78),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1615,Z5595,Z1615,Z1615⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6506,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3202,(R Z7676 u88 88),Z3202,Z3202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3258,(R Z7790 u64 64),(R u65 Z19 65)⟩,⟨(R u28 (R u20 Z991 20) 28),(R (R Z4894 u56 56) u112 112),(R u28 (R u20 Z991 20) 28),(R u28 (R u20 Z991 20) 28)⟩,⟨(R (R Z1673 u88 88) u92 92),(R (R Z5713 u56 56) u93 93),(R (R Z1673 u88 88) u92 92),(R (R Z1673 u88 88) u92 92)⟩,⟨(R u113 Z2515 113),Z6590,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3559,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1165,(R (R (R Z5089 u14 14) u22 22) u78 78),Z1165,Z1165⟩,⟨Z1889,Z6006,Z1889,Z1889⟩,⟨(R u113 Z2720 113),Z6791,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z360,Z3842,Z360,Z360⟩,⟨Z1340,(R (R (R Z5153 u14 14) u56 56) u78 78),Z1340,Z1340⟩,⟨Z2082,(R Z6186 u88 88),Z2082,Z2082⟩,⟨Z2883,Z7125,Z2883,Z2883⟩⟩,⟨⟨Z565,(R Z4236 u112 112),Z565,Z565⟩,⟨Z1520,(R Z5445 u22 22),Z1520,Z1520⟩,⟨(R u43 Z2252 43),(R Z6400 u64 64),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3052,(R Z7501 u88 88),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3312,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u28 (R u20 Z1007 20) 28),(R (R (R Z4917 u14 14) u56 56) u78 78),(R u28 (R u20 Z1007 20) 28),(R u28 (R u20 Z1007 20) 28)⟩,⟨Z1768,Z5766,Z1768,Z1768⟩,⟨(R u113 Z2550 113),Z6630,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z276,Z3620,Z276,Z276⟩,⟨Z1194,(R (R Z5105 u14 14) u78 78),Z1194,Z1194⟩,⟨Z1962,Z6046,Z1962,Z1962⟩,⟨Z2771,(R (R Z6828 u64 64) u88 88),Z2771,Z2771⟩⟩,⟨⟨Z386,Z3880,Z386,Z386⟩,⟨(R u28 Z1362 28),(R (R Z5170 u14 14) u78 78),(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6294,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2942,Z7244,Z2942,Z2942⟩⟩,⟨⟨(R u109 Z659 109),Z4596,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1571 u78 78),(R Z5521 u93 93),(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u45 Z2312 45),Z6444,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u45 Z3108 45),(R Z7551 u64 64),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3373,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1094 u81 81) u93 93),Z4992,(R (R Z1094 u81 81) u93 93),(R (R Z1094 u81 81) u93 93)⟩,⟨(R u107 Z1819 107),(R Z5854 u112 112),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2604 113),Z6682,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z320,Z3688,Z320,Z320⟩,⟨Z1283,(R (R Z5121 u14 14) u78 78),Z1283,Z1283⟩,⟨Z1993,Z6090,Z1993,Z1993⟩,⟨Z2805,(R Z6880 u64 64),Z2805,Z2805⟩⟩,⟨⟨Z455,Z4076,Z455,Z455⟩,⟨(R u28 Z1417 28),(R (R (R Z5186 u14 14) u78 78) u112 112),(R u28 Z1417 28),(R u28 Z1417 28)⟩,⟨(R u43 Z2213 43),Z6332,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2982,Z7412,Z2982,Z2982⟩⟩,⟨⟨(R u16 Z785 16),(R (R (R Z4753 u14 14) u22 22) u78 78),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1587,Z5556,Z1587,Z1587⟩,⟨(R u45 Z2330 45),(R Z6478 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3181 u64 64),(R Z7655 u88 88),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨Z174,Z3495,Z174,Z174⟩,⟨Z1148,(R (R (R Z5058 u14 14) u22 22) u78 78),Z1148,Z1148⟩,⟨Z1869,Z5972,Z1869,Z1869⟩,⟨(R Z2676 u84 84),(R Z6719 u88 88),(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨Z344,Z3761,Z344,Z344⟩,⟨Z1314,(R (R Z5137 u14 14) u78 78),Z1314,Z1314⟩,⟨Z2048,Z6140,Z2048,Z2048⟩,⟨Z2833,Z6990,Z2833,Z2833⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4152 u14 14) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u28 (R u20 Z1433 20) 28),Z5256,(R u28 (R u20 Z1433 20) 28),(R u28 (R u20 Z1433 20) 28)⟩,⟨(R u107 Z2235 107),Z6368,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2999,(R Z7443 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R (R Z930 u81 81) u84 84),(R Z4779 u112 112),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R Z1619 u93 93),(R Z5639 u56 56),(R Z1619 u93 93),(R Z1619 u93 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6516,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3208,(R (R Z7681 u64 64) u88 88),Z3208,Z3208⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3263,(R Z7802 u64 64),(R u65 Z24 65)⟩,⟨(R u20 Z995 20),(R (R Z4904 u14 14) u78 78),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R (R (R Z1677 u80 80) u88 88) u92 92),(R (R Z5721 u56 56) u93 93),(R (R (R Z1677 u80 80) u88 88) u92 92),(R (R (R Z1677 u80 80) u88 88) u92 92)⟩,⟨Z2522,Z6602,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z232 65),Z3583,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1169,(R (R (R Z5093 u14 14) u22 22) u78 78),Z1169,Z1169⟩,⟨(R u109 Z1924 109),Z6012,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2734,Z6797,Z2734,Z2734⟩⟩,⟨⟨(R u16 Z364 16),Z3854,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1350,(R (R Z5157 u14 14) u78 78),Z1350,Z1350⟩,⟨Z2091,Z6202,Z2091,Z2091⟩,⟨(R Z2890 u88 88),(R Z7144 u64 64),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨Z593,(R (R Z4352 u22 22) u112 112),Z593,Z593⟩,⟨(R (R Z1540 u14 14) u22 22),(R Z5474 u22 22),(R (R Z1540 u14 14) u22 22),(R (R Z1540 u14 14) u22 22)⟩,⟨(R u107 Z2276 107),Z6414,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R Z3073 u64 64),(R Z7507 u88 88),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3316 u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1063 u22 22),Z4925,(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1774,(R Z5783 u56 56),Z1774,Z1774⟩,⟨(R u113 Z2554 113),Z6642,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z286,Z3639,Z286,Z286⟩,⟨(R Z1199 u88 88),(R (R Z5109 u14 14) u78 78),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1976,(R Z6054 u88 88),Z1976,Z1976⟩,⟨Z2776,Z6850,Z2776,Z2776⟩⟩,⟨⟨(R Z402 u88 88),Z3884,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1398,(R (R (R Z5174 u14 14) u56 56) u78 78),Z1398,Z1398⟩,⟨Z2175,(R Z6304 u88 88),Z2175,Z2175⟩,⟨Z2960,Z7263,Z2960,Z2960⟩⟩,⟨⟨(R u16 Z732 16),(R (R Z4696 u56 56) u112 112),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1575,Z5529,Z1575,Z1575⟩,⟨(R u109 Z2316 109),(R Z6452 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 Z3121 45),(R (R Z7577 u64 64) u88 88),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3380,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1129,Z5013,Z1129,Z1129⟩,⟨Z1837,(R (R Z5864 u56 56) u112 112),Z1837,Z1837⟩,⟨(R u113 Z2616 113),Z6690,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z329,Z3712,Z329,Z329⟩,⟨(R (R Z1301 u81 81) u93 93),(R (R Z5125 u14 14) u78 78),(R (R Z1301 u81 81) u93 93),(R (R Z1301 u81 81) u93 93)⟩,⟨Z2006,(R Z6098 u64 64),Z2006,Z2006⟩,⟨Z2815,(R Z6900 u64 64),Z2815,Z2815⟩⟩,⟨⟨(R Z480 u14 14),Z4100,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R u28 (R u20 Z1421 20) 28),(R (R Z5190 u14 14) u78 78),(R u28 (R u20 Z1421 20) 28),(R u28 (R u20 Z1421 20) 28)⟩,⟨(R u43 Z2219 43),Z6340,(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨Z2986,(R Z7426 u88 88),Z2986,Z2986⟩⟩,⟨⟨(R u16 Z795 16),(R (R (R Z4757 u14 14) u78 78) u93 93),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1591,(R Z5568 u56 56),Z1591,Z1591⟩,⟨(R u45 Z2335 45),(R Z6486 u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3186,(R Z7661 u88 88),Z3186,Z3186⟩⟩⟩,⟨⟨⟨Z182,Z3521,Z182,Z182⟩,⟨Z1152,(R (R (R Z5062 u14 14) u78 78) u93 93),Z1152,Z1152⟩,⟨Z1876,Z5980,Z1876,Z1876⟩,⟨(R Z2680 u84 84),(R Z6736 u88 88),(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨Z348,Z3769,Z348,Z348⟩,⟨(R u28 Z1318 28),(R (R (R Z5141 u14 14) u78 78) u93 93),(R u28 Z1318 28),(R u28 Z1318 28)⟩,⟨Z2053,Z6152,Z2053,Z2053⟩,⟨Z2837,Z7025,Z2837,Z2837⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4163 u14 14) u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1469,(R Z5267 u93 93),Z1469,Z1469⟩,⟨(R u107 Z2239 107),Z6376,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u43 Z3016 43),Z7459,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R Z934 u81 81),(R Z4805 u22 22),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1624 u93 93),(R Z5653 u93 93),(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨(R u49 Z2494 49),Z6524,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R Z3232 u64 64),Z7706,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3295,(R Z7816 u64 64),(R u65 Z30 65)⟩,⟨(R u20 Z999 20),(R (R Z4909 u14 14) u78 78),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5730 u93 93),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2526 49),Z6612,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z244,Z3596,Z244,Z244⟩,⟨Z1186,(R (R (R (R Z5097 u14 14) u22 22) u78 78) u112 112),Z1186,Z1186⟩,⟨Z1939,Z6022,Z1939,Z1939⟩,⟨(R (R Z2758 u22 22) u56 56),Z6812,(R (R Z2758 u22 22) u56 56),(R (R Z2758 u22 22) u56 56)⟩⟩,⟨⟨(R u16 Z368 16),Z3866,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R Z1354 u92 92),(R (R Z5162 u14 14) u78 78),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R Z2099 u112 112),Z6210,(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨(R u49 Z2902 49),Z7191,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R Z4404 u112 112),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1556,(R (R Z5483 u22 22) u112 112),Z1556,Z1556⟩,⟨(R u45 Z2299 45),Z6424,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3095,Z7513,Z3095,Z3095⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3324,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1068,(R Z4952 u22 22),Z1068,Z1068⟩,⟨Z1780,(R (R Z5807 u56 56) u112 112),Z1780,Z1780⟩,⟨(R u113 Z2558 113),Z6658,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3654,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u20 Z1218 20),(R (R Z5113 u14 14) u78 78),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z1984,Z6066,Z1984,Z1984⟩,⟨Z2780,(R Z6862 u64 64),Z2780,Z2780⟩⟩,⟨⟨(R u1 Z414 1),Z4012,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1407 u92 92),(R (R (R Z5178 u14 14) u78 78) u112 112),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2201,Z6316,Z2201,Z2201⟩,⟨Z2970,Z7288,Z2970,Z2970⟩⟩,⟨⟨(R Z772 u80 80),Z4734,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1579,(R Z5540 u93 93),Z1579,Z1579⟩,⟨(R u109 Z2321 109),(R Z6462 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 Z3143 109),(R Z7604 u64 64),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3417,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1139,Z5018,Z1139,Z1139⟩,⟨Z1856,(R Z5907 u88 88),Z1856,Z1856⟩,⟨(R u20 Z2648 20),(R Z6698 u64 64),(R u20 Z2648 20),(R u20 Z2648 20)⟩⟩,⟨⟨Z333,Z3733,Z333,Z333⟩,⟨(R (R Z1306 u81 81) u93 93),(R (R Z5129 u14 14) u78 78),(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,⟨Z2018,Z6116,Z2018,Z2018⟩,⟨Z2819,Z6935,Z2819,Z2819⟩⟩,⟨⟨Z488,Z4120,Z488,Z488⟩,⟨(R u28 Z1425 28),(R Z5214 u22 22),(R u28 Z1425 28),(R u28 Z1425 28)⟩,⟨(R u107 Z2226 107),(R Z6348 u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2990,(R (R Z7433 u64 64) u88 88),Z2990,Z2990⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4761 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1605,(R Z5581 u56 56),Z1605,Z1605⟩,⟨(R u109 Z2363 109),Z6498,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3195,(R Z7668 u88 88),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),Z3540,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1156,(R (R Z5066 u14 14) u78 78),Z1156,Z1156⟩,⟨Z1880,Z5988,Z1880,Z1880⟩,⟨(R u49 Z2694 49),Z6758,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z352,Z3813,Z352,Z352⟩,⟨(R u28 Z1322 28),(R (R (R Z5145 u14 14) u78 78) u93 93),(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨Z2060,Z6162,Z2060,Z2060⟩,⟨Z2868,Z7086,Z2868,Z2868⟩⟩,⟨⟨(R u107 Z547 107),(R (R (R Z4171 u14 14) u78 78) u112 112),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1483,(R Z5308 u56 56),Z1483,Z1483⟩,⟨(R u43 Z2244 43),Z6384,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u107 Z3033 107),Z7475,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z980,(R Z4844 u112 112),Z980,Z980⟩,⟨(R u28 Z1630 28),Z5669,(R u28 Z1630 28),(R u28 Z1630 28)⟩,⟨(R u49 Z2505 49),Z6570,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3237,(R Z7732 u64 64),Z3237,Z3237⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3246,(R Z7781 u64 64),(R u1 Z9 1)⟩,⟨(R (R Z986 u81 81) u84 84),(R Z4872 u56 56),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R u28 (R u16 Z1642 16) 28),Z5707,(R u28 (R u16 Z1642 16) 28),(R u28 (R u16 Z1642 16) 28)⟩,⟨(R u113 Z2511 113),Z6582,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3551,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1162,(R (R Z5071 u14 14) u78 78),Z1162,Z1162⟩,⟨Z1886,Z6000,Z1886,Z1886⟩,⟨(R u113 Z2714 113),Z6784,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z357,Z3823,Z357,Z357⟩,⟨Z1327,(R (R Z5150 u14 14) u78 78),Z1327,Z1327⟩,⟨Z2078,Z6180,Z2078,Z2078⟩,⟨Z2877,(R Z7110 u88 88),Z2877,Z2877⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4188 u14 14) u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1491,(R (R Z5426 u22 22) u112 112),Z1491,Z1491⟩,⟨(R u43 Z2249 43),Z6394,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u107 Z3044 107),(R Z7489 u88 88),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3305,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u28 (R u20 Z1004 20) 28),(R (R Z4914 u14 14) u78 78),(R u28 (R u20 Z1004 20) 28),(R u28 (R u20 Z1004 20) 28)⟩,⟨Z1754,(R Z5757 u56 56),Z1754,Z1754⟩,⟨(R u49 Z2531 49),Z6622,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z271 u14 14) u22 22),Z3603,(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨Z1191,(R (R Z5102 u14 14) u78 78),Z1191,Z1191⟩,⟨Z1956,Z6034,Z1956,Z1956⟩,⟨Z2768,(R Z6824 u88 88),Z2768,Z2768⟩⟩,⟨⟨(R u16 Z373 16),Z3876,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨(R Z1359 u92 92),(R (R (R Z5167 u14 14) u78 78) u112 112),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6222,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u113 Z2930 113),Z7216,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u45 Z634 45),Z4512,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R Z1568 u78 78) u93 93),(R (R Z5505 u22 22) u56 56),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u45 Z2309 45),Z6436,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3103 u92 92),Z7537,(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩⟩,⟨⟨⟨Z88,Z3341,Z88,Z88⟩,⟨(R (R Z1090 u81 81) u93 93),Z4979,(R (R Z1090 u81 81) u93 93),(R (R Z1090 u81 81) u93 93)⟩,⟨(R u43 Z1792 43),(R Z5838 u112 112),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2588 49),Z6676,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z300,Z3682,Z300,Z300⟩,⟨Z1276,(R (R Z5118 u14 14) u78 78),Z1276,Z1276⟩,⟨Z1990,Z6082,Z1990,Z1990⟩,⟨Z2787,Z6872,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z440 65),(R Z4064 u22 22),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u28 Z1414 28),(R (R (R (R Z5183 u14 14) u56 56) u78 78) u112 112),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2206,Z6326,Z2206,Z2206⟩,⟨Z2976,Z7405,Z2976,Z2976⟩⟩,⟨⟨(R u16 Z782 16),(R Z4746 u112 112),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1584,Z5552,Z1584,Z1584⟩,⟨(R u109 Z2326 109),(R Z6470 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3176,(R Z7652 u88 88),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3467,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R Z1144 u88 88),Z5044,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1864,Z5960,Z1864,Z1864⟩,⟨Z2666,(R Z6710 u64 64),Z2666,Z2666⟩⟩,⟨⟨Z341,Z3758,Z341,Z341⟩,⟨(R u28 Z1311 28),(R (R (R Z5134 u14 14) u56 56) u78 78),(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨Z2044,Z6126,Z2044,Z2044⟩,⟨Z2827,(R Z6978 u88 88),Z2827,Z2827⟩⟩,⟨⟨Z501,(R (R Z4140 u14 14) u78 78),Z501,Z501⟩,⟨(R u28 (R u20 Z1430 20) 28),(R Z5247 u93 93),(R u28 (R u20 Z1430 20) 28),(R u28 (R u20 Z1430 20) 28)⟩,⟨(R u107 Z2232 107),Z6358,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2996,Z7440,Z2996,Z2996⟩⟩,⟨⟨Z926,(R (R Z4766 u14 14) u78 78),Z926,Z926⟩,⟨Z1616,(R Z5600 u93 93),Z1616,Z1616⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6508,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3205,(R (R Z7677 u64 64) u88 88),Z3205,Z3205⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3260,(R Z7793 u64 64),(R u65 Z20 65)⟩,⟨(R u20 Z992 20),(R Z4895 u112 112),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R (R Z1674 u80 80) u92 92),(R Z5714 u93 93),(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,⟨(R u113 Z2516 113),Z6594,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3560,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1166,(R (R (R Z5090 u14 14) u22 22) u78 78),Z1166,Z1166⟩,⟨Z1890,Z6007,Z1890,Z1890⟩,⟨(R u113 Z2725 113),(R Z6792 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u16 Z361 16),Z3845,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1341,(R (R Z5154 u14 14) u78 78),Z1341,Z1341⟩,⟨Z2085,(R Z6188 u88 88),Z2085,Z2085⟩,⟨Z2887,Z7139,Z2887,Z2887⟩⟩,⟨⟨(R u28 (R u16 Z577 16) 28),(R Z4316 u22 22),(R u28 (R u16 Z577 16) 28),(R u28 (R u16 Z577 16) 28)⟩,⟨Z1523,(R Z5451 u22 22),Z1523,Z1523⟩,⟨(R u107 Z2270 107),(R Z6402 u88 88),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u28 Z3056 28),(R Z7503 u88 88),(R u28 Z3056 28),(R u28 Z3056 28)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3313 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z1008 20),(R (R Z4918 u14 14) u78 78),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1769,(R Z5770 u56 56),Z1769,Z1769⟩,⟨(R u113 Z2551 113),Z6632,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z277,Z3632,Z277,Z277⟩,⟨(R Z1196 u88 88),(R (R Z5106 u14 14) u78 78),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1964,Z6048,Z1964,Z1964⟩,⟨Z2773,Z6833,Z2773,Z2773⟩⟩,⟨⟨Z392,Z3881,Z392,Z392⟩,⟨(R u28 Z1363 28),(R (R Z5171 u14 14) u78 78),(R u28 Z1363 28),(R u28 Z1363 28)⟩,⟨Z2155,Z6296,Z2155,Z2155⟩,⟨Z2946,Z7246,Z2946,Z2946⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4616,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1572,Z5523,Z1572,Z1572⟩,⟨(R u109 Z2313 109),(R Z6446 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u45 Z3115 45),Z7552,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3375,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1126,(R Z4997 u112 112),Z1126,Z1126⟩,⟨(R u107 Z1827 107),(R Z5855 u112 112),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2605 113),Z6684,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z321,Z3707,Z321,Z321⟩,⟨Z1284,(R (R (R Z5122 u14 14) u78 78) u112 112),Z1284,Z1284⟩,⟨Z1994,Z6092,Z1994,Z1994⟩,⟨Z2807,(R Z6889 u88 88),Z2807,Z2807⟩⟩,⟨⟨Z459,Z4084,Z459,Z459⟩,⟨(R u28 (R u20 Z1418 20) 28),(R (R (R Z5187 u14 14) u56 56) u78 78),(R u28 (R u20 Z1418 20) 28),(R u28 (R u20 Z1418 20) 28)⟩,⟨(R u43 Z2214 43),Z6334,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2983,Z7421,Z2983,Z2983⟩⟩,⟨⟨(R u16 Z786 16),(R (R Z4754 u14 14) u78 78),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1588,Z5559,Z1588,Z1588⟩,⟨(R u45 Z2331 45),(R Z6480 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3182 u64 64),(R Z7657 u88 88),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨Z176,Z3498,Z176,Z176⟩,⟨Z1149,(R (R Z5059 u14 14) u78 78),Z1149,Z1149⟩,⟨Z1870,Z5974,Z1870,Z1870⟩,⟨(R Z2677 u84 84),Z6722,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z345,Z3762,Z345,Z345⟩,⟨Z1315,(R (R (R Z5138 u14 14) u78 78) u93 93),Z1315,Z1315⟩,⟨Z2049,Z6142,Z2049,Z2049⟩,⟨Z2834,Z7001,Z2834,Z2834⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4156 u14 14) u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u28 Z1436 28),Z5257,(R u28 Z1436 28),(R u28 Z1436 28)⟩,⟨(R u107 Z2236 107),Z6370,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u43 Z3005 43),Z7453,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R (R Z931 u81 81) u84 84),Z4781,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R Z1620 u93 93),(R Z5645 u112 112),(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨(R Z2456 u64 64),Z6518,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3209,Z7697,Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3291,Z7806,(R u65 Z25 65)⟩,⟨(R u20 Z996 20),(R (R (R Z4906 u14 14) u22 22) u78 78),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1678,(R Z5726 u93 93),Z1678,Z1678⟩,⟨(R u49 Z2523 49),Z6604,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3589,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1173,(R (R (R Z5094 u14 14) u22 22) u78 78),Z1173,Z1173⟩,⟨(R u109 Z1925 109),Z6014,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2755 u56 56),Z6800,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z365,Z3859,Z365,Z365⟩,⟨Z1351,(R (R Z5159 u14 14) u78 78),Z1351,Z1351⟩,⟨Z2094,Z6204,Z2094,Z2094⟩,⟨(R Z2891 u88 88),(R Z7162 u64 64),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z606,(R (R Z4356 u22 22) u56 56),Z606,Z606⟩,⟨(R Z1541 u22 22),(R (R Z5476 u22 22) u112 112),(R Z1541 u22 22),(R Z1541 u22 22)⟩,⟨(R u107 Z2277 107),Z6418,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3079,(R Z7508 u88 88),Z3079,Z3079⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3318,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1064 u22 22),Z4927,(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1775,(R Z5792 u56 56),Z1775,Z1775⟩,⟨(R u113 Z2555 113),Z6646,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z289,Z3641,Z289,Z289⟩,⟨(R u20 Z1206 20),(R (R (R Z5110 u14 14) u78 78) u112 112),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1980,(R Z6056 u88 88),Z1980,Z1980⟩,⟨Z2777,Z6851,Z2777,Z2777⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z3885,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1399,(R (R Z5175 u14 14) u78 78),Z1399,Z1399⟩,⟨Z2176,Z6306,Z2176,Z2176⟩,⟨Z2962,(R Z7264 u64 64),Z2962,Z2962⟩⟩,⟨⟨Z750,(R Z4720 u56 56),Z750,Z750⟩,⟨Z1576,Z5531,Z1576,Z1576⟩,⟨(R u109 Z2317 109),(R Z6457 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 Z3134 109),Z7585,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3388,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1130,Z5014,Z1130,Z1130⟩,⟨Z1849,(R (R Z5865 u56 56) u112 112),Z1849,Z1849⟩,⟨(R u113 Z2617 113),Z6692,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z330,Z3713,Z330,Z330⟩,⟨(R (R Z1302 u81 81) u93 93),(R (R Z5126 u14 14) u78 78),(R (R Z1302 u81 81) u93 93),(R (R Z1302 u81 81) u93 93)⟩,⟨Z2008,Z6102,Z2008,Z2008⟩,⟨Z2816,(R Z6905 u88 88),Z2816,Z2816⟩⟩,⟨⟨Z483,(R Z4104 u112 112),Z483,Z483⟩,⟨(R u28 (R u20 Z1422 20) 28),(R (R Z5191 u14 14) u78 78),(R u28 (R u20 Z1422 20) 28),(R u28 (R u20 Z1422 20) 28)⟩,⟨(R u43 Z2222 43),Z6342,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2987,(R Z7428 u88 88),Z2987,Z2987⟩⟩,⟨⟨(R u16 Z796 16),(R (R Z4758 u14 14) u78 78),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1592,Z5569,Z1592,Z1592⟩,⟨(R u45 Z2337 45),(R Z6488 u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3188,(R Z7664 u88 88),Z3188,Z3188⟩⟩⟩,⟨⟨⟨Z185,Z3522,Z185,Z185⟩,⟨Z1153,(R (R Z5063 u14 14) u78 78),Z1153,Z1153⟩,⟨Z1877,(R Z5982 u88 88),Z1877,Z1877⟩,⟨Z2681,Z6739,Z2681,Z2681⟩⟩,⟨⟨Z349,Z3774,Z349,Z349⟩,⟨(R u28 Z1319 28),(R (R (R Z5142 u14 14) u78 78) u93 93),(R u28 Z1319 28),(R u28 Z1319 28)⟩,⟨Z2054,Z6156,Z2054,Z2054⟩,⟨Z2838,Z7071,Z2838,Z2838⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4164 u14 14) u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1471,(R Z5272 u112 112),Z1471,Z1471⟩,⟨(R u107 Z2240 107),Z6378,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u43 Z3018 43),(R Z7460 u64 64),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u20 Z941 20),Z4813,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1625,(R (R Z5659 u56 56) u93 93),Z1625,Z1625⟩,⟨(R u49 Z2496 49),Z6526,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3234 u64 64),Z7709,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3297,(R Z7822 u64 64),(R u65 Z32 65)⟩,⟨(R u28 (R u20 Z1000 20) 28),(R (R (R Z4910 u14 14) u78 78) u93 93),(R u28 (R u20 Z1000 20) 28),(R u28 (R u20 Z1000 20) 28)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5734 u56 56) u93 93),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2527 49),Z6614,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z247,Z3598,Z247,Z247⟩,⟨Z1187,(R (R (R (R Z5098 u14 14) u22 22) u56 56) u78 78),Z1187,Z1187⟩,⟨Z1943,Z6024,Z1943,Z1943⟩,⟨(R Z2759 u22 22),(R Z6820 u88 88),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨Z369,Z3868,Z369,Z369⟩,⟨(R Z1355 u92 92),(R (R Z5163 u14 14) u78 78),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R Z2100 u112 112),Z6214,(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨(R u49 Z2908 49),Z7193,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R Z615 u92 92),(R Z4452 u112 112),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1558,(R (R Z5484 u22 22) u56 56),Z1558,Z1558⟩,⟨(R u45 Z2300 45),Z6426,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3099,Z7517,Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3325,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1071,(R Z4957 u22 22),Z1071,Z1071⟩,⟨Z1781,(R Z5811 u56 56),Z1781,Z1781⟩,⟨Z2575,Z6662,Z2575,Z2575⟩⟩,⟨⟨Z296,Z3656,Z296,Z296⟩,⟨(R (R Z1225 u22 22) u56 56),(R (R Z5114 u14 14) u78 78),(R (R Z1225 u22 22) u56 56),(R (R Z1225 u22 22) u56 56)⟩,⟨Z1985,Z6070,Z1985,Z1985⟩,⟨Z2781,Z6863,Z2781,Z2781⟩⟩,⟨⟨(R u1 Z420 1),Z4016,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R Z1408 u92 92),(R (R (R Z5179 u14 14) u56 56) u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2202,Z6318,Z2202,Z2202⟩,⟨Z2971,(R Z7292 u64 64),Z2971,Z2971⟩⟩,⟨⟨(R Z773 u80 80),(R Z4736 u22 22),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1580,(R Z5541 u93 93),Z1580,Z1580⟩,⟨(R u109 Z2322 109),(R Z6464 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 Z3145 109),(R Z7634 u88 88),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨Z139,Z3460,Z139,Z139⟩,⟨Z1140,Z5019,Z1140,Z1140⟩,⟨Z1858,Z5943,Z1858,Z1858⟩,⟨Z2659,(R Z6700 u64 64),Z2659,Z2659⟩⟩,⟨⟨Z334,Z3735,Z334,Z334⟩,⟨Z1307,(R (R Z5130 u14 14) u78 78),Z1307,Z1307⟩,⟨Z2020,Z6118,Z2020,Z2020⟩,⟨Z2820,Z6944,Z2820,Z2820⟩⟩,⟨⟨Z489,(R (R Z4124 u14 14) u78 78),Z489,Z489⟩,⟨(R u28 Z1426 28),Z5223,(R u28 Z1426 28),(R u28 Z1426 28)⟩,⟨(R u107 Z2227 107),Z6350,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2991,Z7435,Z2991,Z2991⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4762 u14 14) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1606,Z5585,Z1606,Z1606⟩,⟨(R (R Z2381 u78 78) u112 112),Z6501,(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨Z3197,(R Z7671 u88 88),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R Z192 u84 84),Z3545,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1157,(R (R Z5067 u14 14) u78 78),Z1157,Z1157⟩,⟨Z1882,Z5993,Z1882,Z1882⟩,⟨(R u49 Z2700 49),Z6762,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z353,Z3814,Z353,Z353⟩,⟨(R u28 Z1323 28),(R (R (R Z5146 u14 14) u78 78) u93 93),(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨Z2062,(R Z6166 u64 64),Z2062,Z2062⟩,⟨Z2869,Z7092,Z2869,Z2869⟩⟩,⟨⟨(R u107 Z548 107),(R (R (R Z4172 u14 14) u78 78) u112 112),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1487,Z5310,Z1487,Z1487⟩,⟨(R u43 Z2245 43),Z6386,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u107 Z3035 107),Z7477,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z981,(R Z4849 u93 93),Z981,Z981⟩,⟨(R u28 (R u16 Z1631 16) 28),Z5670,(R u28 (R u16 Z1631 16) 28),(R u28 (R u16 Z1631 16) 28)⟩,⟨(R u113 Z2506 113),Z6572,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3239,Z7774,Z3239,Z3239⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3252,Z7782,(R u1 Z12 1)⟩,⟨(R Z988 u81 81),(R Z4879 u56 56),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1655,(R Z5709 u93 93),Z1655,Z1655⟩,⟨(R u113 Z2512 113),Z6584,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3553,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1163,(R (R Z5072 u14 14) u78 78),Z1163,Z1163⟩,⟨Z1887,Z6002,Z1887,Z1887⟩,⟨(R u113 Z2718 113),Z6787,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u16 Z358 16),Z3825,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1338,(R (R Z5151 u14 14) u78 78),Z1338,Z1338⟩,⟨Z2079,Z6182,Z2079,Z2079⟩,⟨Z2878,(R Z7112 u88 88),Z2878,Z2878⟩⟩,⟨⟨(R u107 Z558 107),Z4216,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1492,(R Z5435 u22 22),Z1492,Z1492⟩,⟨(R u43 Z2250 43),Z6396,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u107 Z3045 107),Z7492,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3308,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z1005 20),(R (R Z4915 u14 14) u78 78),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1755,Z5762,Z1755,Z1755⟩,⟨(R u49 Z2532 49),Z6624,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3604,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1192,(R (R Z5103 u14 14) u78 78),Z1192,Z1192⟩,⟨Z1959,Z6036,Z1959,Z1959⟩,⟨Z2769,(R Z6825 u88 88),Z2769,Z2769⟩⟩,⟨⟨Z380,Z3878,Z380,Z380⟩,⟨Z1360,(R (R (R Z5168 u14 14) u56 56) u78 78),Z1360,Z1360⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6226,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2934 113),Z7225,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u45 Z637 45),(R Z4572 u112 112),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨(R (R Z1569 u78 78) u93 93),Z5512,(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R u45 Z2310 45),Z6440,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3104 u92 92),(R Z7538 u64 64),(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3353,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1091 u81 81),Z4981,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u107 Z1815 107),(R Z5839 u56 56),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2602 113),Z6678,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z308,Z3683,Z308,Z308⟩,⟨Z1278,(R (R Z5119 u14 14) u78 78),Z1278,Z1278⟩,⟨Z1991,Z6084,Z1991,Z1991⟩,⟨Z2801,(R Z6873 u64 64),Z2801,Z2801⟩⟩,⟨⟨(R u65 Z446 65),Z4068,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u28 (R u20 Z1415 20) 28),(R (R (R Z5184 u14 14) u78 78) u112 112),(R u28 (R u20 Z1415 20) 28),(R u28 (R u20 Z1415 20) 28)⟩,⟨(R u43 Z2210 43),Z6328,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2978,Z7406,Z2978,Z2978⟩⟩,⟨⟨(R u16 Z783 16),Z4748,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1585,(R Z5554 u112 112),Z1585,Z1585⟩,⟨(R u109 Z2327 109),(R Z6472 u88 88),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3177,(R Z7653 u88 88),Z3177,Z3177⟩⟩⟩,⟨⟨⟨Z163,Z3488,Z163,Z163⟩,⟨(R Z1145 u88 88),Z5045,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1866,Z5962,Z1866,Z1866⟩,⟨Z2668,(R Z6712 u64 64),Z2668,Z2668⟩⟩,⟨⟨Z342,Z3759,Z342,Z342⟩,⟨Z1312,(R (R Z5135 u14 14) u78 78),Z1312,Z1312⟩,⟨Z2046,Z6134,Z2046,Z2046⟩,⟨Z2828,(R Z6980 u88 88),Z2828,Z2828⟩⟩,⟨⟨Z505,(R (R Z4144 u14 14) u78 78),Z505,Z505⟩,⟨(R u28 (R u20 Z1431 20) 28),Z5248,(R u28 (R u20 Z1431 20) 28),(R u28 (R u20 Z1431 20) 28)⟩,⟨(R u107 Z2233 107),Z6360,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2997,Z7441,Z2997,Z2997⟩⟩,⟨⟨Z927,(R (R Z4767 u14 14) u78 78),Z927,Z927⟩,⟨Z1617,Z5614,Z1617,Z1617⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6510,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3206,(R Z7678 u88 88),Z3206,Z3206⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3261,(R Z7795 u64 64),(R u65 Z21 65)⟩,⟨(R u20 Z993 20),(R Z4898 u56 56),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R (R Z1675 u80 80) u88 88),(R Z5715 u93 93),(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨(R u113 Z2518 113),(R Z6598 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3561,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1167,(R (R (R (R Z5091 u14 14) u22 22) u78 78) u93 93),Z1167,Z1167⟩,⟨(R u45 Z1892 45),Z6008,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2726 113),(R Z6794 u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u16 Z362 16),Z3847,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1342,(R (R Z5155 u14 14) u78 78),Z1342,Z1342⟩,⟨Z2087,Z6190,Z2087,Z2087⟩,⟨(R Z2888 u88 88),Z7140,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u28 Z579 28),(R Z4324 u22 22),(R u28 Z579 28),(R u28 Z579 28)⟩,⟨Z1526,(R (R Z5456 u22 22) u93 93),Z1526,Z1526⟩,⟨(R u107 Z2271 107),(R Z6404 u88 88),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u28 Z3067 28),(R Z7504 u88 88),(R u28 Z3067 28),(R u28 Z3067 28)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3314 u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u28 (R u20 Z1009 20) 28),(R (R Z4919 u14 14) u78 78),(R u28 (R u20 Z1009 20) 28),(R u28 (R u20 Z1009 20) 28)⟩,⟨Z1771,(R Z5775 u56 56),Z1771,Z1771⟩,⟨(R u113 Z2552 113),Z6634,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z283,Z3635,Z283,Z283⟩,⟨(R Z1197 u88 88),(R (R Z5107 u14 14) u78 78),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1965,Z6050,Z1965,Z1965⟩,⟨Z2774,Z6834,Z2774,Z2774⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3882,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u28 Z1365 28),(R (R Z5172 u14 14) u78 78),(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨Z2169,Z6298,Z2169,Z2169⟩,⟨Z2958,(R Z7247 u64 64),Z2958,Z2958⟩⟩,⟨⟨Z724,Z4624,Z724,Z724⟩,⟨Z1573,Z5525,Z1573,Z1573⟩,⟨(R u109 Z2314 109),(R Z6448 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u45 Z3117 45),(R Z7569 u88 88),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3376,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1127,Z4999,Z1127,Z1127⟩,⟨(R u107 Z1828 107),(R Z5857 u56 56),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2612 113),(R Z6686 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z323,Z3708,Z323,Z323⟩,⟨Z1290,(R (R (R Z5123 u14 14) u56 56) u78 78),Z1290,Z1290⟩,⟨Z1995,Z6094,Z1995,Z1995⟩,⟨(R Z2809 u56 56),Z6892,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z463,Z4088,Z463,Z463⟩,⟨(R u28 Z1419 28),(R (R (R Z5188 u14 14) u56 56) u78 78),(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨(R u43 Z2216 43),Z6336,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2984,(R Z7423 u88 88),Z2984,Z2984⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z4755 u14 14) u78 78),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1589,(R Z5561 u112 112),Z1589,Z1589⟩,⟨(R u45 Z2332 45),(R Z6482 u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3183,(R Z7658 u88 88),Z3183,Z3183⟩⟩⟩,⟨⟨⟨Z178,Z3501,Z178,Z178⟩,⟨Z1150,(R (R Z5060 u14 14) u78 78),Z1150,Z1150⟩,⟨Z1873,Z5976,Z1873,Z1873⟩,⟨(R Z2678 u84 84),Z6725,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨Z346,Z3763,Z346,Z346⟩,⟨Z1316,(R (R (R Z5139 u14 14) u78 78) u93 93),Z1316,Z1316⟩,⟨Z2050,Z6145,Z2050,Z2050⟩,⟨Z2835,Z7003,Z2835,Z2835⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4160 u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1467,(R Z5258 u93 93),Z1467,Z1467⟩,⟨(R u107 Z2237 107),Z6372,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u43 Z3009 43),Z7454,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R (R Z932 u81 81) u84 84),(R Z4801 u22 22),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R Z1621 u93 93),(R Z5647 u56 56),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u49 Z2491 49),Z6520,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3210,Z7703,Z3210,Z3210⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3292,Z7810,(R u65 Z27 65)⟩,⟨(R u28 (R u20 Z997 20) 28),(R (R Z4907 u14 14) u78 78),(R u28 (R u20 Z997 20) 28),(R u28 (R u20 Z997 20) 28)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5728 u56 56) u93 93),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2524 49),Z6608,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3591,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1174,(R (R (R Z5095 u14 14) u22 22) u78 78),Z1174,Z1174⟩,⟨(R u109 Z1930 109),Z6016,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R (R Z2756 u22 22) u56 56),Z6801,(R (R Z2756 u22 22) u56 56),(R (R Z2756 u22 22) u56 56)⟩⟩,⟨⟨Z366,Z3860,Z366,Z366⟩,⟨Z1352,(R (R (R Z5160 u14 14) u78 78) u112 112),Z1352,Z1352⟩,⟨(R Z2096 u112 112),Z6206,(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨(R Z2892 u88 88),Z7165,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4388,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R (R Z1544 u14 14) u22 22),(R Z5481 u22 22),(R (R Z1544 u14 14) u22 22),(R (R Z1544 u14 14) u22 22)⟩,⟨(R u107 Z2278 107),Z6420,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3083,(R Z7509 u88 88),Z3083,Z3083⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3321,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1065 u22 22),(R Z4932 u112 112),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1778,(R Z5798 u56 56),Z1778,Z1778⟩,⟨(R u113 Z2556 113),Z6648,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z292,Z3652,Z292,Z292⟩,⟨(R u20 Z1207 20),(R (R (R Z5111 u14 14) u56 56) u78 78),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1981,Z6058,Z1981,Z1981⟩,⟨Z2778,(R Z6855 u64 64),Z2778,Z2778⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z3898,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1403,(R (R Z5176 u14 14) u78 78),Z1403,Z1403⟩,⟨Z2177,Z6308,Z2177,Z2177⟩,⟨Z2965,Z7269,Z2965,Z2965⟩⟩,⟨⟨Z764,Z4732,Z764,Z764⟩,⟨Z1577,(R Z5532 u93 93),Z1577,Z1577⟩,⟨(R u109 Z2319 109),(R Z6458 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 Z3137 109),Z7586,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3412,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1131,Z5015,Z1131,Z1131⟩,⟨Z1850,(R Z5866 u112 112),Z1850,Z1850⟩,⟨Z2626,Z6694,Z2626,Z2626⟩⟩,⟨⟨Z331,Z3719,Z331,Z331⟩,⟨(R Z1304 u81 81),(R (R (R Z5127 u14 14) u78 78) u93 93),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2012,Z6110,Z2012,Z2012⟩,⟨Z2817,Z6906,Z2817,Z2817⟩⟩,⟨⟨(R Z484 u14 14),(R Z4108 u56 56),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u28 Z1423 28),(R (R Z5192 u14 14) u78 78),(R u28 Z1423 28),(R u28 Z1423 28)⟩,⟨(R u43 Z2224 43),Z6344,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2988,(R Z7429 u88 88),Z2988,Z2988⟩⟩,⟨⟨(R u16 Z797 16),(R (R Z4759 u14 14) u78 78),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1603,(R (R Z5577 u56 56) u112 112),Z1603,Z1603⟩,⟨(R u109 Z2360 109),(R (R Z6490 u64 64) u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3189,(R (R Z7666 u64 64) u88 88),Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3524,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1154,(R (R Z5064 u14 14) u78 78),Z1154,Z1154⟩,⟨Z1878,(R Z5984 u88 88),Z1878,Z1878⟩,⟨(R u49 Z2682 49),Z6742,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z350,Z3810,Z350,Z350⟩,⟨(R u28 Z1320 28),(R (R (R (R Z5143 u14 14) u78 78) u93 93) u112 112),(R u28 Z1320 28),(R u28 Z1320 28)⟩,⟨Z2056,Z6158,Z2056,Z2056⟩,⟨Z2839,Z7073,Z2839,Z2839⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4168 u14 14) u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1474,Z5276,Z1474,Z1474⟩,⟨(R u107 Z2241 107),Z6380,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u107 Z3028 107),Z7462,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z962,Z4814,Z962,Z962⟩,⟨(R u28 Z1626 28),(R Z5661 u93 93),(R u28 Z1626 28),(R u28 Z1626 28)⟩,⟨(R u49 Z2499 49),Z6528,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R Z3235 u64 64),Z7721,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3299,(R Z7836 u64 64),(R (R u65 Z34 65) u81 81)⟩,⟨(R u20 Z1001 20),(R (R Z4911 u14 14) u78 78),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1731,(R Z5736 u93 93),Z1731,Z1731⟩,⟨(R u49 Z2528 49),Z6616,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z3599,(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨Z1188,(R (R (R Z5099 u14 14) u22 22) u78 78),Z1188,Z1188⟩,⟨Z1949,(R Z6026 u64 64),Z1949,Z1949⟩,⟨(R (R Z2760 u22 22) u56 56),(R Z6821 u88 88),(R (R Z2760 u22 22) u56 56),(R (R Z2760 u22 22) u56 56)⟩⟩,⟨⟨(R u16 Z370 16),Z3873,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R Z1356 u92 92),(R (R Z5164 u14 14) u78 78),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R Z2101 u112 112),Z6216,(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨(R u113 Z2921 113),Z7200,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z4476,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1560,(R Z5487 u22 22),Z1560,Z1560⟩,⟨(R u45 Z2301 45),Z6430,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3100 u92 92),Z7519,(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3326,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1072,(R Z4960 u22 22),Z1072,Z1072⟩,⟨Z1782,(R Z5819 u56 56),Z1782,Z1782⟩,⟨(R u49 Z2576 49),Z6666,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z297 u78 78),Z3672,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1254,(R (R Z5115 u14 14) u78 78),Z1254,Z1254⟩,⟨Z1986,Z6072,Z1986,Z1986⟩,⟨Z2782,Z6869,Z2782,Z2782⟩⟩,⟨⟨(R u1 Z423 1),(R Z4032 u112 112),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1409 u92 92),(R (R Z5180 u14 14) u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2203,Z6320,Z2203,Z2203⟩,⟨Z2972,(R Z7399 u88 88),Z2972,Z2972⟩⟩,⟨⟨(R Z774 u80 80),Z4737,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1581,Z5549,Z1581,Z1581⟩,⟨(R u109 Z2323 109),(R Z6466 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3153 u93 93),(R Z7640 u88 88),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩⟩,⟨⟨⟨Z141,Z3462,Z141,Z141⟩,⟨Z1141,Z5020,Z1141,Z1141⟩,⟨Z1859,Z5954,Z1859,Z1859⟩,⟨Z2660,Z6702,Z2660,Z2660⟩⟩,⟨⟨Z335,Z3737,Z335,Z335⟩,⟨(R u28 Z1308 28),(R (R Z5131 u14 14) u78 78),(R u28 Z1308 28),(R u28 Z1308 28)⟩,⟨Z2021,Z6120,Z2021,Z2021⟩,⟨Z2821,Z6950,Z2821,Z2821⟩⟩,⟨⟨Z495,(R (R (R Z4131 u14 14) u22 22) u78 78),Z495,Z495⟩,⟨(R u28 (R u20 Z1427 20) 28),(R Z5224 u93 93),(R u28 (R u20 Z1427 20) 28),(R u28 (R u20 Z1427 20) 28)⟩,⟨(R u107 Z2228 107),Z6352,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2993,Z7437,Z2993,Z2993⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4763 u14 14) u78 78) u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1607,(R Z5587 u93 93),Z1607,Z1607⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6502,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3199,(R Z7673 u88 88),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R Z193 u84 84),Z3546,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1158,(R (R (R Z5068 u14 14) u78 78) u112 112),Z1158,Z1158⟩,⟨Z1883,Z5994,Z1883,Z1883⟩,⟨(R u113 Z2708 113),Z6779,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z354,Z3816,Z354,Z354⟩,⟨Z1324,(R (R (R Z5147 u14 14) u78 78) u93 93),Z1324,Z1324⟩,⟨Z2064,Z6174,Z2064,Z2064⟩,⟨Z2871,(R Z7094 u64 64),Z2871,Z2871⟩⟩,⟨⟨(R u107 Z551 107),(R (R (R Z4176 u14 14) u56 56) u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1488,Z5312,Z1488,Z1488⟩,⟨(R u43 Z2246 43),Z6388,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u107 Z3037 107),(R Z7478 u64 64),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R (R Z983 u81 81) u84 84),Z4860,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R u28 Z1636 28),Z5671,(R u28 Z1636 28),(R u28 Z1636 28)⟩,⟨(R u113 Z2507 113),Z6574,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3241,(R Z7775 u64 64),Z3241,Z3241⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35244 ok35244)
