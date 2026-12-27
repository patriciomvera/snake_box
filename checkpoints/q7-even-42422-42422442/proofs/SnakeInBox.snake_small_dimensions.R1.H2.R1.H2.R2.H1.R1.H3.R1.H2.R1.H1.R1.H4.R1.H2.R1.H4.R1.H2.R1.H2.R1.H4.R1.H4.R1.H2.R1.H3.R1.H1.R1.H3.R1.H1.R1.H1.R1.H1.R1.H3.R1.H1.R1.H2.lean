import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s36535 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408207) (lf 57349) (lf 57349)) (node (lf 15503532199) (lf 9298086833846011674640) (lf 15503532199) (lf 15503532199)) (node (lf 15906611405) (lf 1144037459110920244) (lf 15906611405) (lf 15906611405)) (node (lf 132507057627309) (lf 11007164452) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 79791760605864921497911300) (lf 3441023) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1062944631225090188) (lf 1116994970222805020) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 778263) (lf 9298167921729048674362) (lf 778263) (lf 778263)) (node (lf 16712114419) (lf 107763548586026) (lf 16712114419) (lf 16712114419))) (node (node (lf 13892706443) (lf 109964249595956) (lf 13892706443) (lf 13892706443)) (node (lf 16644571321) (lf 113260301500446) (lf 16644571321) (lf 16644571321)) (node (lf 778319) (lf 846753704886501384) (lf 778319) (lf 778319)) (lf 139104664527037)) (node (node (lf 3959644171) (lf 756683904920027152) (lf 3959644171) (lf 3959644171)) (node (lf 106115490054304) (lf 12886310976) (lf 106115490054304) (lf 106115490054304)) (node (lf 16040911015) (lf 846777894411108364) (lf 16040911015) (lf 16040911015)) (lf 3522845))) (node (node (node (lf 1335443) (lf 3490145) (lf 1335443) (lf 1335443)) (node (lf 31338833158153) (lf 918821190502694940) (lf 31338833158153) (lf 31338833158153)) (node (lf 16040714383) (lf 112163071557696) (lf 16040714383) (lf 16040714383)) (node (lf 69826438291535) (lf 1540256) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 5033517067) (lf 1116999919636250640) (lf 5033517067) (lf 5033517067)) (node (lf 130854635782286) (lf 927853678659469340) (lf 130854635782286) (lf 130854635782286)) (node (lf 1777753) (lf 9298077857433082495048) (lf 1777753) (lf 1777753)) (node (lf 17114783975) (lf 13153894448) (lf 17114783975) (lf 17114783975))) (node (node (lf 9731956877) (lf 13690830883) (lf 9731956877) (lf 9731956877)) (node (lf 138001528610987) (lf 9298023791147809767454) (lf 138001528610987) (lf 138001528610987)) (node (lf 876645) (lf 6125057697579801018376) (lf 876645) (lf 876645)) (lf 140204578824383)) (node (node (lf 10551960982613777399822) (lf 6862900443329807499280) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1630279) (lf 1080973873275338824) (lf 1630279) (lf 1630279)) (node (lf 132506789404873) (lf 7231871352502177021966) (lf 132506789404873) (lf 132506789404873)) (lf 3326247))) (node (node (node (lf 11074084997) (lf 3342701) (lf 11074084997) (lf 11074084997)) (node (lf 128105521160329) (lf 1409052) (lf 128105521160329) (lf 128105521160329)) (node (lf 15101173905) (lf 136353133035596) (lf 15101173905) (lf 15101173905)) (node (lf 17114718415) (lf 103365099257892) (lf 17114718415) (lf 17114718415))) (node (node (lf 42333143932933) (lf 123158389325852) (lf 42333143932933) (lf 42333143932933)) (node (lf 102266595197074) (lf 1144046255204073500) (lf 102266595197074) (lf 102266595197074)) (node (lf 761883) (lf 9372081032898448162936) (lf 761883) (lf 761883)) (node (lf 136904835801273) (lf 1098981675520393272) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 801725406134829203) (lf 16913031292) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 35738356244511) (lf 837761893560385576) (lf 35738356244511) (lf 35738356244511)) (node (lf 1990819) (lf 7010591485112017682440) (lf 1990819) (lf 1990819)) (lf 3547567)) (node (node (lf 123708011454623) (lf 9664102416) (lf 123708011454623) (lf 123708011454623)) (node (lf 13490512069) (lf 13422362676) (lf 13490512069) (lf 13490512069)) (node (lf 8855486620552901755048) (lf 1062937482922655764) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3506485))) (node (node (node (lf 13355786375) (lf 3449251) (lf 13355786375) (lf 13355786375)) (node (lf 129205167038635) (lf 12482723868) (lf 129205167038635) (lf 129205167038635)) (node (lf 16443482309) (lf 139654620758136) (lf 16443482309) (lf 16443482309)) (node (lf 7852679219) (lf 134151425392676) (lf 7852679219) (lf 7852679219))) (node (node (lf 918828891648401540) (lf 1144021518340046878) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11363716797751741530132) (lf 1080958479173025822) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1663131) (lf 1826864) (lf 1663131) (lf 1663131)) (node (lf 16980598971) (lf 134153170223166) (lf 16980598971) (lf 16980598971))) (node (node (lf 3825393673) (lf 1135017070347386952) (lf 3825393673) (lf 3825393673)) (node (lf 1144019871287689374) (lf 7379562412976084877352) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 15638241445) (lf 81373255860236) (lf 15638241445) (lf 15638241445)) (lf 3408145)) (node (node (lf 1351717) (lf 131951059927056) (lf 1351717) (lf 1351717)) (node (lf 15772262603) (lf 1080969471201902644) (lf 15772262603) (lf 15772262603)) (node (lf 1941613) (lf 12617678868) (lf 1941613) (lf 1941613)) (lf 3227973)))) (node (node (node (node (lf 1106053) (lf 3539279) (lf 1106053) (lf 1106053)) (node (lf 31338833174565) (lf 9298167898639304491024) (lf 31338833174565) (lf 31338833174565)) (node (lf 130305886822541) (lf 1144050653250650164) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127393965) (lf 101165807632432) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 110512261177481) (lf 1597475) (lf 110512261177481) (lf 110512261177481)) (node (lf 11476983951) (lf 918839882200645660) (lf 11476983951) (lf 11476983951)) (node (lf 103367511432038938879508502) (lf 9372080998813587701818) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16712114405) (lf 103366038798384) (lf 16712114405) (lf 16712114405))) (node (node (lf 7600770206283894702214) (lf 136352529055796) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1531963) (lf 138549069316126) (lf 1531963) (lf 1531963)) (node (lf 1827023) (lf 6051171642093026263048) (lf 1827023) (lf 1827023)) (lf 1139548161054703804)) (node (node (lf 12550627475) (lf 837748699420655632) (lf 12550627475) (lf 12550627475)) (node (lf 1630403) (lf 15033794656) (lf 1630403) (lf 1630403)) (node (lf 1908841) (lf 12617613324) (lf 1908841) (lf 1908841)) (lf 3473695))) (node (node (node (lf 872488965) (lf 3228003) (lf 872488965) (lf 872488965)) (node (lf 57728186064937) (lf 1116979577059786780) (lf 57728186064937) (lf 57728186064937)) (node (lf 15101190349) (lf 136352327729216) (lf 15101190349) (lf 15101190349)) (node (lf 16175194347) (lf 1071984265401319528) (lf 16175194347) (lf 16175194347))) (node (node (lf 13624254603) (lf 1144021517400522768) (lf 13624254603) (lf 13624254603)) (node (lf 62126769446953) (lf 1144026463994478620) (lf 62126769446953) (lf 62126769446953)) (node (lf 8120901705) (lf 9372081006510169096264) (lf 8120901705) (lf 8120901705)) (node (lf 66528306077753) (lf 16375513136) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 88520417976457) (lf 13826023502) (lf 88520417976457) (lf 88520417976457)) (node (lf 9224227824150619963546) (lf 8855355976573503766558) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925349) (lf 8560027915313891016712) (lf 1925349) (lf 1925349)) (lf 1148553160883421374)) (node (node (lf 105014166282395) (lf 9150296708473952649232) (lf 105014166282395) (lf 105014166282395)) (node (lf 13893181639) (lf 1117004869317623884) (lf 13893181639) (lf 13893181639)) (node (lf 128108608430249) (lf 846777894545326094) (lf 128108608430249) (lf 128108608430249)) (lf 3309867))) (node (node (node (lf 13221601413) (lf 3375473) (lf 13221601413) (lf 13221601413)) (node (lf 1044936279962468488) (lf 123156845821980) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 16174882961) (lf 131955220676686) (lf 16174882961) (lf 16174882961)) (node (lf 62129856946225) (lf 97867541135396) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 9887797112474035109892) (lf 131954482479132) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1089973376418857106) (lf 92369580261406) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1007691) (lf 1004407179904008204) (lf 1007691) (lf 1007691)) (node (lf 9187586568371679461560) (lf 127555697705016) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1946329093) (lf 1008908582051905594) (lf 1946329093) (lf 1946329093)) (node (lf 1432179870104240158) (lf 102265856147496) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 7315726437) (lf 104462731952136) (lf 7315726437) (lf 7315726437)) (lf 3293449)) (node (node (lf 123158188531870) (lf 927820693310439440) (lf 123158188531870) (lf 123158188531870)) (node (lf 15638012101) (lf 16107044916) (lf 15638012101) (lf 15638012101)) (node (lf 1925227) (lf 90169885884436) (lf 1925227) (lf 1925227)) (lf 3162431))) (node (node (node (lf 11208417415) (lf 3187075) (lf 11208417415) (lf 11208417415)) (node (lf 103915460059301) (lf 13825064988) (lf 103915460059301) (lf 103915460059301)) (node (lf 134155184308420) (lf 8265042167208377647162) (lf 134155184308420) (lf 134155184308420)) (node (lf 16443662515) (lf 11140464678) (lf 16443662515) (lf 16443662515))) (node (node (lf 9961376916589078724614) (lf 1008898686447255592) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 4362543157) (lf 864777994169122846) (lf 4362543157) (lf 4362543157)) (node (lf 8389402717) (lf 1540179) (lf 8389402717) (lf 8389402717)) (node (lf 16846315707) (lf 129757942218856) (lf 16846315707) (lf 16846315707))) (node (node (lf 1261056277933637652) (lf 1144026468625399884) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 175926223028280) (lf 9150449844055423057960) (lf 175926223028280) (lf 175926223028280)) (node (lf 16443547845) (lf 10738565132) (lf 16443547845) (lf 16443547845)) (lf 3293461)) (node (node (lf 95119098552453) (lf 7379535378184181071888) (lf 95119098552453) (lf 95119098552453)) (node (lf 59928551661581) (lf 1117002666804314164) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429788193594314408036) (lf 127553281785876) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3293511)))) (node (node (node (node (lf 1597573) (lf 3359067) (lf 1597573) (lf 1597573)) (node (lf 26940786663433) (lf 9372080975723843518480) (lf 26940786663433) (lf 26940786663433)) (node (lf 61028197556239) (lf 112162668904506) (lf 61028197556239) (lf 61028197556239)) (node (lf 9298240007368015970476) (lf 130852622024752) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 900812293645844612) (lf 9663963152) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 16040419471) (lf 1116998268757737500) (lf 16040419471) (lf 16040419471)) (node (lf 1777815) (lf 9298077853035035983936) (lf 1777815) (lf 1777815)) (node (lf 8523817079) (lf 12348489776) (lf 8523817079) (lf 8523817079))) (node (node (lf 26939175854089) (lf 139651063988276) (lf 26939175854089) (lf 26939175854089)) (node (lf 11585104749883086422042) (lf 8855274911780210950174) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1585320401457348696) (lf 78074452492296) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 1139544861982818492)) (node (node (lf 10478164980977407000588) (lf 927820693310242832) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 11953940559313576148996) (lf 17047060606) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66528037642313) (lf 738678309348737038) (lf 66528037642313) (lf 66528037642313)) (lf 3195173))) (node (node (node (lf 1409392645) (lf 3211625) (lf 1409392645) (lf 1409392645)) (node (lf 92919941079177) (lf 864783491727163420) (lf 92919941079177) (lf 92919941079177)) (node (lf 16174932169) (lf 113263120072776) (lf 16174932169) (lf 16174932169)) (node (lf 17114734831) (lf 15973220462) (lf 17114734831) (lf 17114734831))) (node (node (lf 11476885643) (lf 286748) (lf 11476885643) (lf 11476885643)) (node (lf 1369155863667154984) (lf 1135020364117164060) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 1777865) (lf 9298239990318203011150) (lf 1777865) (lf 1777865)) (node (lf 13872496543862660726840) (lf 12617924658) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 720655664502898824) (lf 16107462768) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 139101174472891) (lf 9298086841542593069086) (lf 139101174472891) (lf 139101174472891)) (node (lf 1925351) (lf 6789149491433807593480) (lf 1925351) (lf 1925351)) (lf 3195139)) (node (node (lf 105014032031895) (lf 7527028265980833103888) (lf 105014032031895) (lf 105014032031895)) (node (lf 8486430125394151096454) (lf 1117015864433901664) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835899561) (lf 8781695092272004923406) (lf 136904835899561) (lf 136904835899561)) (lf 3244337))) (node (node (node (lf 7231862348606289805445) (lf 3482023) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1342130966965346338) (lf 426012) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 1080977173958426768) (lf 131956428636256) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 1657386792662171696) (lf 1098981674178215972) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 95117487743109) (lf 13087522846) (lf 95117487743109) (lf 95117487743109)) (node (lf 29140480991253) (lf 8855193846986918133790) (lf 29140480991253) (lf 29140480991253)) (node (lf 1827037) (lf 9396019212) (lf 1827037) (lf 1827037)) (node (lf 8523849851) (lf 12752224318) (lf 8523849851) (lf 8523849851))) (node (node (lf 10000416900) (lf 900827140743299136) (lf 10000416900) (lf 10000416900)) (node (lf 140200686117051) (lf 131952670539816) (lf 140200686117051) (lf 140200686117051)) (node (lf 7852630117) (lf 6051171644292049518604) (lf 7852630117) (lf 7852630117)) (lf 3244301)) (node (node (lf 303139) (lf 1134986279256490000) (lf 303139) (lf 303139)) (node (lf 14564270217) (lf 900822184887795764) (lf 14564270217) (lf 14564270217)) (node (lf 16040960235) (lf 103364025516052) (lf 16040960235) (lf 16040960235)) (lf 3408193))) (node (node (node (lf 1140924423) (lf 3416479) (lf 1140924423) (lf 1140924423)) (node (lf 130304812884139) (lf 16912449564) (lf 130304812884139) (lf 130304812884139)) (node (lf 134155184144532) (lf 7600977394952135344186) (lf 134155184144532) (lf 134155184144532)) (node (lf 2007157) (lf 12617826342) (lf 2007157) (lf 2007157))) (node (node (lf 87420906365067) (lf 1409187) (lf 87420906365067) (lf 87420906365067)) (node (lf 8120639541) (lf 1080950779504132126) (lf 8120639541) (lf 8120639541)) (node (lf 8389369885) (lf 13154017348) (lf 8389369885) (lf 8389369885)) (node (lf 14020088513050675347548) (lf 134156257230956) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1269787) (lf 1117015865977405536) (lf 1269787) (lf 1269787)) (node (lf 106115691421881) (lf 9298239969427482083368) (lf 106115691421881) (lf 106115691421881)) (node (lf 7047274535) (lf 8781388846397831544844) (lf 7047274535) (lf 7047274535)) (lf 3473689)) (node (node (lf 8412490009117514285188) (lf 9371783738148436525072) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13758980293) (lf 1117004865827602484) (lf 13758980293) (lf 13758980293)) (node (lf 132507057873069) (lf 747687708834709540) (lf 132507057873069) (lf 132507057873069)) (lf 3457353)))) (node (node (node (node (lf 1597575) (lf 3375457) (lf 1597575) (lf 1597575)) (node (lf 57727112241161) (lf 10603446300) (lf 57727112241161) (lf 57727112241161)) (node (lf 12322920488879339913230) (lf 136351925076026) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 69826572574827) (lf 103366442352696) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1006739467) (lf 837759150552727568) (lf 1006739467) (lf 1006739467)) (node (lf 16040583311) (lf 927851479636181020) (lf 16040583311) (lf 16040583311)) (node (lf 2023623) (lf 9150593972437638709312) (lf 2023623) (lf 2023623)) (node (lf 16712130803) (lf 1044939574134423600) (lf 16712130803) (lf 16712130803))) (node (node (lf 1225005488064806920) (lf 12886237248) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 103916399648923) (lf 7379562407478526738462) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101304993) (lf 87970057420808) (lf 15101304993) (lf 15101304993)) (lf 14093884496544365527102)) (node (node (lf 1279072873654419468) (lf 1143993478645252112) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 13490495621) (lf 1080966176693944378) (lf 13490495621) (lf 13490495621)) (node (lf 108807751488355205487820840) (lf 7231862345302922264590) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3162407))) (node (node (node (lf 4630683653) (lf 3178861) (lf 4630683653) (lf 4630683653)) (node (lf 128104447402121) (lf 1116985074618007580) (lf 128104447402121) (lf 128104447402121)) (node (lf 15101173961) (lf 138551887888456) (lf 15101173961) (lf 15101173961)) (node (lf 16040943823) (lf 8560036937906308562980) (lf 16040943823) (lf 16040943823))) (node (node (lf 15944059559947) (lf 102265520603164) (lf 15944059559947) (lf 15944059559947)) (node (lf 11216124835161333628944) (lf 1135030259721961500) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 16711885001) (lf 9298240000213807661152) (lf 16711885001) (lf 16711885001)) (node (lf 136905775456441) (lf 134152364916786) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12013707411) (lf 16644333688) (lf 12013707411) (lf 12013707411)) (node (lf 138551351550138) (lf 9372062969021915398174) (lf 138551351550138) (lf 138551351550138)) (node (lf 1990891) (lf 1044909887320358920) (lf 1990891) (lf 1990891)) (lf 3318163)) (node (node (lf 8191210140627843072142) (lf 837764098355052560) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12101532535098123534404) (lf 1144046258291196016) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 132506789159081) (lf 747685509006147604) (lf 132506789159081) (lf 132506789159081)) (lf 3309875))) (node (node (node (lf 2617368583) (lf 3252619) (lf 2617368583) (lf 2617368583)) (node (lf 12550774955) (lf 123151745187868) (lf 12550774955) (lf 12550774955)) (node (lf 942163) (lf 136355548954736) (lf 942163) (lf 942163)) (node (lf 16175194345) (lf 107763145932836) (lf 16175194345) (lf 16175194345))) (node (node (lf 918813498284261508) (lf 918841536971112478) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 64325255864357) (lf 900814494077878302) (lf 64325255864357) (lf 64325255864357)) (node (lf 1827019) (lf 1826976) (lf 1827019) (lf 1827019)) (node (lf 8523833403) (lf 15973449838) (lf 8523833403) (lf 8523833403))) (node (node (lf 188423) (lf 1135012670153392192) (lf 188423) (lf 188423)) (node (lf 12819325087) (lf 7600896320263237877800) (lf 12819325087) (lf 12819325087)) (node (lf 6778560549) (lf 8781289767206029213708) (lf 6778560549) (lf 6778560549)) (lf 3244303)) (node (node (lf 1351843) (lf 109960827043856) (lf 1351843) (lf 1351843)) (node (lf 5302231115) (lf 1080966172666970164) (lf 5302231115) (lf 5302231115)) (node (lf 16846282987) (lf 97866467393556) (lf 16846282987) (lf 16846282987)) (lf 3522881))) (node (node (node (lf 2751602697) (lf 3539325) (lf 2751602697) (lf 2751602697)) (node (lf 130303739076749) (lf 918836583665713180) (lf 130303739076749) (lf 130303739076749)) (node (lf 729111) (lf 9298086856935755857978) (lf 729111) (lf 729111)) (node (lf 68727597867061) (lf 11408900138) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10671497359) (lf 1335348) (lf 10671497359) (lf 10671497359)) (node (lf 8120639529) (lf 102265185058846) (lf 8120639529) (lf 8120639529)) (node (lf 1810637) (lf 720652915320127496) (lf 1810637) (lf 1810637)) (lf 1711436585663037532)) (node (node (lf 3959660571) (lf 1135043458626453624) (lf 3959660571) (lf 3959660571)) (node (lf 869299194305118368) (lf 131952938975284) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15638257863) (lf 93467883945996) (lf 15638257863) (lf 15638257863)) (lf 3391773)) (node (node (lf 1324114368224616482) (lf 9150449830861283524624) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 112713566560397) (lf 1135020364117164084) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104396091621) (lf 828752502127525924) (lf 139104396091621) (lf 139104396091621)) (lf 3391821))))) (node (node (node (node (node (lf 90117) (lf 3440975) (lf 90117) (lf 90117)) (node (lf 1035920284480454790) (lf 9371873810140984098832) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14832738445) (lf 1135039055815114804) (lf 14832738445) (lf 14832738445)) (node (lf 139104127590605) (lf 11141382182) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 92918464454791) (lf 3473791) (lf 92918464454791) (lf 92918464454791)) (node (lf 1062952877763674252) (lf 1135009369000722460) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 974919) (lf 9298239979323086733370) (lf 974919) (lf 974919)) (node (lf 16980549875) (lf 127554758180906) (lf 16980549875) (lf 16980549875))) (node (node (lf 10671480967) (lf 112163272884276) (lf 10671480967) (lf 10671480967)) (node (lf 16644513960) (lf 123155906297886) (lf 16644513960) (lf 16644513960)) (node (lf 1040479) (lf 7231754255613330292744) (lf 1040479) (lf 1040479)) (lf 139104664395965)) (node (node (lf 10671579283) (lf 94567663894544) (lf 10671579283) (lf 10671579283)) (node (lf 1597507) (lf 13423181896) (lf 1597507) (lf 1597507)) (node (lf 16577781927) (lf 101164465455116) (lf 16577781927) (lf 16577781927)) (lf 3359007))) (node (node (node (lf 1597587) (lf 3514795) (lf 1597587) (lf 1597587)) (node (lf 57728185999397) (lf 927828389891653660) (lf 57728185999397) (lf 57728185999397)) (node (lf 131405532717199) (lf 113262583201856) (lf 131405532717199) (lf 131405532717199)) (node (lf 13503584177088541573222) (lf 12751994942) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 9597722763) (lf 1135014318145765392) (lf 9597722763) (lf 9597722763)) (node (lf 130854635749518) (lf 1080976068271767580) (lf 130854635749518) (lf 130854635749518)) (node (lf 6510288969) (lf 9150512912042392404040) (lf 6510288969) (lf 6510288969)) (node (lf 1144050661371822310) (lf 15570108464) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 88520417992841) (lf 13691543628) (lf 88520417992841) (lf 88520417992841)) (node (lf 7010609527555859234970) (lf 9371810767442782191646) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 876647) (lf 738665108900970504) (lf 876647) (lf 876647)) (lf 1148555360443678942)) (node (node (lf 10551960982613777367054) (lf 7379409277394614468624) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 5302198343) (lf 1117002670294368328) (lf 5302198343) (lf 5302198343)) (node (lf 132506789404841) (lf 93468018163726) (lf 132506789404841) (lf 132506789404841)) (lf 3162411))) (node (node (node (lf 13221568645) (lf 3162479) (lf 13221568645) (lf 13221568645)) (node (lf 828755251310133384) (lf 109962706092060) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 16174915729) (lf 138552156323916) (lf 16174915729) (lf 16174915729)) (node (lf 9372026984762366017742) (lf 1044925280483147812) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 9887580933094851559428) (lf 131948911812636) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 133053390676130) (lf 1135043453861691420) (lf 133053390676130) (lf 133053390676130)) (node (lf 680011) (lf 630578720192692232) (lf 680011) (lf 680011)) (node (lf 1121531563521933528) (lf 12617973816) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1220629) (lf 17047249022) (lf 1220629) (lf 1220629)) (node (lf 69823350956091) (lf 900812289283096616) (lf 69823350956091) (lf 69823350956091)) (node (lf 1597603) (lf 8560117987306438590472) (lf 1597603) (lf 1597603)) (lf 3178761)) (node (node (lf 123708011454609) (lf 837748699420852240) (lf 123708011454609) (lf 123708011454609)) (node (lf 128106595147973) (lf 13690830900) (lf 128106595147973) (lf 128106595147973)) (node (lf 9150634525732254580904) (lf 10738630676) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3359035))) (node (node (node (lf 10134610055) (lf 3473785) (lf 10134610055) (lf 10134610055)) (node (lf 12550758539) (lf 12885426204) (lf 12550758539) (lf 12550758539)) (node (lf 14832672917) (lf 139654889193596) (lf 14832672917) (lf 14832672917)) (node (lf 7986896947) (lf 93469628776486) (lf 7986896947) (lf 7986896947))) (node (node (lf 1171471) (lf 107213658423336) (lf 1171471) (lf 1171471)) (node (lf 11363716797751741415444) (lf 1144008873956327454) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 2056347) (lf 14966734898) (lf 2056347) (lf 2056347)) (node (lf 17114816755) (lf 127556503011396) (lf 17114816755) (lf 17114816755))) (node (node (lf 3825377289) (lf 1008918479804039244) (lf 3825377289) (lf 3825377289)) (node (lf 1581121) (lf 7527136365566029725736) (lf 1581121) (lf 1581121)) (node (lf 16443613413) (lf 738678309214519308) (lf 16443613413) (lf 16443613413)) (lf 3440913)) (node (node (lf 10773132748219717271556) (lf 136349106503696) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 13758980235) (lf 1135012667535654964) (lf 13758980235) (lf 13758980235)) (node (lf 68726792478797) (lf 9002866873271107174420) (lf 68726792478797) (lf 68726792478797)) (lf 3260741)))) (node (node (node (node (lf 1138821) (lf 3359063) (lf 1138821) (lf 1138821)) (node (lf 22542605918217) (lf 9298239956233342550032) (lf 22542605918217) (lf 22542605918217)) (node (lf 8707854107422429315212) (lf 1144052852273938484) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298240007368016167116) (lf 12617777200) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 756683911430455428) (lf 112163272884259) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 16040419495) (lf 927847081589604380) (lf 16040419495) (lf 16040419495)) (node (lf 1827033) (lf 7527172407557188288576) (lf 1827033) (lf 1827033)) (node (lf 16980549861) (lf 11945787440) (lf 16980549861) (lf 16980549861))) (node (node (lf 1187857) (lf 138551552344116) (lf 1187857) (lf 1187857)) (node (lf 34638576115755) (lf 139648580960286) (lf 34638576115755) (lf 34638576115755)) (node (lf 2089183) (lf 6124958618387998687240) (lf 2089183) (lf 2089183)) (lf 1139548161054572732)) (node (node (lf 12550627467) (lf 864770297587531792) (lf 12550627467) (lf 12550627467)) (node (lf 1663171) (lf 16107536496) (lf 1663171) (lf 1663171)) (node (lf 66528037642343) (lf 127552744914956) (lf 66528037642343) (lf 66528037642343)) (lf 3490079))) (node (node (node (lf 1409359877) (lf 3309923) (lf 1409359877) (lf 1409359877)) (node (lf 57727649128457) (lf 1134993975837704220) (lf 57727649128457) (lf 57727649128457)) (node (lf 16174932173) (lf 138551351017536) (lf 16174932173) (lf 16174932173)) (node (lf 140203907735783) (lf 15570567272) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10403045515) (lf 89620801110044) (lf 10403045515) (lf 10403045515)) (node (lf 62125695639569) (lf 1008919572671741980) (lf 62125695639569) (lf 62125695639569)) (node (lf 729161) (lf 9298086866831360507980) (lf 729161) (lf 729161)) (node (lf 13872496543863466164312) (lf 846777896961245234) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 9731940489) (lf 15033720928) (lf 9731940489) (lf 9731940489)) (node (lf 9224218816401005428890) (lf 9150503881753393463326) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1990885) (lf 8781388844198808289288) (lf 1990885) (lf 1990885)) (lf 9408965512754617893054)) (node (node (lf 88521357582479) (lf 9297870661063897497616) (lf 88521357582479) (lf 88521357582479)) (node (lf 15503794375) (lf 1144026467081896012) (lf 15503794375) (lf 15503794375)) (node (lf 136905372803301) (lf 101164599672846) (lf 136905372803301) (lf 136905372803301)) (lf 3326251))) (node (node (node (lf 11074183301) (lf 3408241) (lf 11074183301) (lf 11074183301)) (node (lf 1044936279962452104) (lf 131952938975260) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 16175079569) (lf 136353267253326) (lf 16175079569) (lf 16175079569)) (node (lf 62129856913457) (lf 846777896021721124) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 9887797112474236461060) (lf 136352529055772) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 31339638579237) (lf 7084306415907579953182) (lf 31339638579237) (lf 31339638579237)) (node (lf 614427) (lf 882782498349154316) (lf 614427) (lf 614427)) (node (lf 1121531562716496056) (lf 129754720993336) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 3557007381) (lf 1008913531397734458) (lf 3557007381) (lf 3557007381)) (node (lf 1432213954964701214) (lf 105564391079976) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 7852597349) (lf 129751499767816) (lf 7852597349) (lf 7852597349)) (lf 3326217)) (node (node (lf 1008911880453079184) (lf 1008885487811067920) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13490495625) (lf 16643981364) (lf 13490495625) (lf 13490495625)) (node (lf 7449976939) (lf 846770198366470164) (lf 7449976939) (lf 7449976939)) (lf 3277119))) (node (node (node (lf 13356032135) (lf 3219847) (lf 13356032135) (lf 13356032135)) (node (lf 95119232770189) (lf 15033171996) (lf 95119232770189) (lf 95119232770189)) (node (lf 120960776175764) (lf 9150485882748046737466) (lf 120960776175764) (lf 120960776175764)) (node (lf 16577880243) (lf 8560118003799113007142) (lf 16577880243) (lf 16577880243))) (node (node (lf 9961593089371192508422) (lf 1080956277062393896) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 66524816023605) (lf 900806791724957726) (lf 66524816023605) (lf 66524816023605)) (node (lf 6510321693) (lf 1540191) (lf 6510321693) (lf 6510321693)) (node (lf 16846250171) (lf 130857453863016) (lf 16846250171) (lf 16846250171))) (node (node (lf 10330573028832359645192) (lf 1135020366734786638) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 175926223028272) (lf 9371810772940340330536) (lf 175926223028272) (lf 175926223028272)) (node (lf 16443547813) (lf 6125057699778824273932) (lf 16443547813) (lf 16443547813)) (lf 3375385)) (node (node (lf 125905692598437) (lf 8264979093723850162192) (lf 125905692598437) (lf 125905692598437)) (node (lf 12249124504285601153092) (lf 1135017065582231604) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 13429734148749317144652) (lf 129752305074196) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3375433)))) (node (node (node (node (lf 1138823) (lf 3391835) (lf 1138823) (lf 1138823)) (node (lf 57727649128487) (lf 756691601501437980) (lf 57727649128487) (lf 57727649128487)) (node (lf 12322920488879339946054) (lf 113262180548666) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 9298226494919463764140) (lf 1310768) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 900812294115631238) (lf 10939924496) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 12819161231) (lf 1135012667535654940) (lf 12819161231) (lf 12819161231)) (node (lf 1827015) (lf 8265069192104676802624) (lf 1827015) (lf 1827015)) (node (lf 8121147495) (lf 107764756545584) (lf 8121147495) (lf 8121147495))) (node (node (lf 26939175837705) (lf 12483584058) (lf 26939175837705) (lf 26939175837705)) (node (lf 105016045559987) (lf 9150422816960100646942) (lf 105016045559987) (lf 105016045559987)) (node (lf 1585320401457348696) (lf 720657313366704136) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 2089087)) (node (node (lf 1279072873654468628) (lf 1080943082922541072) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 11953940561512599404548) (lf 900822191598796858) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 66528037642281) (lf 87970460073998) (lf 66528037642281) (lf 66528037642281)) (lf 3227941))) (node (node (node (lf 2483134469) (lf 3228009) (lf 2483134469) (lf 2483134469)) (node (lf 128104447402149) (lf 900812289282998300) (lf 128104447402149) (lf 128104447402149)) (node (lf 16175079631) (lf 123158724870216) (lf 16175079631) (lf 16175079631)) (node (lf 16175194319) (lf 16375873652) (lf 16175194319) (lf 16175194319))) (node (node (lf 13624500363) (lf 1335324) (lf 13624500363) (lf 13624500363)) (node (lf 1369155862660448272) (lf 1144027563506122780) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 2040025) (lf 9298276019115222040654) (lf 2040025) (lf 2040025)) (node (lf 13872496542763149099064) (lf 104465550524466) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 3422724115) (lf 16107044931) (lf 3422724115) (lf 3422724115)) (node (lf 139100906021037) (lf 9371873817837565493278) (lf 139100906021037) (lf 139100906021037)) (node (lf 1990887) (lf 8560036922513145774088) (lf 1990887) (lf 1990887)) (lf 3227907)) (node (node (lf 8191075032088930599054) (lf 8264898028930557345808) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1646665) (lf 1144037462198173792) (lf 1646665) (lf 1646665)) (node (lf 128108474212521) (lf 127552879132686) (lf 128108474212521) (lf 128108474212521)) (lf 3309873))) (node (node (node (lf 1006706695) (lf 3506545) (lf 1006706695) (lf 1006706695)) (node (lf 1342130965958639626) (lf 105557411659804) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 1080987069697327248) (lf 136354475212896) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 1657386792662138928) (lf 12617809956) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 112711552868493) (lf 878304192522305566) (lf 112711552868493) (lf 112711552868493)) (node (lf 64324987412517) (lf 94568603615262) (lf 64324987412517) (lf 64324987412517)) (node (lf 1810635) (lf 14966489108) (lf 1810635) (lf 1810635)) (node (lf 8389615731) (lf 13154877508) (lf 8389615731) (lf 8389615731))) (node (node (lf 1237015) (lf 1008913531800387648) (lf 1237015) (lf 1237015)) (node (lf 12953575583) (lf 136350717116456) (lf 12953575583) (lf 12953575583)) (node (lf 7315693637) (lf 6124958620587021942796) (lf 7315693637) (lf 7315693637)) (lf 3293453)) (node (node (lf 319523) (lf 1143993478645448720) (lf 319523) (lf 319523)) (node (lf 15638012041) (lf 918836583665713204) (lf 15638012041) (lf 15638012041)) (node (lf 16846266603) (lf 9932505108) (lf 16846266603) (lf 16846266603)) (lf 3440961))) (node (node (node (lf 4899020807) (lf 3441021) (lf 4899020807) (lf 4899020807)) (node (lf 130303739125901) (lf 17046683676) (lf 130303739125901) (lf 130303739125901)) (node (lf 729171) (lf 9298077849736501100602) (lf 729171) (lf 729171)) (node (lf 68727597867123) (lf 107763280150566) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 9731956875) (lf 1597612) (lf 9731956875) (lf 9731956875)) (node (lf 4362543145) (lf 1116979577059967006) (lf 4362543145) (lf 4362543145)) (node (lf 1843421) (lf 15571083368) (lf 1843421) (lf 1843421)) (lf 1711436586065756268)) (node (node (lf 2080612379) (lf 1135030264486920288) (lf 2080612379) (lf 2080612379)) (node (lf 106115691421857) (lf 1409076) (lf 106115691421857) (lf 106115691421857)) (node (lf 7449927719) (lf 90169349013516) (lf 7449927719) (lf 7449927719)) (lf 3490073)) (node (node (lf 1026913085091496068) (lf 7379562399781945344016) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15906480331) (lf 1135019264605519924) (lf 15906480331) (lf 15906480331)) (node (lf 139104127639757) (lf 765702107344224292) (lf 139104127639757) (lf 139104127639757)) (lf 3490121)))) (node (node (node (node (lf 1204363) (lf 3408225) (lf 1204363) (lf 1204363)) (node (lf 31339370061861) (lf 837756396002066460) (lf 31339370061861) (lf 31339370061861)) (node (lf 100949364644899552838074382) (lf 138550948364346) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 69826572574823) (lf 1044936279357980728) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 2885787659) (lf 864780748316999696) (lf 2885787659) (lf 2885787659)) (node (lf 104465014505614) (lf 1080973869248479260) (lf 104465014505614) (lf 104465014505614)) (node (lf 1630359) (lf 9298167925027583557696) (lf 1630359) (lf 1630359)) (node (lf 17114800375) (lf 1062953972912341040) (lf 17114800375) (lf 17114800375))) (node (node (lf 1225005488064790536) (lf 12885450816) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 138001394393267) (lf 7600923336363444011038) (lf 138001394393267) (lf 138001394393267)) (node (lf 15101272225) (lf 103364831543304) (lf 15101272225) (lf 15101272225)) (lf 14093884494345342271550)) (node (node (lf 1302559) (lf 6198817656675055681552) (lf 1302559) (lf 1302559)) (node (lf 15369609413) (lf 1116994973712973882) (lf 15369609413) (lf 15369609413)) (node (lf 108807456308923179341512744) (lf 8781388847497343172622) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3211559))) (node (node (node (lf 4630814725) (lf 3195245) (lf 4630814725) (lf 4630814725)) (node (lf 101716168319113) (lf 1134999473395925020) (lf 101716168319113) (lf 101716168319113)) (node (lf 16174915785) (lf 139651399532616) (lf 16174915785) (lf 16174915785)) (node (lf 140203773452495) (lf 91270471270436) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 42333143932939) (lf 107214866432028) (lf 42333143932939) (lf 42333143932939)) (node (lf 1466419) (lf 1144037459110920220) (lf 1466419) (lf 1466419)) (node (lf 761939) (lf 9298276029010826690656) (lf 761939) (lf 761939)) (node (lf 136905641238745) (lf 855787295641944120) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10403111059) (lf 16643981379) (lf 10403111059) (lf 10403111059)) (node (lf 138551150198956) (lf 9372080983420424912926) (lf 138551150198956) (lf 138551150198956)) (node (lf 1925315) (lf 9127198728) (lf 1925315) (lf 1925315)) (lf 3326211)) (node (node (lf 8191210140077751713934) (lf 1080958478233501712) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12101460469257547055112) (lf 1144050656337707128) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 136904835670185) (lf 765699907515662356) (lf 136904835670185) (lf 136904835670185)) (lf 3375413))) (node (node (node (lf 9597689991) (lf 3375481) (lf 9597689991) (lf 9597689991)) (node (lf 11611234443) (lf 131948911951900) (lf 11611234443) (lf 11611234443)) (node (lf 679955) (lf 138554572243056) (lf 679955) (lf 679955)) (node (lf 16175177961) (lf 127554355527716) (lf 16175177961) (lf 16175177961))) (node (node (lf 7527046280383705464964) (lf 1116982328389730334) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 64325255864341) (lf 918828892587393054) (lf 64325255864341) (lf 64325255864341)) (node (lf 2056415) (lf 14966620196) (lf 2056415) (lf 2056415)) (node (lf 17114833147) (lf 16376103028) (lf 17114833147) (lf 17114833147))) (node (node (lf 10671546515) (lf 918844288233209928) (lf 10671546515) (lf 10671546515)) (node (lf 17114325179) (lf 8264979106917989695528) (lf 17114325179) (lf 17114325179)) (node (lf 15906709733) (lf 78074720927756) (lf 15906709733) (lf 15906709733)) (lf 3260687)) (node (node (lf 1368227) (lf 112159850332176) (lf 1368227) (lf 1368227)) (node (lf 7181279307) (lf 1135009369000722484) (lf 7181279307) (lf 7181279307)) (node (lf 16040943819) (lf 846777894947979284) (lf 16040943819) (lf 16040943819)) (lf 3547567))) (node (node (node (lf 4899086345) (lf 3359103) (lf 4899086345) (lf 4899086345)) (node (lf 130304812884109) (lf 927843783054671900) (lf 130304812884109) (lf 130304812884109)) (node (lf 680007) (lf 9371873833230728282170) (lf 680007) (lf 680007)) (node (lf 68727329300533) (lf 97867943788586) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 113810124972175) (lf 548916) (lf 113810124972175) (lf 113810124972175)) (node (lf 136902151184553) (lf 105563719991326) (lf 136902151184553) (lf 136902151184553)) (node (lf 2072797) (lf 6051162634893771505672) (lf 2072797) (lf 2072797)) (lf 139105067245805)) (node (node (lf 2080595987) (lf 1144050657881211000) (lf 2080595987) (lf 2080595987)) (node (lf 106115624304824) (lf 136350985551924) (lf 106115624304824) (lf 106115624304824)) (node (lf 15638257831) (lf 882782497342357516) (lf 15638257831) (lf 15638257831)) (lf 3440925)) (node (node (lf 10847144904496058220550) (lf 9298059812248247402512) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14832738501) (lf 1144027563506122804) (lf 14832738501) (lf 14832738501)) (node (lf 132507057823917) (lf 882795697656070180) (lf 132507057823917) (lf 132507057823917)) (lf 3457357))))) (node (node (node (node (node (lf 90119) (lf 3457359) (lf 90119) (lf 90119)) (node (lf 1384489) (lf 8855446040869469945872) (lf 1384489) (lf 1384489)) (node (lf 15906480269) (lf 1144046255204073524) (lf 15906480269) (lf 15906480269)) (node (lf 139104127590573) (lf 882798996190953514) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 92918464454789) (lf 3506559) (lf 92918464454789) (lf 92918464454789)) (node (lf 1062952877763625100) (lf 1144016568389681180) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 581655) (lf 9298276008120105762874) (lf 581655) (lf 581655)) (node (lf 139104933028069) (lf 129753781469226) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13892706439) (lf 123158389325876) (lf 13892706439) (lf 13892706439)) (node (lf 136352328261800) (lf 131951999451166) (lf 136352328261800) (lf 136352328261800)) (node (lf 778271) (lf 76974940848136) (lf 778271) (lf 778271)) (lf 139104127525053)) (node (node (lf 10671579275) (lf 79168327090192) (lf 10671579275) (lf 10671579275)) (node (lf 565315) (lf 13691617356) (lf 565315) (lf 565315)) (node (lf 15503777959) (lf 882808890453426188) (lf 15503777959) (lf 15503777959)) (lf 3408159))) (node (node (node (lf 7158066364012550996100) (lf 3539297) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727112224777) (lf 1008893184392282140) (lf 57727112224777) (lf 57727112224777)) (node (lf 8781650092016033906830) (lf 123158187999296) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13503521126143666995278) (lf 13154648132) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 10403029131) (lf 1143993478645309456) (lf 10403029131) (lf 10403029131)) (node (lf 1071961176328683662) (lf 1117004865827602460) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 8120967257) (lf 9298086864632337252424) (lf 8120967257) (lf 8120967257)) (node (lf 2039929) (lf 15838576688) (lf 2039929) (lf 2039929))) (node (node (lf 9731956873) (lf 13690830915) (lf 9731956873) (lf 9731956873)) (node (lf 9224227824150620029098) (lf 9150485867354883948574) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 106994141370981130044981282) (lf 6789140484234552836104) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 1148555360443547838)) (node (node (lf 86441664369572064459407374) (lf 7600770206279531741200) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 6912860231) (lf 1144024268058640456) (lf 6912860231) (lf 6912860231)) (node (lf 136904835915977) (lf 103363622862862) (lf 136904835915977) (lf 136904835915977)) (lf 3195179))) (node (node (node (lf 10000375941) (lf 3285391) (lf 10000375941) (lf 10000375941)) (node (lf 1044936279962468516) (lf 112161729380380) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 16175079625) (lf 139651667968076) (lf 16175079625) (lf 16175079625)) (node (lf 1974385) (lf 11006246948) (lf 1974385) (lf 1974385))) (node (node (lf 9887797105876965343236) (lf 131952334995484) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 133052920774802) (lf 1144050653250650140) (lf 133052920774802) (lf 133052920774802)) (node (lf 1007699) (lf 1004407179635572744) (lf 1007699) (lf 1007699)) (node (lf 1121531563521933496) (lf 104465953177656) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1946329107) (lf 918841538850160698) (lf 1946329107) (lf 1946329107)) (node (lf 69823350956063) (lf 1008898681950601256) (lf 69823350956063) (lf 69823350956063)) (node (lf 8929278100447367282850) (lf 101164197019656) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3211529)) (node (node (lf 105563922088080) (lf 900799095143563280) (lf 105563922088080) (lf 105563922088080)) (node (lf 128106595147913) (lf 13825065012) (lf 128106595147913) (lf 128106595147913)) (node (lf 9150666052579047833768) (lf 846766899831537684) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3391803))) (node (node (node (lf 11208351879) (lf 3506553) (lf 11208351879) (lf 11208351879)) (node (lf 15772115115) (lf 13422362652) (lf 15772115115) (lf 15772115115)) (node (lf 16443482261) (lf 9298023806540972556346) (lf 16443482261) (lf 16443482261)) (node (lf 16577896691) (lf 828753594659766310) (lf 16577896691) (lf 16577896691))) (node (node (lf 43431850270731) (lf 13087604776) (lf 43431850270731) (lf 43431850270731)) (node (lf 1515577) (lf 10603626526) (lf 1515577) (lf 1515577)) (node (lf 1126021967398912154) (lf 12348710968) (lf 1126021967398912154) (lf 1126021967398912154)) (node (lf 17114816747) (lf 129755526299716) (lf 17114816747) (lf 17114816747))) (node (node (lf 1261038683465875464) (lf 1117004870861127756) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 35738356228145) (lf 8265006128515753967656) (lf 35738356228145) (lf 35738356228145)) (node (lf 15906676933) (lf 87970325856268) (lf 15906676933) (lf 15906676933)) (lf 3457297)) (node (node (lf 10773348921001831055364) (lf 138548129792016) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8634004080183119200394) (lf 918844280247222324) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68727060930637) (lf 104463537258516) (lf 68727060930637) (lf 68727060930637)) (lf 3293509)))) (node (node (node (node (lf 1204357) (lf 3424599) (lf 1204357) (lf 1204357)) (node (lf 57727112241189) (lf 9372026932528314974224) (lf 57727112241189) (lf 57727112241189)) (node (lf 1695823) (lf 105565599039546) (lf 1695823) (lf 1695823)) (node (lf 9298240007368016167084) (lf 127554087092272) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 900799099506311300) (lf 136352529055779) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12819193999) (lf 1008911876090232860) (lf 12819193999) (lf 12819193999)) (node (lf 1777863) (lf 7600959383852160712768) (lf 1777863) (lf 1777863)) (node (lf 1135043461982863588) (lf 103366441500720) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 9346855575561) (lf 139646432870435) (lf 9346855575561) (lf 9346855575561)) (node (lf 11585104751532957909018) (lf 7379535385880762466334) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1826975) (lf 846754804398145544) (lf 1826975) (lf 1826975)) (lf 1139548160517701820)) (node (node (lf 837756402512576650) (lf 900799095143366672) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1613893) (lf 16644407416) (lf 1613893) (lf 1613893)) (node (lf 66527500755017) (lf 129751768203276) (lf 66527500755017) (lf 66527500755017)) (lf 3522847))) (node (node (node (lf 2483101701) (lf 3342691) (lf 2483101701) (lf 2483101701)) (node (lf 57728185999369) (lf 1144001175226662940) (lf 57728185999369) (lf 57728185999369)) (node (lf 13893214353) (lf 139650862661696) (lf 13893214353) (lf 13893214353)) (node (lf 16175194343) (lf 1071986464424575084) (lf 16175194343) (lf 16175194343))) (node (node (lf 11476787339) (lf 92369915805724) (lf 11476787339) (lf 11476787339)) (node (lf 62126769446929) (lf 1080977167783411740) (lf 62126769446929) (lf 62126769446929)) (node (lf 991321) (lf 9298167931624653324364) (lf 991321) (lf 991321)) (node (lf 13872496543863466164280) (lf 101167015591986) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10805715085) (lf 15033983072) (lf 10805715085) (lf 10805715085)) (node (lf 9224227823600260169882) (lf 9298077834343338311710) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876163) (lf 90169080578056) (lf 1876163) (lf 1876163)) (lf 3162371)) (node (node (lf 105014166282391) (lf 756683905725431824) (lf 105014166282391) (lf 105014166282391)) (node (lf 13490512007) (lf 1144027566593523790) (lf 13490512007) (lf 13490512007)) (node (lf 132506789388457) (lf 12617629710) (lf 132506789388457) (lf 132506789388457)) (lf 3178801))) (node (node (node (lf 13221666949) (lf 3441009) (lf 13221666949) (lf 13221666949)) (node (lf 1400875) (lf 136350985551900) (lf 1400875) (lf 1400875)) (node (lf 1080987069697327304) (lf 138552290541646) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 62129722695729) (lf 8560118002699601379364) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 95117487743115) (lf 138551552344092) (lf 95117487743115) (lf 95117487743115)) (node (lf 31339638579221) (lf 7379454321087469649950) (lf 31339638579221) (lf 31339638579221)) (node (lf 1007643) (lf 1062926485121818636) (lf 1007643) (lf 1007643)) (node (lf 1121530463204868280) (lf 130854232637496) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 29139004465157) (lf 1135009371618508858) (lf 29139004465157) (lf 29139004465157)) (node (lf 12953575611) (lf 109962437656616) (lf 12953575611) (lf 12953575611)) (node (lf 7047258181) (lf 130851011411976) (lf 7047258181) (lf 7047258181)) (lf 3178765)) (node (node (lf 1008911880453079184) (lf 1080943082922737680) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 128107668906181) (lf 16912449588) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315742763) (lf 9002776801278559600660) (lf 7315742763) (lf 7315742763)) (lf 3350935))) (node (node (node (lf 7305658333200028598407) (lf 3375485) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130303739125925) (lf 16107044892) (lf 130303739125925) (lf 130303739125925)) (node (lf 134155184308372) (lf 9298059835337991585850) (lf 134155184308372) (lf 134155184308372)) (node (lf 16846315699) (lf 101166210285606) (lf 16846315699) (lf 16846315699))) (node (node (lf 9961593097067841052682) (lf 1135014319756378152) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 3825639465) (lf 918821190502875166) (lf 3825639465) (lf 3825639465)) (node (lf 8389369933) (lf 1827004) (lf 8389369933) (lf 8389369933)) (node (lf 2072701) (lf 134155988795496) (lf 2072701) (lf 2072701))) (node (node (lf 1261056277933637640) (lf 1080987068958376032) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 1441187619047669808) (lf 8855446054063609479208) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15369543845) (lf 7231862344203410636812) (lf 15369543845) (lf 15369543845)) (lf 3408153)) (node (node (lf 774711505958748292) (lf 9150422809263519252496) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 12249052438445024641036) (lf 1144024264971190324) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 13429788191944845590604) (lf 130851816718356) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3408201)))) (node (node (node (node (lf 1204359) (lf 3490139) (lf 1204359) (lf 1204359)) (node (lf 31338833174537) (lf 94568603435036) (lf 31338833174537) (lf 31338833174537)) (node (lf 12322848423038629232654) (lf 123157785346106) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 9298240007367613317292) (lf 828760198708920370) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 900812294115631236) (lf 9664225296) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 16040583335) (lf 1144019866924613660) (lf 16040583335) (lf 16040583335)) (node (lf 2023647) (lf 9298086860234290741312) (lf 2023647) (lf 2023647)) (node (lf 8523800691) (lf 127555966140464) (lf 8523800691) (lf 8523800691))) (node (node (lf 1224988445433233416) (lf 13087752250) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 105016045559963) (lf 9297996769550045495326) (lf 105016045559963) (lf 105016045559963)) (node (lf 1585320401457348696) (lf 81372987424776) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 14093884496544902529118)) (node (node (lf 1279072873654468620) (lf 1116971880478375952) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 13758963909) (lf 918836590108311610) (lf 13758963909) (lf 13758963909)) (node (lf 62129453998121) (lf 1071944681774759950) (lf 62129453998121) (lf 62129453998121)) (lf 3309861))) (node (node (node (lf 4630618117) (lf 3309929) (lf 4630618117) (lf 4630618117)) (node (lf 101716168335497) (lf 1008898681950502940) (lf 101716168335497) (lf 101716168335497)) (node (lf 15101190289) (lf 131954818023496) (lf 15101190289) (lf 15101190289)) (node (lf 140203773485263) (lf 747687701318516772) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 7453250302387237781643) (lf 548892) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1369155863667154960) (lf 1080987063388209180) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 15101272265) (lf 9372081009808703979598) (lf 15101272265) (lf 15101272265)) (node (lf 136905775554793) (lf 127555295051826) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10134659219) (lf 16107724912) (lf 10134659219) (lf 10134659219)) (node (lf 139101174472877) (lf 9150666011339979096094) (lf 139101174472877) (lf 139101174472877)) (node (lf 1892547) (lf 828737101985349640) (lf 1892547) (lf 1892547)) (lf 3252619)) (node (node (lf 8191210140627843104918) (lf 8855193839290336739344) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729259986953) (lf 1117024660526923888) (lf 57729259986953) (lf 57729259986953)) (node (lf 136905372803273) (lf 129751902421006) (lf 136905372803273) (lf 136905372803273)) (lf 3162419))) (node (node (node (lf 2617319431) (lf 3178869) (lf 2617319431) (lf 2617319431)) (node (lf 10994736881380117200906) (lf 109955995041820) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1080987069697294480) (lf 138553498501216) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 132507192107241) (lf 104464611000356) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 112711552835717) (lf 864780749256523806) (lf 112711552835717) (lf 112711552835717)) (node (lf 64324987412501) (lf 11544018974) (lf 64324987412501) (lf 64324987412501)) (node (lf 2056413) (lf 12617777235) (lf 2056413) (lf 2056413)) (node (lf 8389615723) (lf 15570796648) (lf 8389615723) (lf 8389615723))) (node (node (lf 188435) (lf 1080969474624847936) (lf 188435) (lf 188435)) (node (lf 17114341567) (lf 138549740404776) (lf 17114341567) (lf 17114341567)) (node (lf 7315693605) (lf 639588116121894924) (lf 7315693605) (lf 7315693605)) (lf 3326221)) (node (node (lf 352291) (lf 102264245534736) (lf 352291) (lf 352291)) (node (lf 8560262138234951729288) (lf 927843783054671924) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906726091) (lf 846774596413046804) (lf 15906726091) (lf 15906726091)) (lf 3473729))) (node (node (node (lf 1140924421) (lf 3473789) (lf 1140924421) (lf 1140924421)) (node (lf 103915460010125) (lf 864793387331960860) (lf 103915460010125) (lf 103915460010125)) (node (lf 729159) (lf 9371864826031473524794) (lf 729159) (lf 729159)) (node (lf 68727329415221) (lf 127554489745446) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 87420906365063) (lf 136352529481848) (lf 87420906365063) (lf 87420906365063)) (node (lf 66524816023593) (lf 1134993975837884446) (lf 66524816023593) (lf 66524816023593)) (node (lf 15101305037) (lf 15973736558) (lf 15101305037) (lf 15101305037)) (lf 1711436586065756252)) (node (node (lf 1946378259) (lf 1144037463741677664) (lf 1946378259) (lf 1946378259)) (node (lf 106115691389089) (lf 102266124582964) (lf 106115691389089) (lf 106115691389089)) (node (lf 16040927463) (lf 846767998806310924) (lf 16040927463) (lf 16040927463)) (lf 3522841)) (node (node (lf 1026915284114751620) (lf 8265006115321614434320) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13758980237) (lf 1144026463994478644) (lf 13758980237) (lf 13758980237)) (node (lf 139104127639725) (lf 90170691289124) (lf 139104127639725) (lf 139104127639725)) (lf 3539273)))) (node (node (node (node (lf 1335435) (lf 3440993) (lf 1335435) (lf 1335435)) (node (lf 26940786647049) (lf 864777994168942620) (lf 26940786647049) (lf 26940786647049)) (node (lf 16040714443) (lf 139650460008506) (lf 16040714443) (lf 16040714443)) (node (lf 69826572574799) (lf 1098979474886524984) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 2885804043) (lf 878307490117713936) (lf 2885804043) (lf 2885804043)) (node (lf 130854635782310) (lf 1135017065582231580) (lf 130854635782310) (lf 130854635782310)) (node (lf 2023575) (lf 9298239982621621616704) (lf 2023575) (lf 2023575)) (node (lf 16712130791) (lf 1071961172301299760) (lf 16712130791) (lf 16712130791))) (node (node (lf 79724190736521) (lf 13087801408) (lf 79724190736521) (lf 79724190736521)) (node (lf 105015911276699) (lf 8265006123018195828766) (lf 105015911276699) (lf 105015911276699)) (node (lf 1013431976714764448) (lf 1044923083607834632) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 115457101795695841518534718)) (node (node (lf 10551960965571011592206) (lf 711647909451644944) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 13758931077) (lf 1144016571477246010) (lf 13758931077) (lf 13758931077)) (node (lf 108807751456828358694338600) (lf 90169483231246) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3227943))) (node (node (node (lf 9463472261) (lf 3244397) (lf 9463472261) (lf 9463472261)) (node (lf 128105521160357) (lf 1144006672784883740) (lf 128105521160357) (lf 128105521160357)) (node (lf 13758963857) (lf 123158993305676) (lf 13758963857) (lf 13758963857)) (node (lf 17114718439) (lf 93469494558756) (lf 17114718439) (lf 17114718439))) (node (node (lf 15944059559941) (lf 109964249595932) (lf 15944059559941) (lf 15944059559941)) (node (lf 32439150206995) (lf 1117024657037197340) (lf 32439150206995) (lf 32439150206995)) (node (lf 761931) (lf 9372081019704308629600) (lf 761931) (lf 761931)) (node (lf 136905641238713) (lf 882808893406216248) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12013723795) (lf 16644595832) (lf 12013723795) (lf 12013723795)) (node (lf 138551351550124) (lf 11544100904) (lf 138551351550124) (lf 138551351550124)) (node (lf 1925283) (lf 97865662087176) (lf 1925283) (lf 1925283)) (lf 3350935)) (node (node (lf 106113677910161) (lf 1116987275252531216) (lf 106113677910161) (lf 106113677910161)) (node (lf 12101532535098123534344) (lf 12482723892) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 9150666052579048063176) (lf 801728704534691860) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3391797))) (node (node (node (lf 10134560903) (lf 3408249) (lf 10134560903) (lf 10134560903)) (node (lf 15772000427) (lf 136347495333916) (lf 15772000427) (lf 15772000427)) (node (lf 16443449541) (lf 139654083887216) (lf 16443449541) (lf 16443449541)) (node (lf 132507124990184) (lf 129753378816036) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 918828891648401546) (lf 1116999920575774750) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 64324987297813) (lf 927836091842150430) (lf 64324987297813) (lf 64324987297813)) (node (lf 1826971) (lf 1004407181648838694) (lf 1826971) (lf 1826971)) (node (lf 16980599027) (lf 127556100358206) (lf 16980599027) (lf 16980599027))) (node (node (lf 10671546503) (lf 1008916280780783688) (lf 10671546503) (lf 10671546503)) (node (lf 140200551866527) (lf 8855274917277769089064) (lf 140200551866527) (lf 140200551866527)) (node (lf 16443580645) (lf 6051198665889813790732) (lf 16443580645) (lf 16443580645)) (lf 3293455)) (node (node (lf 1400995) (lf 113259361976336) (lf 1400995) (lf 1400995)) (node (lf 5167996939) (lf 1144016568389681204) (lf 5167996939) (lf 5167996939)) (node (lf 16040943787) (lf 101165002326036) (lf 16040943787) (lf 16040943787)) (lf 3178821))) (node (node (node (lf 40134926016521) (lf 3383707) (lf 40134926016521) (lf 40134926016521)) (node (lf 846771849111306380) (lf 1008908577555300380) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 974931) (lf 8855446063959214129210) (lf 974931) (lf 974931)) (node (lf 13724918087124272316468) (lf 101166478721066) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 13892722831) (lf 1597492) (lf 13892722831) (lf 13892722831)) (node (lf 12886417576) (lf 109961766567966) (lf 12886417576) (lf 12886417576)) (node (lf 16980353229) (lf 630578717843881992) (lf 16980353229) (lf 16980353229)) (lf 139105067245757)) (node (node (lf 2080595979) (lf 1144052856904466556) (lf 2080595979) (lf 2080595979)) (node (lf 106115624304800) (lf 139649520484404) (lf 106115624304800) (lf 106115624304800)) (node (lf 16577847527) (lf 9395634188) (lf 16577847527) (lf 16577847527)) (lf 3473693)) (node (node (lf 10847144904496058220550) (lf 9371846788543219826704) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15906480325) (lf 1080987063388209204) (lf 15906480325) (lf 15906480325)) (node (lf 139104396091597) (lf 1044925284241702948) (lf 139104396091597) (lf 139104396091597)) (lf 3490125))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3490127) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786663461) (lf 9150593946049359642640) (lf 26940786663461) (lf 26940786663461)) (node (lf 130306960629957) (lf 1135043453861691444) (lf 130306960629957) (lf 130306960629957)) (node (lf 130307497500845) (lf 11409817642) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 110510650499205) (lf 3539327) (lf 110510650499205) (lf 110510650499205)) (node (lf 12819194023) (lf 900825483422728220) (lf 12819194023) (lf 12819194023)) (node (lf 974871) (lf 9372062984415078187066) (lf 974871) (lf 974871)) (node (lf 16980582645) (lf 130853293113386) (lf 16980582645) (lf 16980582645))) (node (node (lf 13892837519) (lf 131954482479156) (lf 13892837519) (lf 13892837519)) (node (lf 136352328261800) (lf 136350046027806) (lf 136352328261800) (lf 136352328261800)) (node (lf 1843423) (lf 720654014831771656) (lf 1843423) (lf 1843423)) (lf 1139548161054703836)) (node (node (lf 12550660251) (lf 9663905808) (lf 12550660251) (lf 12550660251)) (node (lf 1614019) (lf 13825835086) (lf 1614019) (lf 1614019)) (node (lf 9076870068535266164902) (lf 1071960074803331084) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3440927))) (node (node (node (lf 1089541) (lf 3162467) (lf 1089541) (lf 1089541)) (node (lf 31339370061833) (lf 1080950779503951900) (lf 31339370061833) (lf 31339370061833)) (node (lf 13893214409) (lf 131954281152576) (lf 13893214409) (lf 13893214409)) (node (lf 140203907735787) (lf 1062977066146562152) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 11476770955) (lf 1143993478645571600) (lf 11476770955) (lf 11476770955)) (node (lf 35737416572945) (lf 1135019264605519900) (lf 35737416572945) (lf 35737416572945)) (node (lf 794713) (lf 9298276015816687157320) (lf 794713) (lf 794713)) (node (lf 66528440295481) (lf 15972810800) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10805715087) (lf 13691805772) (lf 10805715087) (lf 10805715087)) (node (lf 9224227824150620029082) (lf 9371846796239801221150) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892581) (lf 7231862342004387381256) (lf 1892581) (lf 1892581)) (lf 1148555359906676926)) (node (node (lf 88521357615247) (lf 8855148803294062952464) (lf 88521357615247) (lf 88521357615247)) (node (lf 98531217785703672605851654) (lf 1080976072298594380) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136904835915945) (lf 9529851918) (lf 136904835915945) (lf 136904835915945)) (lf 3244331))) (node (node (node (lf 11074117765) (lf 3342703) (lf 11074117765) (lf 11074117765)) (node (lf 1044928033423917192) (lf 113261241024540) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15101141137) (lf 123159127523406) (lf 15101141137) (lf 15101141137)) (node (lf 62129856946281) (lf 846774597486788644) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9887797112474236461066) (lf 131948912074780) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 1089973376418857106) (lf 1144052852273938460) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 679963) (lf 9127485448) (lf 679963) (lf 679963)) (node (lf 1121531563521802424) (lf 107764488110136) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 29139004465171) (lf 927843788759089210) (lf 29139004465171) (lf 29139004465171)) (node (lf 69823216705567) (lf 1080956277062271016) (lf 69823216705567) (lf 69823216705567)) (node (lf 1876069) (lf 12617580552) (lf 1876069) (lf 1876069)) (lf 3227913)) (node (node (lf 123156108132496) (lf 918813493921480720) (lf 123156108132496) (lf 123156108132496)) (node (lf 14564270277) (lf 15033172020) (lf 14564270277) (lf 14564270277)) (node (lf 9150666052578913616040) (lf 7231862348601457147924) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3506491))) (node (node (node (lf 13355835527) (lf 3539321) (lf 13355835527) (lf 13355835527)) (node (lf 8633913990596238000266) (lf 13690830876) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16443285653) (lf 7527172404258653405242) (lf 16443285653) (lf 16443285653)) (node (lf 16846332147) (lf 1044926379994775590) (lf 16846332147) (lf 16846332147))) (node (node (lf 43432789811215) (lf 878307491728326696) (lf 43432789811215) (lf 43432789811215)) (node (lf 35737953542185) (lf 837756396002246686) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510321741) (lf 14966784056) (lf 6510321741) (lf 6510321741)) (node (lf 17114816699) (lf 130855037943876) (lf 17114816699) (lf 17114816699))) (node (node (lf 1261056275651919880) (lf 1135019269370642508) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1441187619047669808) (lf 8855301938875533361192) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15906676901) (lf 882793497290637324) (lf 15906676901) (lf 15906676901)) (lf 3522833)) (node (node (lf 10773348927598900822020) (lf 139647641436176) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1679437) (lf 1080973869248479284) (lf 1679437) (lf 1679437)) (node (lf 68726792429645) (lf 107762072190996) (lf 68726792429645) (lf 68726792429645)) (lf 3342661)))) (node (node (node (node (lf 1335429) (lf 3490135) (lf 1335429) (lf 1335429)) (node (lf 31339370061863) (lf 9298275985030361579536) (lf 31339370061863) (lf 31339370061863)) (node (lf 61028197556295) (lf 109963645616186) (lf 61028197556295) (lf 61028197556295)) (node (lf 8855504637150434525356) (lf 129753110380592) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7379454313395251101828) (lf 89619861569552) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 16040583339) (lf 1080969471201902620) (lf 16040583339) (lf 16040583339)) (node (lf 2023641) (lf 9150485886046581620800) (lf 2023641) (lf 2023641)) (node (lf 2023543) (lf 1044936275599491120) (lf 2023543) (lf 2023543))) (node (node (lf 26939175854093) (lf 139646432993332) (lf 26939175854093) (lf 26939175854093)) (node (lf 11585104751532957843482) (lf 7600896314765679738910) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1843297) (lf 8781289765007005958152) (lf 1843297) (lf 1843297)) (lf 9335178535360133824700)) (node (node (lf 1279038238836817932) (lf 918813493921284112) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 97926681079912863791333380) (lf 16912842876) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129454227529) (lf 130851279847436) (lf 62129454227529) (lf 62129454227529)) (lf 3178789))) (node (node (node (lf 4630585349) (lf 3178857) (lf 4630585349) (lf 4630585349)) (node (lf 101716168335525) (lf 11274616860) (lf 101716168335525) (lf 101716168335525)) (node (lf 15101190345) (lf 112163608428616) (lf 15101190345) (lf 15101190345)) (node (lf 140203907735759) (lf 15839002732) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 13624270987) (lf 107213658325020) (lf 13624270987) (lf 13624270987)) (node (lf 1369129474381381648) (lf 1117005965339246620) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 1843417) (lf 9372081008709192351820) (lf 1843417) (lf 1843417)) (node (lf 13872496543863466033208) (lf 1098981675117740082) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10805715081) (lf 16107044899) (lf 10805715081) (lf 10805715081)) (node (lf 106115557187757) (lf 8855364983772758523934) (lf 106115557187757) (lf 106115557187757)) (node (lf 1876131) (lf 747672308155727880) (lf 1876131) (lf 1876131)) (lf 3187075)) (node (node (lf 105014166282383) (lf 7084306408210998558736) (lf 105014166282383) (lf 105014166282383)) (node (lf 15503843527) (lf 1080987067414872160) (lf 15503843527) (lf 15503843527)) (node (lf 136904835899593) (lf 8781532962685419290638) (lf 136904835899593) (lf 136904835899593)) (lf 3211569))) (node (node (node (lf 13221798021) (lf 3457393) (lf 13221798021) (lf 13221798021)) (node (lf 1342104577679573002) (lf 139649520484380) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 1008919579920498832) (lf 139651802185806) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 1657386792662171752) (lf 101166076067876) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 112709673787531) (lf 10940039198) (lf 112709673787531) (lf 112709673787531)) (node (lf 64325255864371) (lf 8264898036627138740254) (lf 64325255864371) (lf 64325255864371)) (node (lf 104576584825608356753915930) (lf 9395920908) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2056315) (lf 134152767569976) (lf 2056315) (lf 2056315))) (node (node (lf 10182836931262867980292) (lf 1135014320964337722) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 106115691405471) (lf 123156577386536) (lf 106115691405471) (lf 106115691405471)) (node (lf 7047258149) (lf 720654015100207116) (lf 7047258149) (lf 7047258149)) (lf 3195149)) (node (node (lf 123158188531856) (lf 1116971880478572560) (lf 123158188531856) (lf 123158188531856)) (node (lf 128106595131529) (lf 17046683700) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449960491) (lf 93468420816916) (lf 7449960491) (lf 7449960491)) (lf 3375425))) (node (node (node (lf 1122313) (lf 3391869) (lf 1122313) (lf 1122313)) (node (lf 103915460059277) (lf 16643981340) (lf 103915460059277) (lf 103915460059277)) (node (lf 134154915709076) (lf 9371846811632964010042) (lf 134154915709076) (lf 134154915709076)) (node (lf 1126035163149394098) (lf 882808892198256678) (lf 1126035163149394098) (lf 1126035163149394098))) (node (node (lf 9961593097067841052678) (lf 11544059956) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 66524279119913) (lf 927828389891833886) (lf 66524279119913) (lf 66524279119913)) (node (lf 6241755165) (lf 1044957721847988286) (lf 6241755165) (lf 6241755165)) (node (lf 68727732084845) (lf 130857722298476) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1261056277933621256) (lf 1117015863829921888) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 175926222979120) (lf 9150593959243499175976) (lf 175926222979120) (lf 175926222979120)) (node (lf 7449944167) (lf 8560027917512914272268) (lf 7449944167) (lf 7449944167)) (lf 3424537)) (node (node (lf 1026915284316102818) (lf 9297996761853464100880) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 12249124504285601153036) (lf 1080976068271767604) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 139104396091627) (lf 134150351650836) (lf 139104396091627) (lf 139104396091627)) (lf 3424585)))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 1335431) (lf 1335431)) (node (lf 57728185999399) (lf 86864908501020) (lf 57728185999399) (lf 57728185999399)) (node (lf 12322920488879339945998) (lf 131953878499386) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1957999) (lf 11946688562) (lf 1957999) (lf 1957999))) (node (node (lf 1138699) (lf 13087408144) (lf 1138699) (lf 1138699)) (node (lf 16040386703) (lf 918844280247222300) (lf 16040386703) (lf 16040386703)) (node (lf 1826967) (lf 8855446067257749012544) (lf 1826967) (lf 1826967)) (node (lf 8523800679) (lf 1540144) (lf 8523800679) (lf 8523800679))) (node (node (lf 1225005488064806924) (lf 12885426211) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 103916399648939) (lf 9371783745845017919518) (lf 103916399648939) (lf 103916399648939)) (node (lf 193520556818520) (lf 738678308946083848) (lf 193520556818520) (lf 193520556818520)) (lf 14093884496544902398014)) (node (node (lf 10478164980977407000588) (lf 1134986279256293392) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 15369576645) (lf 1008908582655885370) (lf 15369576645) (lf 15369576645)) (node (lf 66527500509225) (lf 6125057700878335901710) (lf 66527500509225) (lf 66527500509225)) (lf 3326245))) (node (node (node (lf 2483200005) (lf 3342697) (lf 2483200005) (lf 2483200005)) (node (lf 128105521160359) (lf 1080956277062172700) (lf 128105521160359) (lf 128105521160359)) (node (lf 16174932113) (lf 136352864600136) (lf 16174932113) (lf 16174932113)) (node (lf 17114718443) (lf 6789149506826970382372) (lf 17114718443) (lf 17114718443))) (node (node (lf 1155085) (lf 1597468) (lf 1155085) (lf 1155085)) (node (lf 11216124835161333628944) (lf 1117015860944044060) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 16711950553) (lf 9150666047623862812768) (lf 16711950553) (lf 16711950553)) (node (lf 136905775554745) (lf 130853829984306) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10403094675) (lf 16643981347) (lf 10403094675) (lf 10403094675)) (node (lf 105565801365676) (lf 9298275992726942973982) (lf 105565801365676) (lf 105565801365676)) (node (lf 1892515) (lf 103363220209672) (lf 1892515) (lf 1892515)) (lf 3293443)) (node (node (lf 8191210140627843104910) (lf 11543904272) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 57729259970569) (lf 1135039059036438640) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803241) (lf 738678309751390228) (lf 136905372803241) (lf 136905372803241)) (lf 3227955))) (node (node (node (lf 4764803079) (lf 3277173) (lf 4764803079) (lf 4764803079)) (node (lf 10994736881380117200906) (lf 113254932578332) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1080987069563076752) (lf 139653010145376) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 16175194349) (lf 8781532974780047196196) (lf 16175194349) (lf 16175194349))) (node (node (lf 774698310208405636) (lf 900827138461597726) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 31339638464533) (lf 837764099294576670) (lf 31339638464533) (lf 31339638464533)) (node (lf 1810587) (lf 1310803) (lf 1810587) (lf 1810587)) (node (lf 8389615675) (lf 15839232108) (lf 8389615675) (lf 8389615675))) (node (node (lf 253975) (lf 1080971125838446656) (lf 253975) (lf 253975)) (node (lf 140200686117023) (lf 7084387486198430908456) (lf 140200686117023) (lf 140200686117023)) (node (lf 7852564517) (lf 846754804666581004) (lf 7852564517) (lf 7852564517)) (lf 3162383)) (node (node (lf 417827) (lf 105562780467216) (lf 417827) (lf 417827)) (node (lf 1663051) (lf 1008908577555300404) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 9002812830075578630164) (lf 15906726059) (lf 15906726059)) (lf 3506497))) (node (node (node (lf 4899020805) (lf 3506557) (lf 4899020805) (lf 4899020805)) (node (lf 130304812884133) (lf 900822184887795740) (lf 130304812884133) (lf 130304812884133)) (node (lf 974937) (lf 9150512904345811009594) (lf 974937) (lf 974937)) (node (lf 68727597867109) (lf 129753513033766) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 9731956871) (lf 426019) (lf 9731956871) (lf 9731956871)) (node (lf 8120705081) (lf 1144001175226843166) (lf 8120705081) (lf 8120705081)) (node (lf 16980386013) (lf 5239505895649074839560) (lf 16980386013) (lf 16980386013)) (lf 1711436586065690716)) (node (node (lf 1946378251) (lf 1135043456478969976) (lf 1946378251) (lf 1946378251)) (node (lf 106115557171361) (lf 123156845822004) (lf 106115557171361) (lf 106115557171361)) (node (lf 16577798375) (lf 91268860657676) (lf 16577798375) (lf 16577798375)) (lf 3375389)) (node (node (lf 1324080283297005574) (lf 8855301925681393827856) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 130305886871749) (lf 1117005965339246644) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307900154029) (lf 801730904363253796) (lf 130307900154029) (lf 130307900154029)) (lf 3375437)))) (node (node (node (node (lf 1597579) (lf 3473761) (lf 1597579) (lf 1597579)) (node (lf 57727649128485) (lf 900806791724777500) (lf 57727649128485) (lf 57727649128485)) (node (lf 16040714439) (lf 109964048269376) (lf 16040714439) (lf 16040714439)) (node (lf 69826438324303) (lf 12349341752) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 2885902347) (lf 1008913528579162128) (lf 2885902347) (lf 2885902347)) (node (lf 130853293572238) (lf 1144024264971190300) (lf 130853293572238) (lf 130853293572238)) (node (lf 1108007568620961942) (lf 8855355999663247949896) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 17114783987) (lf 12751192112) (lf 17114783987) (lf 17114783987))) (node (node (lf 88520417992845) (lf 13423370312) (lf 88520417992845) (lf 88520417992845)) (node (lf 105015911211163) (lf 9150449838557864919070) (lf 105015911211163) (lf 105015911211163)) (node (lf 843877) (lf 10738532360) (lf 843877) (lf 843877)) (lf 140204578889967)) (node (node (lf 10551960982613777399830) (lf 86871082516496) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8412634141899923931268) (lf 1008916279237279816) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136905372803303) (lf 846767998940528654) (lf 136905372803303) (lf 136905372803303)) (lf 3309863))) (node (node (node (lf 10000343173) (lf 3309933) (lf 10000343173) (lf 10000343173)) (node (lf 128104447385737) (lf 11543150620) (lf 128104447385737) (lf 128104447385737)) (node (lf 16175079629) (lf 131955086458956) (lf 16175079629) (lf 16175079629)) (node (lf 16040911055) (lf 828752495148138532) (lf 16040911055) (lf 16040911055))) (node (node (lf 42333143965709) (lf 112163272884252) (lf 42333143965709) (lf 42333143965709)) (node (lf 11289920812058490978322) (lf 1135039055815114780) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1007709) (lf 9372081028500401651824) (lf 1007709) (lf 1007709)) (node (lf 136905641107641) (lf 1044938479991849016) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12013756563) (lf 16912769148) (lf 12013756563) (lf 12013756563)) (node (lf 1564735) (lf 11274715176) (lf 1564735) (lf 1564735)) (node (lf 1990851) (lf 846777894142672904) (lf 1990851) (lf 1990851)) (lf 3514795)) (node (node (lf 123705863954577) (lf 1144008873016803344) (lf 123705863954577) (lf 123705863954577)) (node (lf 12101532535098123517960) (lf 12885426228) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 9150666052579048063144) (lf 828750302298963988) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3424565))) (node (node (node (lf 11208302727) (lf 3424633) (lf 11208302727) (lf 11208302727)) (node (lf 102815948431499) (lf 139646432870428) (lf 102815948431499) (lf 102815948431499)) (node (lf 16443449493) (lf 138555109113976) (lf 16443449493) (lf 16443449493)) (node (lf 1990771) (lf 130852890460196) (lf 1990771) (lf 1990771))) (node (node (lf 918828891447050372) (lf 1135014319085289502) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11363446580124630417428) (lf 1008900885134966814) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 2056395) (lf 107757710114864) (lf 2056395) (lf 2056395)) (node (lf 16980599019) (lf 129755123646526) (lf 16980599019) (lf 16980599019))) (node (node (lf 86871553228934) (lf 1117002671837872200) (lf 86871553228934) (lf 86871553228934)) (node (lf 17114325151) (lf 9297996775047603634216) (lf 17114325151) (lf 17114325151)) (node (lf 15638241477) (lf 7231790286609372577804) (lf 15638241477) (lf 15638241477)) (lf 3375377)) (node (node (lf 1466531) (lf 123154966773776) (lf 1466531) (lf 1466531)) (node (lf 13893214411) (lf 918839882200645684) (lf 13893214411) (lf 13893214411)) (node (lf 15772246187) (lf 1098981673104474132) (lf 15772246187) (lf 15772246187)) (lf 3195205))) (node (node (node (lf 4899282953) (lf 3408255) (lf 4899282953) (lf 4899282953)) (node (lf 1062952877763674276) (lf 1080966172666970140) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 679959) (lf 9150593969139103825978) (lf 679959) (lf 679959)) (node (lf 139104933028083) (lf 12617859114) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10671480971) (lf 107214866432052) (lf 10671480971) (lf 10671480971)) (node (lf 136352328261800) (lf 112160789856286) (lf 136352328261800) (lf 136352328261800)) (node (lf 794719) (lf 6789032397843495747592) (lf 794719) (lf 794719)) (lf 139104664527069)) (node (node (lf 3959676955) (lf 711647907975233552) (lf 3959676955) (lf 3959676955)) (node (lf 106115624272032) (lf 12483657786) (lf 106115624272032) (lf 106115624272032)) (node (lf 16040911047) (lf 97865930522636) (lf 16040911047) (lf 16040911047)) (lf 3490077)) (node (node (lf 11342766215) (lf 9298077826646756917264) (lf 11342766215) (lf 11342766215)) (node (lf 13758931085) (lf 1135030259721961524) (lf 13758931085) (lf 13758931085)) (node (lf 139104396091565) (lf 1071946882005975076) (lf 139104396091565) (lf 139104396091565)) (lf 3359055))))))
set_option maxRecDepth 524288 in
private def p36535 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ec1de507d8dba1c2a83dc483077941e6198905ca0ef052c0c9507580f6059a7f9c5ef0dbe1c1a7e6c1730da20d1c0c98fcd1fe541ce28690728a27128c2895073869e3c0a838c4fb08d941be2758510a0db03e40e750278f9e1f5c43e88230f062084813819ea0d714440ab8825033e1e363ed878ca0d3138c385506789d6129c288816920cb2074831c8610edd418634e86990a89417e438886f0ded4176370870aa0b71f3c3eb887d10461e0c410819f098214527ebcfd7033d41661a1903ea0af14341ac8f02a07f140c275903ea0ab142c1ab81b509c61c92829c4a709fe05fc81a819ea0a31b943718544a09f1b8c337504d8a161b9c1ae872aa09713e42365049872a11a2823c0b7032941160ca80b70261410e41188209f77174432a8fbaa08304e4160503f894e404c28a503d82f2064a81dc1692073064c81bcfdf0ed93f460b981571fa2067a81acf1302d140ce0ab8ffaa063142c1af80958c621ca2049c09300120252817c50b06be1c92816c4f70e1540ae3c1887d0f9e0daa7c7c5750ab63e3a814c0bf1b11409e23c8514a04b162417286caa0471a0434490218c6e407e31e8544a03b18c4391501b8dae1bd280cc6270c56151280bc503202d3fce2818ff2a02f145440c887d1fe71e0c43d8ff2a003140c8004ff589e23fd2804c50720114056411877f0325404e1b490119042208c3eb500f9032403643e887aa01713f42fe870c9feb0d147fa5009896613cc28e50078e2e21ec43e90058f9e0da2801c3450a0a40062748fd31fee21bc23b8871103614527ffc5071fd53ff6438886e9ff714141a0817f033d3fe643887ec9fef140c3688fd30e2e21bc438887e9feb140c3688fd310de21c43c2887f1fe7067c24387169fe30d6c3924fef8dce1a6c7f6c50b06a21c927f5c4b71fb93fa62ba87229fcf1bd428a8f239e4621ba7f2c6891fc717642a24fe18cfe1a142a2478b90461e2a7efc8710ef13f7627b851c9fb71b5437b4fd99042208c4324fd786d23f563c1887d0f9d3f4e36886f49fa3064c7e7c7831f9b21f43bb4fcb89661b1a7e4c3a30775079601d81e49f8f13e41ca846a9f8b0bdc256816c8f3302043cc88690e8516162c28583093d01ae0ed858500d53f0e432877390461dca7e0c25906793efe2ad85be9f7b15742df4fbb8ab6183a7dcc5d7014e09cc1334fb7855e3ed63d1879081c31c042b1861281bb037400580e09f5f077c7d74fb38ad21a327d8c5cf1f593ebe09c82c69f5b02741294fab89e611b27b7c3851edd3ea67a9878e9f4f077c33482c48fcb205c3f24fa59ee61e3a7d1c1391f4301140a84f9f8b9a17b27cec09b01910e461c283909f370d045724f998f221e8c1584ef783be3bda7cbc099021e030a7cac1d1049d3e4e322860a9f2312c424f4f8f8caa1702035c06b04051b363d6864d05611b16362848f0d9920ce42c88329f1b062c0c480249f170d34191474f90d61d3a31cc6390a893e2627e870a9f0f1e9c3ce81fa8e5b1cb400341f983a615cc0fc4f85821e0aba7c1c189064d3e063cc88691eff1eb415747318e62001a7bec5670c193dee2b7864b0b311ed642c883c880f076402581f487ef101c1fb84e48e8321a43da47118e821dd2384c70909aa1c427bcc067093d3dde035849e90af15d42e047e38fc6211442b47b78bd20ac43d1883a8e6b026c12987a70e6a1edc15f41ed83b2011c13a81ec8e5f17340ea872e9eeb0ad4420c74f0f4721ac3d7472f81360fa42f588390e5e1e8c129473d8e7a21027b9c8690f31095604d83e91e8a09527b8c1d9009e15b40f94f6f87d20e4a3cec7350f3920b6292873d10593db62e682509ed7182c7b4c5d30baa13927b3c2b11ecb1e6443487ac9ec719a43464f618136093a7afc1d90cd215ac0fa800d05893d763cd8f5b90d61e927accf530e993d5e1c3804f0ada0e7a7aac4b308dd1da60e981f88e731ce43b44f5390d21e8a7a8c5ed01923d3e41f8753902e1d4a7a6c7511e9721643f042c78cd20b1a7a4c1d9009e15b40f84f47907a1e4e42c879283cf155401b81e68167177c059826690531cd441485249e8b17ac30ac7a310d220e2308c6110a5218520fdc1d500b207ea7a1c87d0f053d062ba85bc9e7f15943834f3d939e01ec5f44f2d80aa3cb279dc249048615842de4f3981661392055c48b015602bc2724f3790c61fc642887f08b8f2bac579859115e117162e385270b893cd628384af093d34a610982071a510f3628384b70a390f0e1e683c3093d3326664849e9e6717643214f318dd61ba42a24f2f830a0092796c57103f917662ed85d909c93cae0c280b49e5321843bd4f2789d606442898f258ef23c8e438881a9e430f641f648078d3a1a6436f85448e7f1cfc4034481890e120438b4f1f84b20a8278ec6e104b20ccc1944f1b8dce1c9a78cc6e10e1d3c5e6978d35042e34e278ac16d1e271e0c43e876a9e231c5c787c78b10462212786c17906190c962ef84e486470c9427183229e1715bc2e786249e13056c0c181ba9e0f15742de460385d60da22f9c5f30c06151208bc2ad017e045a782c5f50c0a1512781c18703693c0661482e917953bfe27383ec9dfb13fc25385169df7139c77cc4ff0a23129c28840a9814a02a42724ef782720b1277ac1d103c9340e77a8033005a340a77acd6d0052349a779c04501b1) (ReplayFast.packedGroup 6 0x2e8e5d18bb28f031f6c3c04bb1a0b22b5c25791469753059481b903c95af41642578b9686db2e041838b3d06da45448a7844522262b5c5d98b97174742bc5d84ad796fe26f688989bd1776129c09949bd89d613fc84690af103621c43bc90c516f90db659e8b8122260c1c4de836d17462b5c5cf8b9715be2e9e255807f02ae05b47898ffa97471b6c87b8ba717450db682c836d228e2b5e27b913e86db2e6c5ce836d15ad26f68a48b3d060e2e0482c9113226a451c225843f012603748a989bd175201e405f830519fd454e06e90af174a26fc88e807f054e33f28a3d147173d44d659e9059172b2e4c5cb807f089610fc04989b901ba42b45ca5059a22644d48a990591775454e27f84a5211a04cc410881d174a208c430807f0b2e21943b7913ba27605b289ad135172545462228b88a29f43dc5c6514d8bde151287bc4ff0db6142c87b514b8db6198a8a4c6db0e6942be28186d9215d451e5d88bb30b2e12a417a86910db20d0c8a2c6b110b621ee43e850310f61c5a891c5071fb943de17a908d1042208c3eb90f706d12e9e27f84a30cc61a3c5c682f5211a165c89347358a1618c45d346638a164072099c17909d613fc36c83430a2a206440d882110fa21c441187c310f61de43eb830d061e1c5c38c903d032a448c0eb81330cc6173c39a5135894613fc5cd8b9d05ea42342cb8691224f3f6435850ad817e341284fc6db0a161a6c80e503b89d61b6480bc179068e3fae80b847908ee1e925d5c0b707dd2e9e1af8726860f2cf4370909f033605cc183850709ee2e0489a8feb096e071489f844708820bcc5d3912702ae42b419f90e716fa2eac5d2814b09de12ac81d50ad82ae05cc85651278dc20aa48938bb8974f2cf41798345174e0aa417e8e90974f14145d38b7909de052c7e8514388d241241cb860ea283052c880836ea26b4504183909f033613dc5c09143095e141c59e851d038a04bc22385c5226a2e8c5da807f0b2a34e289ac5c5167a444c89a8ba10b2e0c147475143967a0aa45c55141a13e0c1c27b819b095e44fe283851d227b112c0e250ad8a0a42b289dc4870d6144e67ef87d0a26f174485051358b263a8a861c4ef2185213642f886110990c1e1838b88a26705a4898c1430f0712cc8384307a13e2e041838b3d0f062dca897c2fd0d8d44b61a29124a2571b2c2bc849ea2531a6c36347838f061b845c8912786b6439a3c1c4eb02e614141a2902722450c1e1838b8886db0d1434882f50a0a055c256836d0f051cde00388170e6d44863709120860f0c1c5c6512589d605cc835c50520d5448e1738368a23f055c0b450df868a0da2183cb81213e14148468821104621943708b3d060e447c28582f5094a2e2c154859321be1ac419f868f0e49447e17a8b8b17220aa41a290de860f427c5c08b3d03360c1c0e58505211a20844118865094a1b8488f8b9122430d6c88350f7867e43da88fc2f50d221ac42cb844917050c1e59e82f5060e387a88ec9bf017e2eaa88dc9b7017e2e1288cc81b10e21de40ca47619fbe1d8288bc7f10ee1442e42f886121d1427e84f910b15a943ce27790f28ecf1f6c3b3510b967a2e04179910aa21f05943b1d0630ec51ffe43e87fea217442c2838feb037e2e0417e910f136d442e5c08b3d2216444e17a8b8ca2172e041ac910b037e444a88ac5d90aea190a889c9b722230c14887cb3d054e3a42886c0791a89442e27b85071e06124428e416f85520a9c4dd416582de11e40b251098eea140420b87db1011441e28590f6a20b133425f8192a2070b540c9510182d243fe83187d280fb165c254807d21fb0e8c1de50fb8fb20dba87cc4ff211a404430150f78c621c9a87ac851109d43ce05f8198a1e3124424e86c6a1df1a742cf86c2a1cb13f4383509fa13e439456a50eda11a0aa487050df89fe437a875c39708d143a63e9836ea1cb0d7428586e121ca127439250e78a161a6c392509f97222e0484f8ad4a0e31a1c838509f86b22e2459e82f30a06427c872c1870a1a3c0c83681baa13f054c833814b16e53c5e84f906e845b399c1168f16a1c713f438650e19042208c3eb836e86db21f43e7885b0ed60db4358822b02d9437e84f908ca1bb1b5c34890ce9faf14147eb50db821a065286cc6af217342e44374fd58682055c1b48fd51ff5435e7fe87d0a1ab13c4869c14b20ee434681b8168a19f0d1c3d2c5030f4942ee25690ba9e53059c27780bf0ede3ca40c850078a06401a866c6d12191432e2b58544a19319e485350c78b220ef2862c17920ed430e05f8190a1830f7c27250bf816e045285ec6830a89422e27f84e90da2422a3c1c78310f6067c2668716a17705a47e186aea17321c442e50b78efe208c43b50b58dae42ce33c86f49e2341ec35547a59e22067a3d1c7a50f460aba84bc50b212d42c626a84d7064d42be3488343200d42b60cf8fd506d942ae0a18192a15321c43bc8192a14f13fc25284e91fcd1f1643887c4a14b18dc85050a3a01a216a405c87d10161222850c69f0d42151284fd01106d9427633886ae8fb31f6c3ec509b9106201642888049dff3bfc84cc4cb0329425e36d8724a12b01ec0b65093817e01ec67f5091855a0dba847c6790d5d423625284eb0a29422e38b900f0a294226286835d1e05421e25490858b221ac2841c2db02cd42062bd85c0a0ff)) (q (ReplayFast.packedGroup 6 0x3db27b7c3eb09921bda7b6c04d073d3d8630e84129e5b00fc021846a9e4f0e6c2344d29828611ba67fc6811fc926e62808cfe90fb0ba48a042558aa6095217ac4e905e921c62788fcc90d713fc833486989fe416a430c5051fa1217e27f902690b313fc793485182fe26e2423c4f120ed07962ac81e4908b13fc846484383a63eb241dc5531edd20de1088d2890570864796482783aa3d82411c1d51ed9079e0e881e6834314140d041f783a607da28bc4ff0a2d0afe0eb82be84a70754129424f83aa093a128c1d504a1095e0ea8256871f0e141c74393870a0e4a20ac50108291c5e2818716834b14140d2419d8a0a06720d1c50503451c6628187188e2b140c38a471d8a061c7220dc5010835106628084188827140420944178a02105a0f1c1d103c5133e41184ce8e77208c39d477f90461dfa3f9c8230fe51cce42c87328e8f21643a3473190d61cc23efc86b0fbd1e464358790902f21ac41d47fb90a21fea3b2c8510ec912264308488902b218442f47bf90c21efa3f4c8710fd11fe643887f88f7b21c43de480d90fa20323e1c87d0f851f363e6884690271f3441b47e78f9a1f9a1d3c817074d1d7640b875c8e93205c3a447cb908a1f2a292c8690a491cb6434872c902321a442147c990d21f223abc8690ead14964138524901f20ac29244cf902a133a406c811099d1fa640984ce89132034244473b901e12221d3c7e9074d001e39d80068e671ccc00350538d22413e36c817f219d41262b881fd83a607f2289c4ff0a25067e282819ea08319a409e82c49ff712c427c90488e37140c38d4bb589f62ed25d7c50b175d3fe636d91069fe3077c8204fdd8a163f727d8c1d51f610b1e0ef82c69e37142c78d41f583b207d20f9c1d903e507be0ec81ee83e307640f8420383b6080a28ec5070a390f961c583e4873f0e1c1cf43b187120ec2133c1dd04cd109628484248e57142c39547238a161c8a393c50b0e4d0b260ef82c8858b077c16242c183be0b02161c1df058506e628681b8836714340d94f038a1a3c0a0dac50d036906de28681b68e4b142c39247298a161ca27f4c6db21cd3f9e34f904e9f7307747dc40b383ba02ca784c50d1e113c5e021808a837714340dd40958a160cfc04a4e4b8756127a67fc19d09961052288c4a709fe05b48328510977712e42da86c2977300f40454bb58d1643aa5d7c6a11fd12e9e345868320312e8e2f790a08fc30b6c16e8e4a8f6b17ac3da87e0974313c481e4b9b90ee1ff641187fc97330e8c79083bb1ff21fe25cbc17303252e562b085c097271a6c4104b7b8da213c437a4ad789fe3f9a410c50b0dce3fc23b7c4ff0a22208440e882310c221943b78ad696f313fc83740f5871a19c423440f181e203d40124ad7895a0be403f85972275145627f851485eb129417a49bd8dae429a4ddd03902c926e60ab90dc90df0e340a1846a909f0994309436d8d221b44278867905eb1abc42e816f90e221bc37a413382de12cc0b781330d361a1c897416f82de0db45c082f5109e12bc5d742f597020bd4427cb3d0552444c1828e90860f14140ab819e85eb2cf41838b8106da04cc0b782f52226142c5d78fdd172644444dd42f5a2261b6c5cd8b990b260aa4256836f0a161f4c3ea886110a2217c42786b10ca61a3c30b872282df04cc1b68b81060e2cf40b784b305e91de60e48e1285eb1b6c0b790e7067e13fc17982f51e2e0bcc36d90e7067e0aa41af8ae102ae33fc82942f589fe2e641548f1682df05bc17a911309fe2b5a17ac4eb09fe2ed4846881b10e21de48628b7882df2e6c17a84ff173643b45cc413386da2e041838b3d137a12cc59e8b8105e62e0459e830706da26f44dc813317221b641a18b7b02de0aa41b390070fa6121c23b88610ede33fc0b4416fa2462e4c0b789bb06ce01e47fd87d2972706fc2238ae1174e2e825bdcbaf05520d9c80387d3090e11dc430876f226526e609989bd17322e5c15482f306de1f4c430876f19fe059403c807f1372111c5c9413396f60bcc27f813317722b5e1548ad696f713fc5cc82a905e62b5e870906e937b444c4de8b7b15ae12bc5d14ad7972e12d456b4b7b896241624ded113137a2e545d184f716f62eec5dc82a90b2612b41b787d310c2217c3b786b10d66121c3388169173b050c2364b7ba2261b641a190af176a0aa4803848708ee45045bd4b95a2262e6c5cc82a9095a442c5ca49bda2262e744de8b9a9a031b7c36e8544973b13fc252908d1042208c3eb8865172a04cc1b782a917712e565cc8b9d0b261a44358436d86da12cc5ca47ef90c21fba5d4d06502c92e561b6909f17020c1c59e8b95088a2ea45c44bb18a8a3f8434c86c297530bcc5d84b9f8bf245325cac36d17020c1c59e82f317522e545cf8ba5176601fc225843f0126037488e83371a012e7e5c0836d167a0d0c5cf8b81167a0bcc225843f136e0a9c03c83670faa21443b2911b02352e7e1a182f3173e01fc838814302ca1dbc430901d8fa60da25cacb8106da2cf418382f3172a2ea680e84eb02662e9403f907102862ea2099c3430265407627f8b9305e601fc837881d1ff721843b7816519ff050c8384bb196fe2ec40998b9097630d0c5c841338db204cc23b900686db2e041838b3d06da122c2478bb10db640723edd13906cd1dd63ba83bb0fb61fd25d8c4b11761) (q (ReplayFast.packedGroup 6 0x53e27484a709fe14440b4802b076a01cc1db880b0986116c1f683eb0bc6203c39c814e9fdb1b9c7f652ef90261e5a976c1bd23494bae0de834f06f94ba60c381b6a5cf124424d83d4a5cb20745bc4fa58a9e3bd47d281fca5c70dd471052e186ee3ac296fc18302b606d296ed201071d05060c18140a5b70d3c0db52d982b641ca96bc6af21721be2869c17321a54b560ab924ea5a7096414152d189fa182438652cf8b360204966c74910694b2e40d8b78a593052c27590d1a1a24312963c42108a54b1601e80d8a5870f6420b52c1895a45fa84cd09907dd4afe33890baa57b17fc38652bb84b20c8a95cc4df0e4d4ade0c482c4a56b055c57252b38cda0b12958c6490e2944ee0ae913a9ec30f641d18f60a55f04440b252ad81f206da955c34d06f94aa60ab8a18a54f1a4453951a586a603e40dc5055a34a1474247849120a94a961728168a34b135c26a8357234a4a8e1ab8724a543140c2808a02a53f052c6e1529d8f5e0ae294dc6310cb94a66602859117d9496e197925aa52f05cc18352938bca4a4a94ac0bf09de0652949c6d70ded4a4629c860ea51f0f94272528d86aa1ca2945c67913794a262748d92a50f133c43b51ab874646aa942c7930ea14a0e3488c629b2719e46c952818bfe0a1293fc13502bd49f6025927b8ad607d293cc5ff04fd40d60ab9035060d49de03d8510a35701ec8d55275897e1452939d00f0a2915e62bc8577093d49c6321829ea4df1fe41f7523b8aba48ea936c1d503c949ae76d8eb105a6394a934c56704f207d2933d0b91fa549968f686aea4c71a4462b5261895a205483186b1090e05a292fc157160d497604e824ea4b70d3492cc2590651495e12c827ca4ab0964195426184c21512929c4b50a393d6e1db8e249b27436485a47379eb61eba0a7c14f01761cda6a7c17909e20652683cd4f1a0e044c6c94b9789d62e5a928c86906d148be275922f1089493e0a5886aa49b1cf42f5524b8bd6185630a8252a49305e40ca52478c2e1972922c77f0f8d490e03c8164a4830aac74b523f82960bc4435523d871e001e3f3800681af011c06b523b8ab61c2291cc107084948de4168071000d48d621084549efb175c7be5233974248c67928b78a45f206c7ef8b96a45b059c0b682cd061948ae1c584e4a37319e48dc52298c621ca2913c33f06f548961a892238c623c6a910c34d06f5487e3389078a43b0d543208728a43715d48285219893a06ea90bc7250e5244a436586e50dc615d42ae8544a42b05fc1a386d91fd5484e02381f4a4231a4435745b38b5216cc2a2520f86aa1c92906c6d10d221bc435586470e29472607391c9082d482e2dd86ca84cb0994194520981ce0452903c0e7033946d60bf91b4a40b17945225203843a3a42900c7e70f2d47fe2db86c48c6b18ec31a8544a3fb15941cf51fb82e6067a8fcc3b1093d47de3fe8884a39b47340ce51f58aba3c1c8f9c5330d1947c619f8f02a3df3c9428a51ed90ca410c28a51eb8cce1a328f4c0a301ad479e373872aa3cb1b3c38351e39a021c1a8f0c81b225f3f7c7fe912ea3bf13241f751dd90ee410c77c4ba38bf22e8a8edc3d9101947661d18fd0a3af03fc081802480db07fc03651d58db6474e34d8722a3a316c42a251cf900a207a8e6c4850829472e30e8419082e12148e4c4cb0339471e1d48452a38b40343ff86d10c3a1c542418418a38718f431b8fe0a383174430751bfa2f21db28decfdf032146ee24c8424a2f302fc8bc51b985e21aba884c15701ce44240b451b78c2e1c528dac347060d46ce024839ea36319b477b51af8826426c38a51ad9e5a092a8d5c15701ce059c8d4d0631371469e2438510a34b12740da51a38746039c4dc87ef077946863f783baa2c312ac3388471071a0efc8b083baa33f12140b6519d89be102a875c4b10d1243aa8cdc0b7081546660ab84ad07b2039c0ce87870f122054831880502d210540a18483213a11b28cbc3ef232b1fec3be502f8db640ba8c9c5bb0b620e7a8c8c05b0119463e368917b8d2245ea8c6c08d231700540a8518986be461e3738724a30b20143c451839a0213928c0c6d10e2945fe178816922fb121c357517b8c3a1c528bcc4ef1fbe1fe40c8917789960fb28bac04501ad0f861f08544a2e7132438a5171899a1c5a1b6c4ad05e20db28b7c5cb0a92166c2f58817106145b64028416a2d71b448b4c6910e29459e0c381baa2cb006c0a85163891226e63c3880313711cfe39f8876a2c31214354816ca2bf12cc3c18687028611a40b3838d22bb12141dd515b8db245663488716973b19c45ce44238bb2108c1f250efa1de455e680870aa2ab1a448455153874610528a8cf2d01193c462c88f10a29f192c1de514d87c213928a3c15702e606728a0c4eb0a2a05cc40c8f430339431e1d190c6a277056c01251358d2244ce3688716a25f441437a511d81f204c2889c5e50ca144461af8fe8a1ef15a41cf4fb59dea3ed415c50ed8996105286ec54f1de905060ad8140a19f153c84fc7931de9423636d8726a0ef1cdc40750718abe0e7a82cc4f120351046208880ca04f20548139059071a19c4238506f8f660aba833c04f0ada07d282dcfd90a2d41662c886b2a04f1fbc40a85910772120c3584fe58db61c8a5d3cba70e453f461ec84129f9b3f7c4234fad89661b14234846d0b62) (ReplayFast.packedGroup 6 0x3cfc99188f103b2007499380d904f94c9e15d93310646425c36d87270e1a17442478f3f264e142c9a1860906fa06f498f81db003a0634994829aa6871b6c39393310e1a174484b88f1263d4d062c88ed4a67f15ac0f75137a662425c24786db0e4e1c3479f9136a67b015c181533b861639f298fc48f0db613ec98f8f3f89f61a2c79f8468a6630cd436d8727212e23cc4789330a6571db47ef818ea63f4cac00f931ea673446428a5337866a2dca99ac2d31bdd4cce1658e00a66318dc995c4fb0db64284345932b0e0d4cbe10c8e34a24f12942c991270a294cb627592c9a462431280aca6f1832497c3e0c4a725910b8633882e1202a1f0298fc48f26464c9c8508019263d4cae24792fd08d21594993532988461392993c02100464282992c56703dd4c8e0078011214106669428ef4831f063c2608198a63f0544012838708d54bde2528514a5eb13ec2fc868b0e0d4ad620b84bd0a29469e0a192f080af015c528509d89ce14520a7c35701e1015e0a7805713810efe02481918146036202bc3bf178e2de440d87f91fbe13ac95a805705f60b945e58ae525ee2f0c05f909d09d62de440d881d11ee23ec97b8bc30322050c4128767102a469c26b84fb179a4c7c5e0807b25ea1444071815303654c7e5bc881d20c6205425384b108de19c435986af137a16242438bbd02da41cc03792e6832302fc7ef819122f14bde5bc881d20c61fbc40a84eb094e4bda95ac057077e2f1c17d82e506ea2f2c57281bd138229445bc881d20c61fbc40a84eb094e4ad45e192f789f24bdc8d38143262e0594243807b0d5e2f043388ffaa5ef129c1c68395178201ec8ae8510a34f129c2358471096219c45e086af00f6469a95acb79104a1d9c40e881510363f7c27588fb11ee129c05f8eff071a06440a192b50ce21abc3478691179e461c39286db177a353c5e64191a0c64c5c0c8926102ca05540ac81770a9a01d403d8006a56b11c423784d7092212c40dd8bc101c601ec97a4eff817e2de440d87f91fbe13ac77f50a5814e036284ec38d1dfd41167e3844e800f001c1c84fc7884219725d1c2011e611cc60ed81d9048d178e02584708b17012c027846a8a9714bc007854102a21a34236414f829e015c47e88f915ca0d5c852414f877e2f1c253805705f60b945e588f711f623f447c8ae514a22f3c0de8b790d22206440d881d201a1fe440a90630d5e1ac4338854b25da12440a9886b0286412c237846d178613ec5e686d1211619cc38a833f0ade03c40a7839917810e9e19f86171e3501de3868ba30e15015e98f819b077e2f1c1728205256a01dc5e080571f8e2f0a02bcbc103364ad447d88f7094a0b9427383a7179a145440c881b103a403440a9063262e05b4992858b179e1a4436886af0d621c5433b86730ade015c5e4859b086220bc2f18bc48b17050c27384a50a2a207440a881b1ffa20645e084b111f223f447d88f70e622ef43738f1b0e4a1a3c34f86af0d6219c433b867308de0e5c80c8bc90b16015a398c8f911fa4bdc9498bc8874f139c25882e509f62ed43988bcf06aa1b6c47c88fd074e425a398c4a50d22485428a8bbd103a41e440a909c80ef294403b8bc3077e2f1c0cd92b5263e1294172886b16f2050c40e906302da01ec4e084f9094a110c8138bc880ef0efc5e3819b256a23ec47b931f094a0b941b1820509ce1454288881910362074037807b00ee01cc7a18fdf20c6270498b932314a205cc0a2819d01c64114398529d825a35f2398c1951d2e02ec398929ca08b0ddc8225325867e4494528532383364ad425284e70a2a207483193170286416c813868f0d2213545e78a510e4a421619f91249f8f12c47e3814310d6294282dc4a520b64212990c25906464bec97f526fa4de206a2c6c58d029d4c7e17d8bcaa63713a428a43bf85f62f2c98a81c115ca0efc0b98a50877f13cc257931f028611ac1c693150386070417283bea3331e2440287870a0a4c6a1dfca51138212b495a83bf1792111421f843317822f0c5e2807b017e13bc5cc43bf895e13cc1df8bc1087210bc5e1919917890efe256859100f605b488b83bea63f4c540e181c105ca294457289c1256a4c5c0b9876b0eda3d0c7ef819d2186039c5e1931d88522f1298dc0e7074612242618414a633190478d51bd8f0a02fc27791bca62f12b40b45315895e13cc28e53138992104a988c43917814c3e40a9086a61b220c4028f60a3ef0f6430e83ef23ee1c52980c4af09e64bfc3348ef726014c2e33493098ac61a3297ec46925fa11b2983c3770a394c16782870ca6070b0c336866b0e494c06346856908d54bfe236846902724bf60268150a5f7135426b8328a14b06f485250a38d5e428c38a52f99a0247aa97bc6310e521c9c24786a109aa11ac236856920a1429685280f0a5eb02fc08a52f388aa114c978c4b11f8d469629885bca14b0d4c07c91a5036e429424884d7174f0114024846a81e34b7c0784ba38db62e8c5d351b1865246c419152698ab6091a078c0f11e5f4b7c0dc81b702ba3cba852d2df234a03e40ae81b70262061404280249fb74284394480f81e603dc0124083810a020c0124739808e49a227fd05107b71c941d3d0a50e4d015e0158ffd0ff213a427f85e500ae0fac1c887dd1fb6149202bc4c307b20f6c405880f00ae0e9a2f1c61f0a49)))) (q (q (ReplayFast.packedGroup 6 0x92c121857b1e0d522ea45856509ca1bac305548f8c8a164c5a15071879241c2a46c139064d522e2b285d50c1552262f28ecaa90f159c0f954858bae182aa41c5310c1552060ab90baa8ff039c20a547da8da4c22a3dc9e7068e2752a3cc05b011551de13c8610a8eb055c90354739c62384c3258e2a9d9b3a44766864b1d9151c624584e4a8df158c2b28470a8db14ac29c860aa2ff19e48bf546b8ace07d2a34c2592361519e05380daa8cb15ac0f9546385ca0dea634c07b18d151862f08284a8bf0bc417c8b44a8bb1b6c386545b8d2250faa2cc2590539515e05682a2820b04140125455987201ec4f25453981e01ec4ea54519e46406aa27c629054551362f88544a8970d549145449867e425a8bfc4a50a2a207440a906322fd471e8e383d4a88f15ac34643a9884a0ea422b544580f645828a1c4b12285510e1788bc8a0cb447c8328ef8a88342e4356543f82ae413aa08c34118394eb69d69411162d50f61b48fd70fa21334a1dcffd216550e61ec80e7033a50de8c28414a86b0aa459e5005868a4014a15cf43201a50aaa19c3451fae133480354318dee477e25f91dea00b0bdc802542f8cf250b62f286f2a8570d14a14d159099a0c1a789c34102ae4f4c7898fc4a84f12b417b86b0975b2b8c5d680e7137d50962d185ad20a1508e3488c2ca4e314dc0ee853d24e150861c4849ea83f142c27d86db01514f5e06680d100490eb67278e9127ae3b2207bcec71d960fa46c1406d81ee0eb4036541d868a0d0c573541186825042a0dc05b007a023aa0cc8b711660092356c6ad08ee1aca468c8cf11a20092974c35925d140be247902ea82f1a441a28ff6a82b1a7c1625413868629caa08c34316154d7e109935ea52713b49495407807e022a9b8c21d26d94cbe16d93709feb05cc7fa53278aea4c9a894c0a7265d079625b912883a307440f2483b806a20ea9f5c4af27d541560e09054976b12c45da4feb8db20d0c8ac47c78c3a4c4c38c478b8da20d147f5430d861a1f1c3e2878b10fe501aa07c3a30825108e27280af084550361ec9152a8170d5484b5409895e13cc234526589c61c324aec4e724c920de4ae896c8417348c10588371c720874699540782fe50161a394038e2e5006243819ea7ff0cd41c053fd80f214429fdc3a301ce1a448b1431f863e13929fcc6e10e194fde17d81f2a7eb1b8427253f3870e0e2c27e85fd0815082e6918d391c86082c73353f1896611aa9f7c2f7262d4fb69aa860b0ba61c8a9f5c4f308d54fa605f8adaa42f49fc09a800902a147462d391d08df312dc34d92168de71bcc25f86f8a7cf12fc266906aa7cb403c38c53e3869a3ee2314c62d0c5215129f0c29504914d7602c935c9057074c41553df839a33629eec4e72429449e0239126a7b7158402381f0a7474e8c3d353759f524dd29ecc5cf04a14f5e10f8b3ca7ab1d1c3d353d382fe0c1a9e8c561047e01040f853b784724eda9e7c7490f294f363ab80eaa797160410153c987a617029e3c3d90da24d1a9e2d35505414f0e1e9808ea78315ec10153bf80be016c14f53aba756142c28693bd95f64eee61693b9868e30327d8c78f1ea63ec2397c5530e5d4ede2bd93b580be080a9d9c5cd04a54ec62e585eaa75f0f9c22653ab8a1a4eac9d6c34506862be29d5c50b0a1a30741a08b0aa7534a14061525589ba136c285850d24aa0d829d3c75301854e9615887b127471e743b4501789e21b5c80b53a180aa4e0a9cfc09d04a54e7620292c6a737044415753999ee61da29cbc5cf04a54e5608582b2a727192c2b7859aa723042c06c538f80b24e0a9c6c05903ed4e2e02c81fca7131e3c9c3cf7303ed4e162ba85090a16174432a8642a70715cc0fe53818b9e4dda9bfc64526a94df62fb8544a6f70164824537990261e829bbc09d26c34d8415753758066078a9b9cfa904a54dc616b8e50a6df4ab4045536d805a3bd27a3c55526d23d1c2f5536b81364d8a9b4c0331de94d9e7ab839f0086092a9b2c3cb1ead4d8e2e782b326c31cdc129535f80b24d7a420c2b3108203129afc57126bb0acc7b281fc8fcf147c29185ea8e971f9c3a5535b8136094a956c353037a4ab29acc5330d023c1a9abc03d023a06429aac5d10c154d4e0928456a6a3370c70082d71c3d4d3e25984fb0d0e11a28c1c4fd23054d362ad85630d854d2e251931aa693128c28b53478c3a4cc438a8477090614548e78412a663220c44288052086104c23a85149c5b13ac8098514879f010c2af83cf073d38a62eb856704da183a708ce2d1c221934714532f84d6011c06f531f84da4c92851c691214544de87a881ea12f4cbc89b909700461a7c162931f26623ac2997c8f103ba0764007801d26624cbc0ee933103b2076c1be827d023e0a6a9a2c3b30b794cbe13f827d0c120362697c5650ad21c225a1cb470b222d0a691cd23043e084c1158d209a47348c112820d1a5d348e9978d22a26f13ec89b5343807e0242164c13905914ca636d87270c6e425c85086db212e123c79f5265894a4992993c6551f7d25764b8859112b9449e2b381f09abf00dc01d80331abd23964728935224e24f298fc4fb263d446e88d8a40a6470c2c73f531fa6621b6c393870d0ba24c8c0ee931f212d4c8e99890970db61c9c38685d1263e4cc436d870d11e218249989097091e1b6c393870d0ba2) (ReplayFast.packedGroup 6 0x55163389210aa873d8430e83d90746200c8d784c509115506236847109623d5aa9fc7c5061d54f6a1e8a6285f30be45a5553ba00e54a6a948368aa732ebca638f070e0d54de19992ba9ecb3d940fb55358f9a1e82a99c46b21ee11b2a98c3a3269247b640c87ff1fa11ac634891450d6212fc8f651458d224512a15c341068a2a12282c34114c10ed617b815709521414348942b068a1e9442d876b060e13143588fc5076a1e1a789c07f1e2554be12c829aaa5b0ccc92b50aba15611b2a95c13101c61052a94c7d11fbe4412a93d21514e550461a29410a26f44dc3295525a026145aa91c1731fad54863388faaaa3f05cc0a59034a74308449d0543d85ee50f2a8ec1df03ba0c8aa8dc4d50e495466150951780ca080aa8ac5650ac611a288bc143172d05ae0b5911721f92026404878d0339544e2f28c20aa23058c1de550f9742543681b911eaa1742dc37b5505a462353a36ac2ef0da93c560ab8f15033941ae274906aa9cf1644619506589d24192a1ac36b2272065242ac52510a92edea1a8bb6a1d343a41b454df82864982a50c2ad06d550c606e911b1ad146565d380d88de30faca6686f0a2070e647968ba70b160142815d02b033d388e2f284f1017e06543be87810ff621e4a1848a587b246541f640bb817622945e64e1d894a0d14348815728564f9c55cc81929fa1e92452c0bb114a4c54a6f888520862f1c453c4a52635229670e80bb262a300427488a714bd02ee98a88a5068a02eca8283451c460bac857869119022ae40b986031c42528480387d1062612fc7ef91031c2d229670e80bb18c51b562cb86ac817719e470e8363262a02ec1758e2129ce0ce419e950b094a4c6c853881b103a209436a8ffd102a1f6437986ad06de152432685eb10723d4c12888a4aa1753149ba54c182220dba70ed4c11c3a2f32a84c2f720693876a608e1d29722ef270ece1d06b6388a70ec6e7298202ec19f8e1d0ce22f0c47e88f909f22084247846907360f6a70ece1d29822f1c252931b1042207434788152a0f0bdc35750a9847607b270ec6e72982142c05d8e1d0ce22f0c21c84f5095e50248259223178210a41c683f102862f242548591178a13941d18171077229443f684f12151152e010854aa6230e6ca044e1da9824c441d992231792164417b922306c61a941808e1d23ea386a988d4c101764c445e151a1a3422072a82d0f914e153f62608514a9d31b3c85354dd8f9a1e5aa60c2eb06c650f635294d2a82f164460753758cf20bac1b487d3102a45f4a1e84c11fad45f623c917ca1d353747eb4fb3a9ee0ab4874414786c6051a7b7c34118351b4e2358fb308d902ee1b180bb028f0ce471040bb8176051ca7e84ed262a1b4c453c173178e1e2c5e746d394b2129428a8819201a537c52f40bb8176051c52840bb828e53f42768173262a2f1c25285151032206c3ff8fdf1ffa065405f80bb0da6229c22489c0914f27045b98bc1114e10dc5e248a7a81a0f64a0780e30c2e0d6c78f46d389da0c247108bc916e6179437b8e2f0daa09c413b8e071c26380412b82a926e91a4e2768f6e8bcf42dc0ca4147a9d253f42768679282e0baca6084a50a2a429c40c881b103a133436a86d31c663d0c7fe88150de61abc2f384870d2606740a38a72914b0964703414d8c6619720a3c0e3094a145440d8fdf07ce48bc0ca814d028e02dc05f80bb07d2389422e84610ad2526468f813100a622944539076a98353f4a6094e9262a5312a80ce131a3e087470054e9a9fa19e417584ed2a02129428a881d102a53a43575501a9fa0bac98a950114d5540e12c8280a98319e417594c129ba0da2a80c17302ae12b486a54dd8fa611e4a6e54fd979a53f453894ff829648baa7ed31518a953ee27780bf055a065489c836ea9f31e0440454f78b2212a440a80f50906421aa7ac07320ed465e05f9197252953ce0ab814b02e613bca78d03927dd53be1a08bbca9db35f469d810d1b4d50de07383d9286d53ae1359466a9d31a3c41054e785d605fc1a094e708f23f5aa73c34102fe0bac3018fd729ba1f4aa72c79d0ea1538e17590ae975709fc13e85e1175550dea1b81a28bbf177c1f254e19e621392a6fc3452269537640a917ca9b7212c889522386b6488a7d5c4af1f550ed61da8488a9b30bc45df54d7895e2e9ca4d54d58c2e3f42a5fcd01297d534e1808e1ea8671a44a1946b38e9e1d1207ac8150fde1acc07a83b8a9a30bdca50c4ad0d220d14a50543ba8762172a67c50507b2039ca1c819d08f61fa43c254cd871a532e3389408a9930e341f54fc3895a01ec2c8816d1f861ab2a63c55b0b7953161a28c568f3320ac02a879880ef1b6c03b54c3867e4aeaa60c4ed287950a67a1900d285152fe386870b0d063c12426c6ad109a193aa5ec3d90ffe203423d8fd08a8314bc2a0868ca977011ca3251f38a4e47caa5cc2f71fa952de296853f0d1952d62c28202a907149ca4154b38a6a14fc3519420a4e3076c93854b18a5a14d42de54af8af216f2a56c52f0a6e16faa55c431021152a666d8cd305a2338aa53d00d0e3552961788bcc8ec71d8c08c54a3809607caa50c6af10b63d0c8069171060d51ae025946aa93f49f4a4ecf572811526e2578fab21ee4faaa4cc3cb1e5a0e7a948c52b2521525e2eb8266a92b07640ee827ca92730541a38c56a923)) (q (ReplayFast.packedGroup 6 0x148c42155ff83fa4de42cc55fd82e6039c78a4db19b6236bc1db8d0e9a0700bc68155fb8bfe573aafcc55b0c1557de1af81070e56137c2718425093606eaafac27d170157ce8eb828d25bd2ea65d48514a027404c5bc55f188a63fec22a55ef82863eaaaf6c34118314dce2e695e101364dcaaf5cf5904a53cde0ef81dd06593a7679b807c9d3735940868d189d333a6474e86471d3557a67a680c8abcf076c0ee829e883b176420e83e4878715dc2bc83c3096617123f0cddb0fc23b02af2c351212d578e11b93c0abc315549b452db83824b6a84cc4f1017e420c43b877f0ffa4262889c61d0da2444c42495df8ffe40347e884830e295776253908aabb712b48a24f239e464272186c6d902fe0d1c1865233829648caaecc4f129f945c619a837a9e1b1b5c7865155830e45c242ac4a522a919f617488550cf9575e3388b7aabab45342a2517186b23c7242fc24d050112063e7848110be403423b9170aba71a4417b9006aa4b0ba42539524aba30bdc85755cf8dc20ccc38650d182960ba486851a189460e8c8d055cd89e63cb4a4d55cb8ab61b12ae4d09d1bde20620dac1b520da06eaa37c2b10f621e749c74f879f0e210a9cfc69b0e511026a37847108da102425891b28fc717349cf465f8cbe0e443f1867cab8f1244ae155c58136173412b55c380d6080c034849e83cf0b740f355c18c9238c2757c0130016023a728c26d27a1391e7578dc51ca20b547234eaf9d5e37541698dde9d5f0b741688eaeab7f19249d84de7806e00ec6f346618cc20afa9e7c02f279e0202adec0eb0eba1ea23d0c7a10f5607f40028252ab770d14430509589564252adcc357212d06ce0c181b2a0bf179427886d11ec2417c40051cd8ffe3d0c0b991cc914b13bc7d5940902860e34452818eab6f56dc16b82d11d5956de6ee82cb1bb156d66e182d11c2d56ce7298de105a23ac2ad8cd47076e3b4aad7c55d0d6a1a32ad6c64b0c9a3bba955c32f255556ae7b8827cab5304dc0c655a7a9063efa8b9c34d22e55696223892cab471874aca55a1a81629ca9e7d3cf03a132b627784f11959567e7ef881b1df149be25291409c370f642f2926f1df138267048e1a9fb33c945d046ab894a16442898fd90d555676020959b8ac207caa47c35306fd2d0ea478b430b2e2f9a97ac669058547be27680bf23de353a85ec4fb25ea42f4383559980a600a408680808f371534415838f0fbe1e6a90cc4232431565e23c84850779515ea2b826682c312ac24281610779440e258910290d31b441a2817320560dac2438868ab2b1ffc8068416aa0f12b4a83559389e23f7c7fe8ba11c9a406aa90c77710da2e8482c8e4d82865482317c62f23a9371e9f8868c9adb087c9b44d5f813203126aecd5f1b8e357401c8d6c9b8f00c401a8dc69c7f38fc72682131c6d386e6fa8df9045237f2704ce09043e086c70d4e099c1a088c70455918b0a47e2ac7c6db205955d61b182f71e0155ce314865ca9fb052c430533d86664b4a8b9c32f06f1214e42488530ffe410c77c8517097a11d42094def8a02139c8ed47e989f61b6c383471d9bde3b3c16b8e6088f704dc0a8441ba67a0c02207c47b081e1fa220bc419082e120c8b941a3aaae2064ab995748343068c0d08485090e132c266841b21361c7295ad0ed256a2064a7e558d876e0e3a033c06300ce127c2598300ab1713ec3439078ab1305cc81550e1855a438477c5587868a0ba41b45289894a4a22ac2c4eb0a29560e0a1958182c64582abfc5af0b4a4142a7ec1a3034211e4a7e55578ffe3d0caab52b58f124ad44028475083155d677c8517097a55d28e4c0e71e861ffc876833f0e52185c8e4514ba142452a8c2d0ed10324612793c68909663c9a036c08900d950461748fd4a75b50449d6510786aa441aa0dc11d2835457e27d915ea04f12a4813478b89d21e2a12ac1d504a955f634d944aa37746ec394557b8b4a1b0aabcc3fd0cb955de241871ca8a313a4a28931aa36f0e8424191b708495576274955ca80b05fc8068f430db25012a3fc3450c3a1c6aa00c35b1fd1461607394010a2e130425e847503424614a3f557588f22022ab9c4c11df120260738809082d500677c90ed103149d631f8424a3cf0d6c8f3416f82de1f4243dc5b70d9521a643d87ce8e373d0c80687190e361334a004481868a1f3c3eb8869201a410c93a8480a90f0a0ca43827caae30804124556f8dc20ca2ab6c38b070e102a841c6d10ded1f1e841816c84c71c6c24187c6816b098c05a556b8966412a832c4a720c943b63ff8f4301ce068c0d0848521d955a60ab81a2a993129c98d53e78bc25322808d0110a2d2ae69f38157094a1a44a148ab8aacf0f8c05a54a7a94e2062ab2c79326d1558e2748fd2aac31824387555f82ae4fbaaaecf230ded556e1568b8aa11f0bac84750c18a124302aacc39d08d5472e07391caa9bf4bc47fd8143257d041625285910a2e2074a6f902682030404082555781ce4722788c07b1e2147268e48485083120b6339882caaab0d6c1ed555380f604628e6c3d901ce473295ac7891e86201440c92b4aaa30ccc5c051a1a342144aa9fd53f10fd553e1d7849eaa9b0a5c123554b8b12193aaa4c61d1515402e36d900aaa8f02dca954021801e00840a8543da62a50f2a9ed2ff1fcd50f6a9e943d184a055c91f943d177d) (q (ReplayFast.packedGroup 6 0x5e425a923d0852312421c8c3500f64c540e0851b160a055c9039199234657f434785890d4e0b943658c58896b29b442c8c1702f20d9c7e489e1187e02fc25a84af20e61ddc3be87811e861d9443c81151e52038c58291cd060e46d4624833f18ba46ee3209161a57246ea839ca6d09de43145e444b594da457c1b389e100f630d425a8a6d1f92216460b8179187e430c3c088791e5241cc5824f2994da4b6c82c8c5a90b33ca41b38859160a055c91e920922c21e1c3f7906302ce050c9f592f1071a30d41dd83a3288948264f0807b241148f62559209887230d28b0c36714da27840b98157240e5112794ca6d13c22164582817302ae0d9c61f80bf22c230d4255807b1e5213cc25781432b9a535c68251cd817e47343af9208a2c32164582923d20e7278461f8a6d06ce05cc8618777239a458242cc36720aa31740e0907309224b6c62d8a6d201231641b68bc886cf3f2453689e1126624bc62884eb16f2206c7ef8ffd25ca30fcb0783671792052c9648c17030e0d3c42c8c351ff64bc48828b8b065e47c437a8c5aa3e31a0c3708ef7064d21665bc88250ece207483187ef094e01ec0b3816502a612140aa815902c2459c1dd854d01c6216405e872d81721cb43ee839286cf583c62889e1184e073c5e48a6d16f220943ec881d20c6206c7ef84a709d6052c964818f182e0ba40b481650226054c8f88366ac2f073c710560fa5ca30fc5368c5116f2207483188191e86129c4f08b0502ae05cc9038c49084e30d403d915f02cd4b965368c5116f2206c4f080bf1fbe063c91eca6d22bf052c5e45119807a023486dc01301b13f2653689e122be2c140ab817322323f2462884eb16f2206440d8f431fbe436c0ce4fc993c2446403d8c3522be2c143388fc9087230fa7e4ca6d02e650247d5838d0286430c7e49161885e312288cca6d22be2c140b981570ce227848b08c3f223250247d5838d028645e4861876d1f92059c62484ab2c2d44664f08a6d22c230fc05f84ef22be2c140b98c5122322de28b0c9e122be2c140ab867114da3fec61a84ab22c2059c0a18fab2c1e31443f792e4a2c327848af8b0514da05cc0ab876b20c63d0c40e920716f231242148c508ec31d840c74859822a216403a807b00e205d40bb923ca2bf457c8b081072c4b19c4af8560f8ce23fec27c956b186a316403d86a8a2c319c4a048fab02860e348af8a6d13c245840c78fc9020e31228b0c67128120e3453689e1017e30fc8b08fc9288b10a462452d985d2309a8b0c67113c229b405f8c3f1ff630d47d58143095e457c28692d9182e05e45d0819318b612f496d8c27288a458417b8c58a5b7070489152d993c219c453694091f5601340a184f322be14344988935030e589462d84f10326132c96d8c2703824b648eb52db93c219c47d58a6d017e30fc7fd8c350286457c8b091b785d22f228b0c9e100f6038c0b2876b0ffe041c8a98c48a2bf19c453689e122be50247d5838d028646dc62c84ad2c1e305c0c392db184e0bdc8b0818f017e30fc7fd8429186a312403d877587461dd40b25161ac1e305c0c392db184e3eac0a1877b20c645849f756258dc2139453680bf07e230fab07d4091f560134536960f184e0bdc8578c5d2c4a316c3f483fd23fa30fc21780bf114a3122b12c2f714da05e47d5814328120e342788ba113763f2403d8c492c2f10bc61a560f895e24c449a81c120aa448c7978c5d18b60cfcb0b51b793c246dc60b960f184e58760e09008ac1f50247d5804d02860e3428694450ef63f248318c49085210bc8388c350d8a01ec1728164a88b29b41b1817928123eac026814309e624c449a8ba12186316c61f931107fa1c1c23d8d010d3a583a8dbcfab028650241c684f314da27848db818f017e30fc7fd8429186a3124255807b07460eec3f687f50e225894b0e51b7830e50241c684f30a1a27843bb877b0efa40343f787fb1f9231242148c3f14da02fc27783ed09920f5c272842f0dce30d462e84ab00f646dc1dd4fc98efa1fec3bd87ef14da3c8461f8ffb186a12ac03d8fc89e4313bc05f8f20a7fb1a6c8c4516182a658728afcc5113c229b427584a70a2a207483187ef10363f7c33893fd182e5114b138c3f1ff630d403d86a918b255ac8af81431742316a354d161028605940b386a902c1589e53684eb094e145440d8fdf02f24a52a22c4a714da13ec27c8c5b23de30fa9fecc5114da5114613834f22ce054c9fe8c59247e2f22b12c153092229b4234846d071a050c0b3917900f630fc7fd8c34ac4713ec27253fd98a2054c4f08a6d09d619c49fe90f0a88b31444f08a6d09d6129c28a881d20c61fbc40d8fdf06c6073ca2292e9182d51163388a6d02f240f494a8143187e3fecab584f9186a511462c478b82e61e2ab10c7771fbe403440d87172c3f11dc28a5617a26a4034b0b561d86b2459a85bd60b182d065e85b8196ac370c8c194961983123e9ab0bd52114d958568e68776ac27190439351c3a3864752b08c11306dd583e3c1934f009a1a1c25986c70d860bf42af85a7232634041fb8706ac1b17648e845db8bb60f92b05c0f925d1581e0bf906aa7fb0b949fe9606ac1305cc183911f28c70cfca315607984e0bec5a8560587fe0efab01c56b2945546e34d951b079956362a6958cac03061c373835d0651210e7b98f5303f6) (ReplayFast.packedGroup 6 0x1ec2c8908710c621943f8877322bd59361048e8eac971a44175953aac930ba4a9156478ed641d2b22c14b172d590e2f0919aac7358e477d5641817e3bec792818e90f712dc43d4263a01a1ffc30e8262ac2b1794368908328631874aef886ca50f4a1c94941a18c3a105c07381a0a3ef179484c516da8622e0a889d18f07b218748fb91131106043c8b65431a862111c4db54318872042ca1851998d0e4d3c36283c91f5912268cc8489098e481aaafc1732c2a430a83ac4ab20e946a607383a302ae46a484a527b8b1649ea8d1c4ab00f6468a81bc14b09de064c81b955eac7f076c0ec8244ab23005c00e81092bcd3dde7bb9590ac7b003c010949aac77008c008815129353f3e0b98b971f9e067ab1ccf25252958de1e98456ac6b19a477b54c18d3a167c3654d259a6a34c41038d24a52313ec9a786870f061b147e583870abe013401084950d3a1a6423d85451a0253027c4c6dd1f124a42b19c1bd06fd463601f918cac630d1ca7e558d805e5632b17c0190046057ca10562d89661b2ab15ce6b043e399290dc69b273e486c392562987fa47f2b13d34f0d0e1e0c1cc870908f63da48a150efa69e1a1c27d8d2f21dd48ae00f8023031a48aab08c5330b854cfe1ba9096a64b4c9499f8708ac1f070456a55ff82e64352afec17302ae4352acbc173206944f689e93148ec701ec3b1909480ef13ec03b54c19ed21c1aa53c375262918362ad86550c19511618982c283f701640fd80e90eba1e7a9f7c3ff20e14de62af91b2a5cb15c42cd937903f54b664088624a57b017404552b98ae20164aff523d8dc21c1a91bc5712bfd48c602191fca4131a641625201930a19e44cb51b78766023280ed261203945fe3e987ef20c6457eacb9094a16f0ba49274f29896611b238dc3450e35105e3c688870f122014073861d082d31762ac839118b348040e8407580ea48da2f1c04f0bc5314619a92bc989344ec24f4c3f8746106261ad1050e2d2f2627e86092b9d29b627d87830d0e4d3c383804d07ee47f2039c1c92879001e536915f000e2f246288073184e305e0e1931480e72f24628800700e62c14498c1bf262901ce0398c1718ba24c449a8c35067e4ca261aca6d02e62f246288007088e30d425591b72069305e5368bc918a2001c60b8b05088230fc27795ba982f01cc5e48c51000e06fc7ff8c5905ee42bc85b4bc994da143c6248c271e52305c8bf8c5d225a2c140c38bc905d2493c81f8153239b0cfc0da517f98923ca460b91cd103a418c40d8fdf184e129c53684eb0a1e2f24174911f02d2064c582815302e20d740da4f2994da13ac918903c989329b49188a6d1892305c62dc4eb207931260038c49160a06f4b054c4994da01cc1988157224a518c4354b8ba94e2de2497c1c3079901ce0398c5b000e29b449781c3037e309c582815702e6111c61a84ab179224ce17490d4925f01cc27983cd125d03c607c80f1174e3cb4098492f98b201cc62d9315095a29b400381c3037e309c58282f702ae05cc86a8bc8836f2e6c37b407398b631440db80728bbf06f41bc41b789ae29b4253931b10363f7c0038bc9029648cc5cb8c17160a0d6407c81bb036e054c0de92d9249d01ce6288a6d18b601cc62c80fb17910f7e7ab91fd050903ee278814b22fd01ce5368c5118b6129c98d881b1ffa3f7c2598073182e2e845ce905880e729b46288c5b094e4c6c40d8fdf00e62c140b98847179101ce2598a6d18a2316c253931b10363ff403984f1000e14340c3835901f6139436786f50ce211b423480f9009a3c240a840fb8966137c0c38a6d094e4c6c40d8ffd1fbe13c40038bc90296441437a8b8b0ce24bfc2368469009a054400d8135125e177c07d81bb067e0d3c1ef492f86560cb4197833f07bf5494613407398a2129c5368c5b09e224cc4978f2907ae0f7c6248bc90296473440c881b103a1ffc7ef8ffd0fde211c0c7910502ea05dc8648c5909661bd437b86710cf619d47fd8469186a0e341d1940f23420ee42e58073005215bc83b51cd96f229b287fd231172d41ce0c384e49f93138c0da4f2998b629b45e4814b18a213c40038931126a2de4964881b182e3f7c7fe8847220a2e5c0b890c9160a316428684b31e4e139437586e91e621a7437a8671255a2d4636186c713c3474417e47bf85ee45f49f744b586de01f687f816480e3217443288671fbe1dcc3ec814b05d2063cb088164800f12d4613836714da278403e8c3f017e001c62c84b71792052c174818f0eee1dec3be8fdf0ffe418c3fd87d102ca01bc03d8079186a2d442dd842f18920f64790838d07aa0e84a608414800f2f244f08f2900f630d40388075096a309c17b8a6d00fa30fc05f83671f9224cc497814b031e1ddc3bd877d0ffe1efc83187fb085e0b8c98b8c49090a05541ec8f21082a156407280069e5312d461382f713c229b403e8c3f017e2f240a580bda656059203ec4b5184e0d9c7e48a6d13c20f9c21c8c35085231247948c5917920bdc1d1807b0956052c0b2876d0ee23f7c3de87f1031e0b8c1dd83bd00fa02f42a781d124020e4a794c367087230d42148c490746278403d84ab1e523f2453690731792052c0b2876d0ee23f7c7fe87f107760e349a78c5b16f62e8462e93fd182d41ce25a91b7184d3ca625a836710b3071498a44b586ce29b44f08859182e))))) (q (q (q (ReplayFast.packedGroup 6 0x39444684b1118259ac0bc884509d6206c7ef819302860e1c235846f09f619c44de894091831114496488d915203940088023003e0064446941909d605e4422881b1fbe064c0a18ffd070e001c25892f108d6249c27d92931281223607295a51119227e89c9090911b223444f96691181227e44680e52d1a23d4482889f12e658940bc9059106e21dc0a1877f25e24a544b14905870e14fc296868d281123d607288a3802212c41c384fb11432414235488d915203941c3966b108a13ac40d8fdf207a050c44684b12d312236275884510363f7c81e81431ffa05e41c384b125e211bc338905911464a544b3483789e22e843c0887920350396b46966901ca25c446584eb25922422072d68d123a0394b3488a109f652c41848387111a20dc47a850b0db648ac483902f08d5241e008890580460542446c4a50a2e241440d8fdf111a050c27d82f7020a316c45e488d903a13ec1c384710ce20bdc813881d20c6205427d87bf117a052c446490592da232427592c9120d23d629d853512da24a44ba86430c3a3baa454d68d12792286b3480e5123a001cb4688a112e2257c4bc934b0dae13a440d8ffd25261bdc4b285e111ea13e4ab680d308a92286b46844d09f2228436b888d296219e4a5b8eed214e20da450c2f712e604144b0488d85ee241408289008b1b0bdc761447f8dae14041ec928681cb2474b46892908fe247cb35844b01c9116e36d922a81cb05e42808011003e006421f80d901ca116c4b288a107b213bc2c680bf252a25e43bb86d7101a023403d8cc288b70e1c22d93eb0286225c277817908b1163628383092d29116e21f892681cb10fc2c680e508b625a4a71890288b7225c2778179070e4fac0a1845985ee01ec4dd40e58022007c06c8179074614041c38383003222344b288a112f60f6427780bf252a1b643bb87ff101a52f420a845908b6333466586210c3e0234072855300ea330a2c6c43f02f217842c6896511420f6427791968b1b10fc49383d90bc2004400f843f01b214042c686ed0bfe04ca2c6c4ef02f259fc6f788a912fa02fc94a858d0eed37be27781791fd621fc7ef8ffd252a1bdc4514cdf8dda04ca2c6c6d7199e203223fc91f123a5a34494892d09465a6cb3581792d3a250c251909d09ce206440d8fdf02f224f40ca881d20c61fbc7fe87f907460e1c1c188892d3e0cfc7fc89410dae26f486486730cee37bc37b847f08fa0fa466f83b906ca1632b4fc4a305ee38b2b4ed09d1032403436c83430e2e11f4ae4569b924e24b4251966b02f213ac28b881b1fbe3ff40ca80b727e6250427586d70dee178427c956cad3313ec235527da7d649f4a0456978a1e0722a1cc17f02ae50e2b4ac6db09ee4524915569380f6247a905c4b905f6482ab48d34f12815a3e30e8ed8ad1b59a4b4680110046331c0a8892d1df2206c7fe83872cde406ab46d669125a59a4a4f890b198e4b24466547582fe51d2b45c01100460544b45563386ae58cab45c69b0a160e1c259846b09aa4a8cb174307868e05fc25383071e86206428b568986aa0deab3ac11326d5385616b8e14998f331c46084f12ce959eeb34892c998f13a4b3d44118a02331c68884111a9955de338901aa99f055ca6747898f1a221c3c488050c3a0d1cabb8418ad0f0794b42c67120b15a0e36b84f11a9e2e8437b803101360314b40cf59276559fe36c86d712f959f60088023003e00644684def9bde2064a64567b89d659cab3cc4f7096e44fa7adcf5b1c5559de36c861d0e3159d61c3934f12e559ce1c3934f119959c634d850b096e58bab37c6711ea959b634d9030acd70044011801f00325062b34c3870022008c0a893eaaccf19c43df503982e640e488f5665839202eaa10c507096e5082acec23f2b3946f60b991bd23f5598e26d849ea1fb128c87e526589ae4992b30c4ad05e257f2a86d50d031d597e2c5959aacbb13ec23451a382ae468ab2dc12d01b951362fd944cacb31f343d55657896e1b0ab28c6f32c533b4c1f48d88a3c32de40a591e0ac4f0a341bd555b847651928acc5cd26b533e60878cf8a01f1b648ac900f25ed43be877949f870e4d3a975c5b70cb943be25990eea3c707740ed80f906a60a6a8ccc21b1cd1451619892eaa18706fcb054b83a0c641d2478c5912289201e089818e82672e1c5c784f721864c540df8a41136e04cc8cc8b8d096e527c5c1807b11e223cc9a786870f06201c1c68fad02862e148bc82e50eda0592403d34f0d0e3c9c40383fd0b4e478a403d34f0d0e3c9c1fe86c3100e1c1aa4fcb81262a06fca4f89b6a3332e0498a81bf136e46645c1949f888a556c21c911b01ba35f28cccb81262a0bdc35281bf136e29041d9807b16e60c040a58d45231a3772861cb870336583c98a4b87971e4c5456a9199038626dc5208b7302ae05cc0a5949f171a12b4178911f0ed61db47a18fdf240e430c5c384291709527eb13843f088a1e0cac5868725223fc4a4f837724d5589e27b85070f064d3c3439291009a0ddcb1396290e1146665c7931515aa07145c084f7148204ccb2b8b8d088e11045c184ab269e1a1c3c1919902860134172959723fa1fa4b28565791e223cc17b84ad1faa2dfcb2a8b912ca253447269596acab0d6c99456538fb24242b28c345172154e636d9538ac9f052c25a531387461874989916890c7) (ReplayFast.packedGroup 6 0x2424af28942882314ec29a89092bca190c22d84112cd225d222dd66912d9104648489290c3a0cc476c40e58bca3ba203ac0e5122a01d408c967d0822116c98a44c5893a462222dc49d030e1f7c0d684c5230e25044a182f7095a0e1c0088023003e0064a0c94cb10a51046b3e81870fbe116c82a835d22ce3c6c2088291067a5802262c1c11239116e08c86a52cfa143425794b280eb01d4496440f900622049894075acfa01d44848203069e061c47981190d4a09641c380110a7e008ca5b82c502a20cb426a8470874b52dc0a8847087070e1c008802302a252dc2374075acfa242448e845b1286080c22d81191252131425880751032229c42288cc80eb403403a8941231e11240034075a01a1a4428786a5094a143428081cf19ae52cc0a9880b12820e94252850107060044011801f003213a4368931b22d6206c40e861f2832225c4448ffd081e418c5bd8fc502ea05dc339867700e9131628780110032131444b81cf011a5a4c68f44c5923e24a408c934910320e8c252850f201a1a440c3850106b203e40da8153101613142ce871488b7116c47948bd86ba061c410849d036922be16295b290a71a4486c8b7a8fbf141c1c584f727e9046608c967a8ca30d7ca8d41a389da58520b6c4f5037e0f3208cc93d02da046448493fd128504660728915127a241408c816d124e24a4328835901f222dc2ce81a31715194619f838701f216744b386d12d21167630b89068347139c23b848323da14520b6c905124e039448a893d120a04640d18007115e1a6c4948fef2802479c30b89410bca139c1c383891df254c44298819103a194432787ff20c616247e8848508ea16744a884b907aa01bc044816d0452239a2cec5e510a6193c1ec84e71df2206c3fc83eb0a9a386c01a88190ffe3f441d286512a620aa42ce88310fbe0e42457c0070a7614d43218943125218742878929070e0e244298e311dce04bc096844d1b1e12e41f4954b07a9068e0088023003e0064468892901ca24f44828119117a068c48a897b123a250c49e81190892247c1a283872692206480688af090e44ccb4848afa69220647a180110046007c00c91fb2831068e22488af0346256a457c915094622fc84e8819103620743ff8fdf0fde5034071853b0a5a0d3415182a104b2234c19886130cba16242db90fd00fe23b445788e302e6211a469c34d0a6a00644b0837a8347139c0d148bd889224a430b88bd11b254c446b48bd889222f44ad88bf8946143c66388bf1206145440d8fdf2c8922f630b84491252139ca9881a392023be440d8fdf2c8a22f208cc905127a0394494801f0032225c08c8109293e25a44bc861711be068c46948df8c2e24a4470869b230e0cfc95a88d911be4b0c8e794c891c3185c49481a311b2237c47086d112cd25ee34d91e692f359f48c2833f11e60a8412c891492d3039cb3e496789ce0f6499895df0e2a2064b0f4963869a0bec1bd49458a1e071a485d25b171d22ee0e792e88233242408c8203a2aa23ca08cc93d120a250408c850f08a504664b1891d1252039444b88bb27fa249c4a184e91df20f64412876710321ffc1c383890a6a006436895df11e6185c12c835905420a740718203281a10542db891f090a120c25c95dd07aa01bc08c83650a2122ee27489451216206c7ef8ffd11760e1c05f9295031e13340a1966f0de9258e07289631229259619792d292c70d3c1c380110a7e008c0a882c527e242c419788f292c30bec101495f89ce4f1a488c4d724b52416482893c92170e1ca64934f129d24260728914920f0a8412c88f2920b0e1c008802302a223d627c93f0882309641ad86e70a7e008c20848c1a24a41ac46648a981a6182499e48a39f9a206a445c07b1a09116e373835d030e14fc011825908230b1419640e5915259ac494830901ca59ec25284eb0822145440c881b201a3f7c451845b218a13ec292891088b724a4b3d841109d6129428a881b1ffa116c46092931115230627584a50a2a206c7ef90c51215116e27584a50a2a206c7ef817908b6064c27c84eb094a145440e87ef234e25842c890fd02c6041222dc4f902f21b5c22d45258a161492451c6d922f51046208800688b72de422d881a911b4faca04848b828619c441b445b89e20e1c1c58fdf1ffa0654b2186f6882323040728929094a59ac208845b0886223484b833f09164f4c7a18819213a249a446c9430886249c36c8179094a572466b81bd11e9116e5bc844308b6222e275881b1fbe4314481445b89d6206c7ef90c5070e12944858ffd1fbe13ac0bc86d71a9e572437b83e919e1104644b966b01ca24a4208845a89170044011801f003256e4468445b89d6129428a881b1fbe20647a18309070e4b24a3a845b128226f48f78ba10ce2050c2378471091e135427c89692546236222dc4fb1142122c22d95b91221116e22d88e08a4b56e422d441192521a44b3584eb094a145440c900d0db21c54310861f0c8a10444a084eb094a145440d8ffd1fbe0e1c1c189bd23de2e8433b86730ce21bdc0a185eb08e220e427c888b0a491046b3584eb0d22129428a8819201a1b6438a8617111a20943b381791146004400c808d0821228627d838700222282208d6931252104422780e3217e4fca47ac0110046007c00c903b11a12306496888d888a10fcb1d40e59152)) (q (ReplayFast.packedGroup 6 0x3782786c69b0dc61b9426a850b004212cc7b78fcb0d1215143658579243606b490b4dcb8db61b9c1b1833918da0d8c6e58f009bab2e849228f0c9b971b6c373836306720bac6364b5f895e1b4a0cbc4f102f2065c82c4915922a1b6c373836306720c04aba8ec2922b0cfc48a8b5f1b9613542598ca108da0d8c3e084e325fa04d40da8a1924662c0a6e5c6db0dce0d8c19c86e30586245478881dd116600840a58dd50616372a788c68909aa3c447b7c02300220e1c0a893f09e230cfc3719021273d3b0601095b2994311b42348b87070e157c010921a82df05bc8484c8382a6493a4f0c2971ce124563e086e70d9e245425984af1832432460a49158dce0cfc5af8af90dce1b6c1b1833913c21b9c48989150dc61b946418689203e4e7a641c2e906c631b61808ec293c31b9c36d836306721f041748913122a31b44f08c19060219e476049e18dc61b9437c89e1170d31b626a836325fa11b409a8fc896bf0ba45af87c0973b13c436784d51fbe3ff40c98b9d0de92ede810872896bf1b9c1a08a6103360d8c26a95fd2cc2129c25595ed182a303c1e68943888e07123e0c6db0dce3dbc37387c106c6051c0e481c50882111c4a182e51e221b6c7f58ca1205e53f20b5cc8316be31b463c814b02ae01fc2ca816a92871b9c36d83630672250c1748e1892871b6c373836306721f044a190a7217e1c8434d86e30dca138c26a850b0392071480884b703ca44fcb17855d025a11040938f6b2bce4744b2f8e97050a2eda85fc2e91d75429e3e089430dce1b6c1b18339067e3fac1a0894f129a1be417481c91c313dbe7b78feaa13b1b8c37382c2a1373dc42b58dc6a0df012cacd49438f821b6c4a18b090db61b9c7b749438db6317c78887c1205605cc4a1502f89de31ca815c6db1611250e0a58942a0231b2c25b81c89fdb1c847684feb8db61f045844ca182960d04a7e959709de12ac6504f7d8ace49a27aec1eb04fa09fc30380d88f830d7c3e04f27887231ca3e0c6e70dc63c4436d836306721b942718f27127e25047ae830105fa47447be87c118a93df636d8941127e2e1c811939e9ebb0ba476147c186c6143c3e081b49e4f1b9c36d8c1a828f1b9c36d81468f83054c17487c09e231b6c5384eed82f211fa661c64919853b9e09381ca9d1f043c9ae4e6b8c92172c1f485ea9ccf084c9bd4e65842653949bd4e43848a236459e4e3f8f1e3d4c1274e399eb2031271bc0410476022a71ac7e5107e20d43f3859a9c4f1914a3b4e1b810238563a4906e9c2308f4acd4e0f8a9e08342b8859a9bdf0f9c9624ddf8cb24b1a6e2c55b0cb617023cdc3b70f3534e60298111010134d62b9938f2a6a1892699c79f0eba03aa698cf572c0611a2692c82f10623dcc3a79049000203223f0c7e1265e371416c8dde9a071cf42f64cf183ee3d74411432189ea13dc9aa431f86420c7a66bd55d0a2d333627484a524e645aa240c3450901332e24e95c6998f1b9caaa414f837a053a3cdc02f0f351ac625286b091cb00ec4724cc389e2420a292d5e50a4932b60cd969698bb12ac8d54c5b8076317261fc4af2b99241e2ac8906971709b47be4b878d36595a306c5d10c1925f60378d0292f70484b0249798cca56ba4bac4eb195925b637680ba92d30104aad496184f2449a4adc4f91e4d03d625480f492a712a478849518a06550a0b5c4ab02d5250e2569508926b1404a5e4929895a46e212ac5cd04a90be617b82f8924f13cca6b491f868a4ee2484c04b02a1241e01d8392920b1c5484d8c3e92071a742d3962c9203387c709822712024edc68f49019c26387c1078e0290eb13bc43a84cb0992542c94a487589de02fc1f791970ff6133443a86f691e70ab4815836b08f24042476c03d23d1239e11e946491cb156496e81d08f47173c3d1825091c7155477a48e1863204fc16348df8422083c69242d585a20b54730422d89f2556210ac21511be08b411482271a65237e10a8d311cca08ac7354215842a237c10882131a85237e10a8d3504323a3a10ac20f042e085469c48d991be236471f820f042e390a46fc8df2c56086c1118e6691bf38dc71a82291c712366103820d2c9903862eb80e091af4cd46e448d38aaa4db2468ce1111a219243258e2691a3383c3238e0c919b01647b28f8491830b4470a489781d21d5c3a6459d8c8257da29ac7c31fbe3ff418792932d0510461af8641020e458208cd043269101d608c841100ea14d40cd96972879104620889410a6a247408c80752cd613c420885350b3a05cc1c393eb2812050c33881930ef6205483187be8b3b066cb3289528a6b046403a8909082259ac29a8897125a055c0b988c1067e250c4228819201a49bc07189410b3a45aa44bc8971211232627591e0917f051439948978822046435283831113123c7f645358a7e104429681190d4a1a341c39408882324242088535123a23cc19886e10bfe499492d4535882224243768075033614d45c387df89ee57ea29ac535125a046403a8e1d128514ee22485c28a6b2424890841088b7123c7f24411acf61044484894311e60d6c4108023282a54da208c41100ea04642528929126a145c40c947f123910464848075023224a429d85352bca190c208845b06621f7cb4788c88fbf1294ac2881b1fbe13ac34883310d4a2ae4b22833f06f60b9402b88e488b7) (q (ReplayFast.packedGroup 6 0x13c428582e5137611cc24f891920a215fc1d5939f183e0cfc03d95d913ae06fc57d447385ca051c31a816b0e220f0c0bc815321aa12ac60f8439088e10bc61089d708e6308a4f6c63509aa12dc34d8c6488e71c440b583c302f24a543be87fb0ef6418c3bb80bf09aa12dc34d8c6509e21b8c36d86cf0a023c8445283d9071a371c4068143165a11cc9524959801645924a4d447293918d631a871102d60f0c0a38c2909e242d443b877f218918d60a38bbe87870f0c59840bd80f602f21e1c6350786001a31ad57d0c69251e2598c648c6b18d40b5871113da283a44cc6e509aa0d54318871f1fb518d6507816b0dce1b3c864957d18310f0e5078b310e222c4c0b595d90dce05ac38889590d362c4c26a83c3125e22640cd9671067e1be49cf82fb067e1be417284d50e2205cc0b584f10dc61b9c0a588472bfa26ec3bb84ab0c6a27a487590208c6b12dc26a869b0dc61b9c03c91c916b2319431a489982e622644238777239248744a343c392b21c44589817302d61b9c1e18949096631ae5ce92ca8787256434d83c3243a01d21e1c71112b205ac589864509e2052c430833f07864e7a589cb1318d61b9c60a43c3a0460f0a635cb310dce415457c4c658abe1a243614b2d89aa3c341e64b13828e2cb45894b31828e2c4a596c9590e2205ac26a88c90ce22cb40108f28965b05ac38889590c8a13c48f08671078525660a3895916271b9c606495992b2283e3738bbc92b305ac388895913db13c436789ed13ff19e437a887710e61dcc40a814b258127b63738c7f02964154589817302ae211c3bb877b1e86418c0ce8c1713da039c83a8c77085e31aa4acc6e712b23062433ca6f251629aa388c1470e22298a1e1c69b09aa142cb4584b31f9611b423486c325fa0becabf855f026a0f0c2e047118e221a6c90e8355273e22cc3f8c4b30c7a01d434d86e309c61354285902119fe42fc236471194a227fc507871120aa29aa388c9ff14d629bc3888a188ee33b141bb8ed08e230bc4256816b0cf2283c26a86db0dc62d7c0a18c170dce447c3b587710e223d0c3f88867165a55a49e989891662039c4a98a7b085e29da598c98914fe039c2198a7a965b0cfc26a86db0dc62d7c0a182f1141e12b488f876b02ae05ac33c8c170dce42ec3478729165a26248e4864114f52cb6507833f02ae135436d86e316be050c0b5867905e242ec34787290c2e120c256911f0eda3ff43b587ff216a12f4209921d14d1283e0a38a6293ff29440b58a6f12b319e4a74491589224bf2390c4911fd643c238fd5150abe19720b5c6db02d629c22afc55f0aba11a20b5d01f0db61c8462a931502d61c7c48a814b12b24e7c1ba83731e1a37824acc1c302961b6c62f84ad05e20d54815817302ae447c3b58f43033a038c8b08c4d240e279238fc1470e3e415448a8fed213925369708eac90133c9464f4721828e1c7e36d8c2a82d71c7c30b8915028e1b6c373814b203e20246328c8120aa2c540ab921d289631e40b58c85205e1dac60b955713dd05ae36d86e718f2415458a894d129e1c8426a892f0df20bec4f782e52abe3c9c0b54809a03e427438f8915028e1b8c36d84d50a1612bc4ac8b5f1ede149ca8a8809165a283c214839b13fd2cb660b84351929283e0a5871f0db62cb427790c50ef6418c5078cb3095a0bc464a911f20aa2cc2507c42f083e598c0a9902f141e41d46534b2d8c8232aa404c4d5095e256436d86e316be3dbca8a8527262a1c7c30b8915028e1b3c285840d217e119c86589ff192241540e1880893ff12bc26f84d50872102c5d38151002a04d48fc4809965a20244ff50cb82f213bc49a8777218920260ab81792aae20243bb84bd218942fe29384d525fa11a400a8135072e47e27b7c4d50db6152c1c1871f0dc61a3482892fd0afe328609a966292b312bc39086e30db613547b78ca10d1218d44ac8c4c8c6b10bc31a84292c792566206931512b2070c82a84d50e4212bc65086891ede1b8c810801703b600740ee90a782120a6a4acc4d50e4212bc6508f6f028e1b6c4ac9022a13b1b6c62a502f85e24c5a80fc9151fdb1b6c3738fc9a65a306a6e5c42717f1327e2758512922b1b6c5e641478db6051c5e689150dce051c1b184e3177a2f1c5288b7902f2206440d8f4320662b941af81b509222e7248ac6e70db60d8c19c891505ee1a946364915922a13541e686e7028e1b6c1b18339193e372c0df89c1055a3a5a6e5c4d5079a1b9c0a386db06c60ce437281c508823a5c6e58ed91fda3e6ca778ae69b971914324864b1dae57e476a4c9f896e135464f966d000d327e1b1913f000d24560a38bca835b072471041478db61b9c1b18339122a3b441b18147035a1f061af81c4835b06b436d86e706c60ce43e08915028e372c7e482fd05ca0da43e88ffd06be1c8476c869b0dc61b9426a850b039212dca108447203e44fc097812d0882049caf38e9723a22e1c1238ed50ce23d5cad8864b2ca2327a80fc4b7088e10d47bb41ad8db61b9c1b18339028e372c7e482fd213a1a6c37186e50a16124424d901f0e4206b40e2962f024e04bcaf391d10d8640bc0ff822f24fe56ca817c2470b0e432a80fc6db0dce0d8c19c89151da13f2637386e305861b6c37383630672051c6e58f0d1f91404634d84b703ca3fae2ae86ca9f933ac47618f11859a) (ReplayFast.packedGroup 6 0x2c00984eb094e112428a881d20c602b4037809102ca052c02b40ada25e195c22491610d0a4514a4b80ad1f7217bc2fc85fd03ba04c41ba945721de525c00f80b303ba0c0c10084fb1d824be489c5161a25e1a141bd8381050e196c097821504922cf28a2d14509d6129c34281dd21de145456a912510360cfc7ef837b2c8a106a897c685225e13ec80a819b09d6129c287940b0a2a206c7ef964515a544be342906b225d44e600580b112b251c4a99512fa4ca4ab456a501586624fe2592c1bd291d1a1612c8b250d0a0cd42ff9265255a4052342c3350d094056592833503ba502c80a833f06fa17fc384830322421a2c897823d213544be19a812d25011a162ff870903ba1af433f86852135405659282e5066a17fc38481dd182e1a1c890868b083640542c4909b96ee197280ad015160629ac62984ad2a3d4056253909b0d62405284dca732a3e2c2a592c3350bfe1c240ee837b07020cfc0e181bd051e097432e812d088610dc91d928100ea426c27d91210a8a168cb2f84a1164a44bc89c84e70a2a20647a1916115ca28649968af8a2c34f4c8928a60a2732c0c5358bc728be547a897ca6715fe449461e51278aea1604721512189f61b74341870a9d83256400d800b09f64bf486c84b123f923be0ef8ec111dd2dde31980750c512dd62d18d0095a72ddc5be8a3f16ea40ec56950ffa3ae3cba87ec4fb20ce49ecb2e506ba0d60cd43768133266e0cc45c4932d16fd436627d8470a193052c87f50bf887e001a4ddd5b7137637222e1c5790b8542ee09c90a7807e054284ec2ed1679426e2cf8fe08e3b1c7484d82d905b6372284dcddd05ba393a835c335148140c647084e4a0570bc40a584ad2a19407e27984af0a0e3cb40468439085e0f2c9f5901992b211ec9474fed8c7a1a848f3445b88b6448a7f5c32325660ca27edc4fd2ac13dbe2ae83d48dc71a6c37187249e5313e425984689e4f13a48ee92929e4b1a6c04a920e82d717940b54f23837e3ffa786c4f129e13986373832c8ffb02fc3bf87fd22ee4a526f1c2cb059e39823ccc2f30f31375e2ec90609b9b0bec8e886c4995713c48974c9fa8123db47d54c8586ee384a63bc4ab0fde418c8cf83ba98cb191c9d84bb78aa600d41c74b538c8e45ba592cc53162729bc4d4cbcb265a30623cccb4b05ee2d4a39bc42108a11c462a782251de9086610c84fe8cdf19fc33744ff80521e62208c4f92181101e259849e87df01d427f86428787159c13b8406872f04443f181b78e6e0aca0cbc4eb2b3e063a0b5c4cb099a06dc1f7414782f2388a04ac6cf02d61c440cb8397012a10441e190c9028d0f0e0cb871102d60f0c91986e3072e314a04ac6e3072e065c1e1871102d60254919896f98a6051eb308b02812b138c0a392ad072e02541e1871102d64bcc0bc84f10286064c3c088792d0a57c23f8c2f118a51b8e0a3835512de1fc21cbc96f028e0d543f8814720aa065c1aa871102d60f0c0bc84f1072e10d43209161085e038c371814303261ddc3bd87811e86418c43c90b524be06744d4907516490e5e0a3896f06aa0254388816b078605e4278807506761b8c0a18c1703261e0443c957728124c441cb84508dc71b8c36d84d516bd065e4b7814706aa065c3f8c69b273e48743f8433b8dc61b945db4197828e02541e1871102d61b8c36d84d516262f2c256819717fa41545af8af10286510ca87419796261c440b583c30dc61b6c26a819717864a4c43b877f1742050c5af8bc6832f2c4c0cb84af178d065e0b5871107861b8c36d84df09aa1b4c0a1833b0ce21a342b184672336065a19dc6e309aa1b6c19d896f028e0d54372846907362ede8508bb696270254388816b0786001c2788b7910363ff40bc8fdf1742050c80d881d20c61fbc63584b109aa2f2c6328bc092df23e4388816b078648cc0b583c3028e0084388835503ba14bc0ef86e30db613540a58c770d1a2d7c589867912dd31de0a383550d3648740ee801d03b6005c4959055182e429a4e7c143139e2714632d58102092d66ac181049663384c1b98e968bcf05e427885e720b122662c989ec90bf12bc97e43a59da24c8c758430f83b6077414e4095828e0254818848f082201d45988c64812b051cabe83a5061e051c38883c302f205ac04a814b10be59844238c530eee1dec2538f4320c6582204acae502f22f1c635906b091e0252187c1470e2205ac36d84d516620cec18783a510be5984aec8939067e48a4247889890bf2c1c07d8b02874b135436d833b028e12bc5ac430f89aa1b6c598830f0677008c008838707490c3e59881470db61b9c19d871102d60f0c27886e309aa31dc24784b115ca217c346809510c20c3c0a1860108e20e7c007901925190c3e0bc86e30d9e135443093d302861e142388fdf0f8a065418780b7049a0a040ec95411ee24064a12957890bf13c42fd8c850bf602540bc86cf09aa21849e981430f0a11c47ef87c50ada065418780b710bd32162ae929a98ef2cc40a38c658db613545acc54b11312cc6abe8146965b00ec7da4b139bc637341858dd6941f00248c549eda88241624ddce4f059a392231acf23252511ceb01909a828f051c5df814708e630940b5871124660f0a239c6350e2205ac1e18179108e1e0443c9687028e18d40b58711078605e426a83cd2cd227b40a584b70d36)))) (q (q (ReplayFast.packedGroup 6 0x1d40ad815d06b203cc07c81870dce413479b8025073b0e748118f28a58b0d0c60c52b598be001c8fb8c40901f01d440751db8a02476a959c36317963c04641cc83241d41a626b9068a54b0d145834ff790f647fc34786711fed4a8e34e869928994a6e1a18c14a51f041c784523996ee0e2c91c8074a51b0c9c7e0832ca1e7311487989e68fb71f6c81e528785d20dba131c2630f9d4a061a189d4a4f71bb48bf52799e3a2b52661c6d10eee1e0466152738fa2424203ec2f300f201f484852698c3a10a44ee525985e601e425a525386862ef2922c18706b24962921c43518261104b0a8c109ddb3bb46274cc3a01a21e46618718a4771d74074521d83b6076412152198f0221e4a16521782a642da907c18706b206d23b0c4fd21ca0cdc3854117817e1d8408b52038c0e4df28fdd51928b147b61568006a3bb3b441b28ec2a3930d7c0dc92df00ea43fa0dcc35f0b3a041c24e81b8a09b47248264fe59fca17d4850435d86ba3c6a8e7d18923930d7424e9166a3730d740c3832c9d5f00f475780d8a35b09fc46f8282a35709fca5d8282a043190403a9020a0a341448e951a79fa230f28cfcdd31fe23a2a29ac6d702f20dac3e785350fa119460df8650a1cb1824872519b8ce250b28ccc6ed0fbe04ca8cbc3e726ad27fe27889fea317555c42d49439286494a8c3c14b031d46160bc94faa2ff45540995177a20a45ea8b7c40f0fde431e256807b218d4296852827ea2cb0cd4710516186aa584a889c6910bca1b442769112a28b002486d51398d3644be9a693ec828f051c003512785da490a1d4c3a908a521d62f28874a21f071c71050fd86a60dea87dc6ed21b32f2409950d3829641d2808c0931a8d1be625b86f90d36404400b853703b6003c0ec86cb0b82023412149058c3a24121bcc35306f119f61a1867ca16b0254883508b80f64682330c6610621422627e83350c12517283bc33506f941ce04a91d2a02b082446c40f3819e0f8c0c580f301693e2e8aa8b809e230bac1b74c7783963882212c42500e9163e19f858f032522fe0ab90d28fab17dc3e3c25d05051d9640d95848293052445f472d87fe0a1234bc2592c01163e0b881b4898b131484441598dce05f20aad0910faa1d943e99063055a01ec788909502ca046c63b858f02aa05640a4872c8d2b4c3c207417d830e14341ae918924323c6a0bdc363117900ae0ab83450da2561c33a867b05d21f3c3e887d3200e3f5c7a1871b1ffa418c23b869702f605f4ab490830f8e447c2e58053005641da33ec6d12ba613a425390012636422c40c881b104a1a5434b900d1ffa1f6438c908306d215442e5867c9ebf45ac17b90fb110d3c4603d917f06dd3b3e142827d2a2a52124a8c4a912a13b067bb85850d45391e2c591ac8fef13cc25791f50abe327a378c61d0da213b42f283d92bbe1fdc43686f09bc70d1cb3b4d318b1634c4a32954098b312bca3e9515193d133e267887721692eeea7b8873285d2e7e03d82e9221e046a483cc59120d23be0ee81df1f15239e28682c5058219b483948df808e566a37fc1df03b2391a0dbc1b724b91bee6a38e53044a3b522fec2e9169517e62538ba885f30be478041f59fe206360fa8ead1c920b6475c40ad8a565842005c00b066a02b42ff8283025a06322f7cf111d6106360058335015a49e42ff87090ad6076414180d127fe239c0c643ad9c660b746e141f59bc6393c1698ece836317e42fe934f20c201345dd91fc81c338bc6b48e0704aa3892005d06b0015020e02a8571259d002e070800b03ea448446f83ad1dee1bfc02b88ef12b249ac345845f114206c437d92f91d82197409a85810106091a0d8c00b03ea038489083ad1dee1bfc02b8ced24d6117c450895911de13ec221870d0bde10dc5cf83e520321394004800d010a091c2c2815f037a06c41be4ec18df64be432e857f0afa598a37fc0e100163b041d6c3ad070108861108e5b1a5a08ac722431da96a082a0fac783015a002c070912103ea0c741d6c6ff075a2cf41768b728dff04bc125431d86ea106cad982c5058604fcab741f58016110c0fa912109f61e0c2f7838106fa106cad98449058a0b0c18e801b001a1b84a99843707ca51c20fac00b01c21c2432e843700ea1a1c27d90150e1213ec890868b0e1a23bc16192f92b66106c893400b81c2076486c856b00160636897865c801743642b581f500224c940ec80e10bde002c1c0822f0cae448487e8545091a123c2c3400b888643642b581f5001617bc8a286ff0df600347af80ad037a44e47c5818ca28b10dc1f25139a8e249ea86cd0670e1251ac86c512fa2422dda195c6e1065542761db82189f7308cc71d4ec191be0c0a71dc57b2a2d237e47790ee841f2ddc14e4209841e08849db82091d22081c736420984124662107ce4f1c8a089c1078d2d276e38ea342c2211c9e39141138d2c844308846a2821b1a750886110920283df03ac3ae87b281c3196c384843700ea03841c086bd03de08f418141ef87021c2435e923b09f61c3418188ef16e9038632d8709086e01d4225923b037a04bc27d8687202a1c34a2e8ad301c223bc74b8d010b4615ec1818b3d213a237c73640e183b22dd40f740b3a9262c0a056cc17015a1a145c440ad8d0a2904342912f0bfa02b419880e11d82525a056d16105ca1a148979145292e) (ReplayFast.packedGroup 6 0x13c433e814302964fac5f68bf517f60e341f1467d888a19f49648165087e1db47ef90f28cbf4ff432f8cbf18160ab40a582e906de593c3e8807b1fbe32a40c78439017e32ba32fd3fd0cbe001c278816b188902f605f80bc8cbf4ff421c83e72592197c9648007055a12d433ec07b1875197e0a5890f121a30140aa8bec87c702fc03d84ab17310e7627990eb06b259a40c393fd096e14347d5885f25fe04d4196842f0e2e1bac79890610af20eac2c2858681ff0e7407f865f07c61c8232fc0ff073a19f432f476385d2052c31c465f81fe1c841ce40ff909e03fa1b3cefb1dfe590440d838d02863ff4aeb846e81ff0e74079836701fe0d8c9078153073342dc5e640ff81e60d8c1ce8367241e054c07f90b711f103fe079839d06ce0d8c0e7920f02a60e64974810700ea038c1ac92df01fe12cc0c3913b004e42dc3688bc5094e2de466b881910361ffc3fc8ffd16e62dec12c86710aa24bf426a84f9065a2f0c162940d0cbe3c821ccd0b713810d9e0c38363039e277c496892b178e052c1748639067e22ec78192df01fe038c0a9849d22760d9c92c964f0ec62d3c0378c330b760e649734367925624b415682a706ce2e245a782590b6e0fb434086891f4e083c5d1832c87db12cc361439d81e60d8c1f6839d231231ac9a7838d0d0e12cc4f38eff183a20246224c6b86c631aa705d34f070e1e0c34384fb1fe606c49754c6ba312315a2ced32f0ec10e761f680f3073a167425989e718d605e4b1c8c63188a2024338883728a2050c25192f118752026275904b1ff6050c61d8809207931ae1f6839d183916761f68c57073b03cc7058363039e13ac34d966d0b3a0e7477c881b1fbe31ac81e814325e531aeb36800709d63be441287d9055a0dbc1748bbc873b1a6c2ce80752cda001c1af84b313aa279444981791e4e472463589db073a1caa705c0f31c16388a776cfe72041382eb368363039e0ce48f68e0a9c4703cc4ef43ed909e03cc9fe8e231dda40fc05f84eb09663becb20881b02863f7c3fc8ffd252a132c26683ed071a11bc33886f518c540fe9fe89e69ddb13ac9fe84b3030e14341b181cf18c6279c6228b7909f2206440d87ff0fda3bb421592e9189e038c8a9843b18753bb600392c921c1388e9fe8c569a53256c27c8f312ba92e7634e90611e6245323f6c4cb07ae2e7427247179bae3ccc2bf849e8ca343043758f3120c2553a0b6c39908dd05ae05f816b1c4503ce32880f3218605b421a8f230896111c0038717183631346218c3906864c34b3b4717821613c436892430686564c29a87d10fda21fc66183690e2e1c64b3b903d08ee120c3259511186123de1a184eb0db2588481e40f38ca203cc39088f707c72de440d8fdf09d61e0c0a1903d220a4d3c1c684b30d0e30f41b183e3239a2de440e87ef10324034253903f0e2e0b94179868f09061b245a485890b760ee460743e392261e0c9a7804d028612cc45086870a1a054c24e913b10d60b9417986c91692169c2d8919307c6460a47bc7210cfb2de440d8fdf09d619f40a582e9032640fc0b88d288cfb2ef447d88f70cfa2f32694c363067e494c90b81b4987b135c0b890aa8e434a6c60a8bc70db234a2079c65101e612cc1b1872109f61a1c98787828e432de440d8ffd0ff23f7c25384b306c603e41ac920f1e12054c85b8bcd11f223f4ab1867125fa13e45e1919b0e42001a079c0f30ca118e6a948cd481e712cc1b180f906b2483c78480f309f61a1c97e40f382ba12741ac80f9125624b43898c5509e22e2412c82a105364f2c0798c3d0c52160462a892b125a12cc0039615266e311c34086890c7103ce1ac80f91e12061c2868443085a03ca694c14b05d233568038369090e11dc880465186c64134694844b1e4610d40df8651188a430c19c8cd518c613bc60e8eed000d3c7ea8a8f6a9a53432c78f8d28a1e31e0c34384fb0a1a061c37093250e161c1c1998f690362450a78fcc57109e1e0c0a192ca909f1e0c34384fb09660d8c9874721896603e41ac920f093a057431482fd21e21b2c39086812782513a314c4b30b6e1b0c34086890c523c7c150884f0cb934a6865904d1a524b7462b8c4506c603e41ac920f02a642dc2248b7d17da3c7c30b86332a622fea694d04d2196315c4ba8c45096634a299bc49d21e208dc3614d2998c6001c5bc881b1fbe1fe47fe8d28a1974444865518989f61a1c3c1934f070e4622865d66d27fa413434d835f0b3a12cc99b90cb16f2129c40d8fdf0ff23ff4003919b1f933f245e6519ba3364cc2865c69b012a1cac62a8617178e311c60a86d721954cde61e8bc3265a304299ac7d106d134a6a1686710bca34a437b53318bca335c694c693220a0e34694504d82da4132997c6df0f061a1c25992fd004204d468090610af21b0a992c50d030e1b8453651898042025434d91891fe21c8c259850d1f961b0c97e8fe705fa060cb06504d88864132245d2f109163fea991d32d179d4c5e0ed81dd05354b2e2758b7910363f7c965530fa5fa04d490752e1828619c4ab5504da09a49c496ecc5725a713ac5bc881b1fbe4b3e965814b179d4b2e81e8c1ca5930ba45e7527186be1b8a826d04d0a1a061c07c835906c6483c0ae815b085a2e44079c07501e6096406982a1053649c49e58581004a3ccc0f48401050141361b1920f085a)) (q (ReplayFast.packedGroup 6 0x1f41b1931512860714220963d06d62c2c34d8095128e1c8c1ccd023193d0dae5848435088e110457e8b0120be2bfa190c69b096e4d341904367859a385a08bc07d022e0d9c1798783269e01340a1847b06d644b420c436b961623dc57282e920262be419f927886cf0bcc3c18b0318ae53140a1863905d22f1a179d34f070e1e0c34384fb09661a6c7f491d50db61fa44a386c30e1617445d781770cde00842a2417786263fc208bc07d05e6045c0bb8399210a1b8a0bbc3990d3620841b54117822e2c0c275841515ca2c2458591e10ce20d9a08bc47d022e1c4c1cc4117896611f40b9817709d6001c23a869b012a14d44798ef921c20ab419f881f05ca1cac87a86170ca6162436486810d121a6c1748117074114d60b989e51382055c253893282ef11f462a836b02ee315a23ecb0309d6267c0038ae505d243821b3c4b3160613ac4cf836715fe3fec794842b15fa0e348458b0085e701f423e82f28a5f09648fd447d882a11f225ac15705d23f5a23ec47d073311d41cc447d86c607245818b0909d62b94253814b05d22de485b8ba91032206c242806f0ffe3f7c21b8847031e2c042659546882b18c483943e386c24eb4768432986464adc19442f380fa0d8c0e482f307c6105423ac475225a055c85b8c0a88eb1e2c20cc157216e2f3a20acb0909d6129c5bc881910361ffc7ef841515e2052c17490b7108e2ea40c78485099601bc05b81312a5603f4597441596f220943ec881b1ffa3f7c40c900d0ffe129c2758ae502960ba485b8847175244140c7836f090a121c265806f0dee02dc32481312a5638c48c0842116650f8e581839982ae0e6465e8bff073b0d14b244399978e5314aec42f380fa0bcc1ce83990743055c89290b729dd0e661d0815707310e86003869b0966129c0ab8b79216e206c7ef87f91ffa2e5c8cd81431786256cab58681022f23e408b439d85e62c241ce83a087774cb457843a195f248cc572439d800e12cc34d850b2c5e479c1ce88cf20450e767f6835b09661a6c285962f09d602542538b7910363f7c3fc8ffd266230f479b8aff0a1612cc27c953d1a510bce58182f306d72f1ca088c1485e731540bb8b02854f0ba425595fc82ef05cc34d850b096658bc495815723ce408c3208617178e311c42382e921aa1ddc23a84ab0ffe30cc7fd91a6822f40848f340ff972e3f3c7ef84790ec903ce0ab90b680fb0d8c07980ff00fa1a1c3c1934f009a030408b843f088a41c464f8f5723fa1b142978d2f066e0bf44ac918d1c160364123828b0501045e0608783269e01341c6814306c649c4343966909ee12dc286815125220b940b490710d861a3c0bb8117054e0d0ca9d42a7800e30448bc9272822f001c15682a7188a13bc08b87db01c60cfc78442a797ba31d405f88a5173e31ec2178c6e82ef279c0b7d2812a7505a6343895b0b3903063c19669004243c203ec0f301fe01f4060927118c6306c1a187631799030607f80f300fa49c40608169086605ba0bac671114905be27883e302de0d0cac987d106d60da415382e505d23fdc59f416f888a10fcb3483631226304ca298c11017e426445285e10d021a24ab983390b6e40420b4c07d06c6001c15683391d2d040e1569286818303fc93880f3018210cc21f84f113ce1b444ea92812b2654844ed89dd02f221fc8ed847d2265030693880f30182052c4e040c193ce275494080071742330c29a40bd82d6001a03ec07d017a10fc222963d06b259a41b1816902661a243408b7709e610cc22283cd087e0d640c384b70a1a096414e82a100ca06ac0ba40bd93ca02f46218007179a02fc0a582e9113e063a05ec007179a10e415682e928aa593a03ec0bd00fa12dc21f844508660304b1e836306b205a43388b7b10ee21e43b987d906c60d640b486890d0213cc2198445079a10fcb348187096e14345bb816f0356040c0bac17702ea19720bbc433088a1ad42cf83b11e6905d67b490610c263ddca2c416f86b2111421f966922ce054c24e816f05ca0bcc174887b167d05be1b79095054e18a45a6416989e6111421f84b71f56502442f8c9f231a3d5c784855f2a2a1b1417e954d0cb9030627981870a1a27044ed89d913ba224444a814b05d212ac1ec83a30c720cfc0b480e322a6106440088030c3e18847ef8cab20c6211c0c7867b0cea05940bb8175018253d203ec0bd0e42001c8fb807d0286052c9f58fab17860e341ca867117822dec03d84ab10ee1fcc1dd83a3263901f605e8721000e47dc36884f100fa2f0c491892512422e14174815504b205bc6178671073901f603e835909e259a42798187096e14341d086710d0205bc17282e911f22cfc5b984391a52096410085a70cfa391c8c882488743256c156966909e6061c25b850d1f56217c7fd8021002a04d47848b9d1e6a194407183a1076215e436482e5212212d43e787d100f61ffc3f6841518611c8627889c1000e052c1748639067e1c844ed961513ba041c0b484ab085e2762390c9c1029613cc0c384b70a1a10e493489d9095605a4071810713ba0e8c20c416989e6459c784815310be05a43388cab0ed9106636884192b2a20043b587ed02d2121c8d7467dacd213cc2868f0905360a8442f820119fd197e05f88a4817b40fc9fe865f087e11141f18c0b195e32a40a582e901790f8e2198445087e) (q (ReplayFast.packedGroup 6 0x19ec58487d7817a12b40b994d1068a19c4af790348cf702f46058b3b29e6311232fc6a30ee603940df867b0ce210cc62189e50cbe31323dfc17d1422311432f8cb48cf702f40be87730d4606fc25682f70f16484442e87f91fbe039421984f3095e1efc4e88bf317f202fc33d8f208f7f02f40be87730d4606fc25682f70f16484403889e48f1702f46058a11188a052c03892c1017e4caa351c6a306c644f407246a38d46111407246a389e61e2c3df94090ee63db42958527017a217c0ad8a0f02fa039435286a31e6a10cc1d847bf8f16050c05e8671195621743b687be8f17061c0df877309e602f4352817d06c63eac5af86710dd219a417b878b067e4a323c5c369017a13c43e787d1201a3f7c7fe91350dea31142669295054e274a3bec2f701791dce21f80e48ceb0cf47614639821e34420bec0bd01ca025421f84f30d4a0d8c89e817d0b1b0ce4180858c88f30d1405e82eb2c96180ca9181430fa611e47d588152a890e8605e84f3095e3eca1cec2eb13810dae2af94ae81cb001c05e836b05ee0e74072918521221f4c40a9063064e16446218c3925e23fec0a1966681cb0e740728c1a873b02f417b836b055a0dbc3e89593054e03945de436b800e0e740df89e5017a03941b5839d037e0bdc27889d502f21b5ca9095930fa20dbc4ed929310e60c9c2c8864b13b224d421789dc873b02f4072839d0741188605e8bdb18e653cc58a439d81ca02f4153839d29722b921cec2a717790dae1b581bf07390e8660d94b916110dae1b18620864f20549308e4d0d5903960728327000e0e841b580bd095e13cc17b867d18850e861b5800709e20ab40b58c45017a1a4427882f706de3d7c3e887d31ffa20548418647284d0dae003836b017a10e417b928310c630e21ccd4f7081d0dae00382ad017a12bc214843909e60bdc1b787cf0fa64034a7b8c3b231e30c2072c32701ca27941b1832701ca07141cc8007085e141c25784f3030e0dac78f80bd0d4a1fdc1d082a71dd216444e24399800e0c9c072836b054e0e6231bce971dae16763268ed4873327244e386f113a50dae05e843908520e645058a01142227ec17b836a873310e421482a7139a02f417b82a71392274c4e2836b8732103a072c1bf0882111c21a812d017a1a9427987f718b203941b5813288eb419c93e436b89e612bc28382592a06184c4a495330a721ba480c40e5854e039457886751809039605e836b0cea2fd494c80e486d72bdc57686f115dd0c9e05e86a506c60dac19381c487430a9c4e685e5138d0e764e082a713c90e6627984af29ed0dae05e836b02e611041cc8c43206e2f321ccc0bd0d4a0d8c18082f7017a001c0b986a52cc2055c5e18f0d02863eaca3e948886d706fc58481bf15ca0a9e05e82f70cf227fc0a584cd19563c3442e917c82ab0d7c19d40bd817a05541cc836b00fa0d8c6208c61183213bc05f92c524923f7c7809334817b02f41b582a7095e3f74085807d06c622840e2893907b50e661ce8399017a1bb41b582a700fa310463084ef017e45fc37682a700fa2c1c9528173026650d43ef91ec873b02f4153843f07321bb41b5807d18c2001c156917f00fa2c1c92f92a52b110e6605e86e1054e12bc79f8fed06b6488c78d86410c6e0e841f740bd80fa317c03e82a706d605541cc8c41017a306405f84330bce05d462540bd89e202f4620439980fa317c1b1807d054e0e640aa832706d6310463080bf256a10cc62588a50ce22dec43b8bcb0efe461a0aac155000e10fc153415580fa0d8c153893712760f9c1b58439186e3c040aa4327830e0c9a1ccc2a706d6042c1b1885886d70dac03e839913c50c9e9808326873324c415340f181f24c5c078436b87320dac153439987321dcc15384f3095e01f41b18f010b3a13bc1ce8bcb171a3f54a7e814b18320b8619f82e087331dcc15384750c720e6433a839c8c73167423a800700fa0a9c980836306023c0431c84f3064e0624a44947d10bd1dce03e877313c518e623a82a700fa0e7431c8c188ee7110415343278dce0d6c7308fc1064d1d962af85bc8ec73c3c6f1472182ea179a33ec0bf09de42443e887d71fbe1ff433dc86f031d0b86a9b8f1d05764bfc0b882e08ceb13c4add8e4d1fe918e6ac98785206518a67ee86218882071230fc38d2341184e5d3858b0501167603e8c408a6b4cb4604447d8a5a14fc91c447580fa317a20cc4cb108d0f6e1af932886770cec1ed43a180fa24e21cec07d160d0a9e153839d00fa497c85b8bca873b0a9c1ce807d13510e7603e92b2873301f463042a780fa314a0d8c6870f0613ec7f986e103621c1a08bd4cd285901f603e8117054e0dae1b1913c854f045c279850700fa0d8c1b583a1000e0e64153815718c60e745e642a782e60a9c20c86711fea2f3c6229219108d10667d5940902860e3423e42a7854e19c47fa8bcf05d2055caff84ab08e90a9e27881731f563fec0a1819308322f3c1538c3a873359a427983630d3602541e6894712861c8c0e284412c7a0e6223ec17309e2064c3be878108321fec43c8c450bca1a4a23ac439187510661a28cc310d10dae08b84f30a0e01f41b1836b07433ffc3438783269e250c94881c510be013417982fd088210d409b91fd073e464c53685270dc23ccc1b093ad000e3a64ad68edc86d7001c08b966909e6) (ReplayFast.packedGroup 6 0x315c60a9155200a2c0a0a4c0bd05ee0a9c275862b1032206c40e8825201a3ff440a87d90292306c60e836f0fae1a44a134149854e0964315881d20c601f40388363017a0bdc18084c51cfa073c0e481d501f2483c6d58153013a497491f886b1f8a1e9c47d805302910a9e0388c55054e2f1a05dc363039202ea3ebc589210645ac2f0864d0c2e197400347619e4e001a351c36318ed19f698589ba8ca741a478e40bb81762c0a301c4fb0cba1c7c5ba45c780e230522c6c07106c6072435144cf817a01f41b1858c898b0d8c17b94d2890b54e49a04245852a091223cc69110c505962c88164874351342fd8340873b3cc41a0c201041d0c9e0df84c485c3442c357416f8dae133a0b2c61d0ca621243ff900d2625039603d91bf02c901c603880e506c613cc4a140e582de01c41ce84af09e602f422382f7112a11e407283410fe62ef2072c0e5073a01c40b780bd05ee13cc22384af00fa0d8c1808bc3138202fc6c1941f232905be03884f306c6250c05e82eb00e20e74223889502960b84193869102de02f43f9814b05d612bc279867d21221f3c3e8842f201a3f7c8bb8c70864f0b8405e889509e601c422382eb01ca59a425783a10cfa0c9c44983da864f12bc27980bd05d619f4277814b095a27c481e90d10eee1dec7ef84850ffe0c9c3e88f11085e192c7e88a028743052c05e82eb073a0394b34807d06c6311418088ce85c301c422380e5073a02f4175807d06c60c048aa80dd2236360a038c0bd05ee01c41d0860305c21fcc3eb8ae685c321a403882e10742180c2e380e509e601f43b095390fb5171e05e82f700fa171c2c88fd517a11f6e05e82f700fa106c76447618fb602f21d0c0bd05c201c417b847907421c4c34887f31012218c84389c3102a10d42078bd4874301c407284af074206fc7ee8bce874321a41ce807105c202f417b80e5095e13cc03e836310a60d04a9c83011b063b242c88be5017e27121a0cbf50cfa274a170c071017a12b417b839d2c7a21a40729669095e13cc03e8be705c22bc43eb8c050db654e479f965517b20d047899597168e050c9f5841b26cd0b860388869017a0bdc1ce963d01ca59a417083db10f90b864348071073a430c5f38bef10a621bc4e680bf111501c605e82f700e2225417090050fe6180c586859107420c9c4d0840f086a2c3a301c0bd05ee0394376807d06c604cc1998c6c85c302f444a82f7073a58f443480e5095e13cc03e836305c21b6ca9c8f3f193e1a0c18090211d990b8605e889500e2052c17b839d188a13bc301877b05c243140c98173162d180e2569063064e447c2c88b2685c302f41ce8c4509de052c17b80e50dda12bc27987d30c060b84099407181ca12bc03881bf224518a6199813280e302f444a82f7073a12bc27980710c521fcc23c876113d219f46334761817a0bdc44a807108f20e844394479a4f60392038c0bd112a0bdc1ce886901ca12bc279807d0db654e479f8479193e19c403889d88c5302f417b80e50dda12bc2798c4509de19f44fe8591064e1dec862813322aa27c223cc0bd05d601f41b1859111210e7621c80bd05ee0d8c25780e5073a18a43b08479088226743eb89d288f311041b184af01ca0e74314876110d213cc05e842908f2227c80289a30732269244fc761073a0d8c25780e50c52279a23cc9a708f228321cec761017a11041ce84410ec221a407284f3017a01f41b1889f2a720c0447689cd138a23ce2c88ec891db01f41b180e5113e0c04b34814b119f377401083da913f03943b084410dda04cc8aa8872912b21a4003489186023b223b0c4390ec120265e8880917d921f6602880917b11d8608583630ec2071407284af22451d8603e8363060202f417b886901ca59a4279889f11221b6c3b0867100fa54e405e8ec900e22d0cb1f83da80e302f4256807122fa001c156887c912302f444888950fa64244003489fa1f6039244ac327000e164461d489190122ef405e869100e2509ca0b800690d302f417b80e506c644f48a480e52332112c434887393aa20244f3486981ca4664225843f088a214c434486fa31a30fa434c07d06c60c046c180bf188a20246084853895e13cc5d380d912b2249a312c5730c49180e30180bc909f124499b481f8a9231923ccc3630f31202685780bc88fb0e2423e48018dce46e2388c02d0e211ff61f48bb68cdf1a6433747fb823a23b23f9d5d101791fb62a78d6c8fbf43e405e462f80924fba315c845017901f6352807c8c4f4754313862b0c5e01d47f046a989521aa23c4c6d90f111076269841c83f702740fd47bf9f121c223c5c1dd2be51df62b78b528ee7341c74d811119f11c8605391948d47197c05e40e581ca4c5233dcb29162205f4597465f8d4a0d8c18082f71c3118860b58afe88b302a48ca417d817e1c82072c17d01ca02f43b9865f0d46116431095d10cf5116605e817d0cbe03943b986a3037e116434895d113de31cc5ed8071017e541c3388433114a31e222cc0e502fa1dcc32f86a3017a302c5088c89188a1e2c0a5817909de19c422c87bf086232a2351c0bd0d461df415387db0d221b44a0e90068fb72f74a5c8af68d4702f40df82f7095a0a9c35195d110a62f4c4e18671017e10cc4528bd48d472f7462289d3017e179c2198671114a2fea32fc773017a05f435182f70cbe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bb40998169054e2b920b4c6ed02660cd40a58de102d2075eac58175a69e1a1c9488ff1009a34bc9fb926a82d31bb40998335095e4b6c0a58de1141e256460b84f724fe267c0b4919520522bfa0b4cb07095e13dc21f8439160a0d2c57e40bd898a051c0eb8071017a2e0203fc169135e01fc4f9416980f601e45b040e590c6121c7e140c1a6220f8205ec0bd02ea0c04060817506023c8c0a5807113ae01c448e830105ca13dc2838169269e1a1c610838d017e03944528c1f085e308a0bac17525223b0c0c1c2f11e0105d6038807d02ea3c8c21a844b088e001c6148c23183e508c178869482eb05d4199814b00e20af44eb838503060ccc2e38ddd05760c2c5078e7d04d209bc12e8e91031a360c37e8113203e35121c2c0711d8a060e1789291185105d6199807d00e20cfc0ba8f230896111c0038c0d0db230a460f84ad05e223c20bac07d00e2275c19f814b00e24c5494881af1852508c17883851d2236ac83192ae828f05d40a38183178d10660a1956a830705d40a38c55083205d40a3818316051886191963525fd060e5c481830c41177e1a985de8c43277c1a981bd25be18840a88045007e4472310c1bd09664ab426b80f1070e4fc20c1cc570c42052c0c1867505f6042c6f08a0f280e351c03c8b4e8ceb1884761814b182a20dc16792271ba9060e0c1837705f60dc494f92df1212054401f9501169d060e0a581831c3e305441b82cf05b2375419f92df058236f44848df68cbf0aac00341838da212cc278814b06e6197c0c18c15174220dc3bb87810ce20b3c80688790d8e47fc8cf86f70d1e4ac40034183925612cc2868ddd0cea001c33d849d0d3a1b5426b818308f64bf435a8e468dab14340dd81070daa16ec3628ecd08ca3cca36ac10b08a919ee6ee810b0d8e482c338918d106e31a46a24675896616dc8ff86cb0ce21a2423288371c8e252c23d92a31bae197232fc10b0c5637745079407221a2d3a310c14b069e061c310462b85da2d3a310c32f28d237822e3cddd1fe23ab2267d15d20e910660ba814706db31540bec3bd18a5051e1b6961d15ca0db4b0e8b0906da58745858147182e267a0a3c4f102fa051c570816b15b610e42148ad908322b720a3cc1709e6052c25b8147087210bc267832f1bc225645079195021236246d6810f1d2d133e217843909e2188433d4147982e052c0a3832f099e01ec03c89631599051e2e3842915f2051c57f45c7800e2bf420c8b0082fb305c21f844510de214c0be8ad927d2222a0becc17087e1114429886f0866052c2e38959141e04240be8dad099e04346c4417d886610fc1978af9160205f457f45c79ba634540898d6086db07541b68af515ee2bcc2788c17133a171c2228af102d62bb47fd92f10ce2050c655887f231e109c57745c7982e267457984f115d601ec2e38af102d645bc576842915dd171e60b899d087e171c576436d83aa0db458445c790de214c856436d83aa0ef4583417586da075c0ba80bc8b1f04d497e417582ea13160388bbe88330e8c20c417582ea05ea20cc14b0c3a131424390750ed61db43ff8fdf0832104a262c6d1235e1c542658fcd10fd05d603e807102ea13142c780070b8e111c4eb45c780e2171c4f98c8b086a1bc464645c780e2171c21a89d68b8f01c4611807120be30822c7c0710882275a262c0710896275a0bac07d09e201c40ba84c5000e05ac61044c580fa05d40388b810b1e171c19c84c509163032262c071183e042c03d862b0ce213147d5462b829601c441b8c0c8b8f256c21c842900e2307c0a58071184601ec085861d0b8e4ba482b80e302a64714b2345c7830e59a427984b70a0e171c799835904b214dc2c0871703560a6a2e3cded231a35322c7c00702eb042c36884f1029601c421f8445086621bc429858d017e063c682878100f621e464681750de916360388c20899f3784262d18d1a8d0ef633c814b195621743b692c086db01c45df807100fa30a41b68c2a870b1dec4408c3486d73a7436a41658b2212a43488905081e0e8c0b287ef02220ef21a5c507076616441b58ed4857b01c460642a7866a070471041d780e230920eac1c1262905ee0388c2a817b01c457d40bbab3a351a03ecc2d00e302f403e836300e201ce0cd807280fb05ec03e858f01762dca03ec07106c6072405e807d098905ee0388bc7029607543898363017605ec19b80bd05ee01c403e83010cbe16346ed81cf06be3fc408580f901e63aec7558da9214e05440eb8d3f004e011402680531b023af404c838501d21d643ad87330f960af41a541d582f601c42e387f318ad05ee0ea80bb00e22b7c038817a83ab01c45e3814b03aa02f417b807106c6498c27d8b03241e12440a9815b257e4bf20eac0bb017a0bdc03e8363060219d20a4c2071ca502ee05d80bd095a0bdc0a4932d1c5a07541538f9b11f223f41ed42a7817605243f9932283ab02ec18484ce829301c405d80bd29720a9c58187f318ae24ac49683da81e7056c0c181b4817702ec0a487d7177a03cc2c78af8829302ec03887d7182902ee0a480bd00e202ec0ea8c1b01f62ef20eac07d06c601c445e81c9098a02f205dc363182a22f405d4149817a05240ea87d7183a387457c8bbd0b1f18ac40d8fdf09d602f417b807106c6493c3ef814b02a6163a3ebc33322aa16320eac0bd00e2) (ReplayFast.packedGroup 6 0x2994a1f807b0d1e351c43d8092882f26642228433082d0f8e1c3819d19d233ac7108a6b038628641f184450866105c2428a8114ee29ec0ab84ad27f512160ab84e2882f2aa45428ab3153e0e8ca1c43e3932a2664a2d89888177084c10382111daa02ec7294387a16a06760ce8387035a121420b83e2876b2a145408a772ba613341da4603943628b451485c706861b6417b95da882f121427b89430db6563c38685630c063ffc8ea867f038a04b420b91c08c0713dca9c8ed50b8e180c53f94b91579180e3018a810b2229da301d4b914dd171e5138a290b22287a242c4f7128628742e384f72b1e1a1c5438a8f090a2a422e3c36127763b422b4c1d11ca5105ea4a9020870f06741c38a6b0ad2286420b842f14e629840ab84f7125e05fc36c9405287e46d41a3898714ca1dac23b878500f61f149168a50882f13dc4978a7314c246d40038987082e29a22b4c3870ad116ce55e861d155d15a650c815714e62984271d05314dd0e96a158a75068e2a520efc33b03be07741d288b8899f0ab44c3447f9316039c5454387a81606721a5c17f08fd067650c834b14d629c40038a6714c2055c2f28ed7070e13b46748ced02fe4a4c23f886d1e864f4c0ce833f01c6133c2b484d509c61b947b595f90ace159476a8e531da6164c2c88c5a8ad31c9c3208a68899f46ec55743e18c220cc476b43878d3612dc897438589da420a1a5c34b14e2299c2768a73210621b450c940514c10d2e0038a710bca299a198ca4b05bf481409942bb9eb24e5a152c64d0a9248da137c07109de13c464841ff80f612ac3f79063099d05a60a8847b2919059e2328f68817b01c45a54017817a005c0b38b7302d22e220c1c33104dd05a60388b8102e604cc423878109e612bc43c8b7b0ce2502497f906724d64c1c0c6416780e22e040ab817303362ecc5be81330296211c3bb877b182e3d0c83189bf228e41d45d6842f1749005e0b380bd03060d2c5e38169002e07fc1528bcd25222ef41a382a6854b0cd45e641ffab162f3200bc169054a0aec19a8017182e3a5c33a945b1779005e0b482a50576106c19a8e97095e050c7d593eb0ad20e1c60b84f30a0e01c41bd8ec3067e058c94b8d470f1a3cb41e59499110e023404991910c124b4400b805d03fe08146d686cf25f215e473887190c6e51ba15dcc0728b62f6a152c3e1065e141c0a184f3095e305c7d593eb069a0964191866916be1b845e4837b08b2015cad5416985760a940b48bbc854b12dc19784f305be050c15242df982e05cc2788fab0ce22dec43688771e861dfc8a381951d2e043c4e042bb85760b7c4388bbc85bf055c0b98143182e05a47d589c30ce22dec43688771e861dfc903929517aa10a45e942bb82e613c415d819310c21ddc19f8f43201a451c07182590542185c8b58bca85770cbc376814309e63eac5af86710cd22dec4368f4329864a5a0b3c385017a060c1a58167057616cc62a42bb870a02f40c1834b02ce0aec629945b18290aee2e38c55069a0964a9b82bb18a6052c0ab82f1205640bc05b876d04fa1ef40f082de8b8f0cd41978cbb28b632021c2c0bd03060d2c0b381732bb2211cb30833f0f0221e45bd867118a612cca49832f2641059e1c285070296066c27984af0b8e16cc0b38de1141e0a9460d927f2c6250fc1a384ef0d1e0a9c6218f35225610e421483b082cf13cc2e383cd0b66305c197837313ca052c0ab8c1b287e0d1ca02847702ce3a7a2e3cc170296180c3108e970b8e19d60ab89e3183250fca02847702cf1dac3bb880702cd171e60b82f128b6171c4ea462182960f82301c335065e317ca2d8c1a870b052c0b995d9108e5984438877b0f0213cc2578c1720c621e45bd867128124bfc1c286031d6249ac1678f7105f63b0a301c14b07c230621c2c14b02ae0cbc9838c190d8a51ec1e49075181d0d2e5e780bd0306315c1a5838518c616ce19a826e870b305c1a5814b070a0f842d9947b18c60cd474b8c610b8f05cc256902b021e044c78a45b3ab2e0c2c256833519810f8625784f3054b0d34152438585e231821a5c14b02ae05ccaec8847067e1ddc3bd84f3095e305c7a19063054a51ec83a9207187610bc62742a5865e09643108de0830702f4038807d184a01c40c182a50696050c0a5878317c50d2e0b9819b00e230ac27b8fff2cf2250c0e28435000e307c2208c23184213bc7b094f903250a960c184b70a0e05cc0cd807109e21b445df8919123a5764423833f123e1ddc3c084f3227a09647a18879000e451c5bd86f701c619c42f2885f08da5024610813503120e6c3288395173a1c5c7bb82a4830701c45df838500e2052c0c18c29185613cc25784ad28b6508ca409597069630321c2c071177e5984614434b8ce20cfc97f953686173b0c153d2e31da109be948958b0f064d3c34382fb1fe23dc493541d780e2307a0b4d4052a41051e20b861d240e472c24388051106460205ec147017a05a45e38147017a05a45818147017a05a45c48335029609bc0eb8de084df1fc419a8c5718a63b0c1818e21066a3a5c137814b1bc23fc476191210d2224ac0de837513be24b460a83a504ba0a9c003886318662ed42d985451daa19343258ed71db2182431f8452854f0cd489084fb0bfe3144384868b08be2ddc301426f89f60cd40a5834f030e37848f8907882d3)) (q (ReplayFast.packedGroup 6 0xb43ca87970e92204c69c93931b5a1f6476c46259ca6153c6a38e97043a115c32b8ed900263b4cad8939310621e440e843a19ca63a5c3178ed30a1e196c22b83b30741077e102803d19da04aca758e7f03be3b541098e7100be0f4695e808f07a252d20efc5cd02560f4c41b8457089e506c02f86450cb210346d68e711db21f8cb2c8624829b143c06dce97007a3b5c09593651da6154ca758e7f029a0ecc1e980db1daa36b432687e325ca1e9c7a98e7110661eb402f9393056238dc76c829523b905360958ed708ae113c20686371b5a0534322823f106e196402f81de906f00f409593c281b73b5c76a85491d2e193402380a30242036c1358e7f0b9a20d473882971db219749c9856f08a620bc20692d8906b15c42cd88130f412026090904508ad201e02384570c8a0e5ca758e7e854f4e8473882a702220aca3f9c029021a1acc69c47f18e92030c3f2c00501011ae673f809b0d7236b409287d91db21b549cb46b98a9a00d47cb86b90ea11f2e1d987130aa61ff43cc87e50fae043c41f809b1b5a1f2c73f47df9db216b473f47db8fda087c3ca87970ea6204c7cb93931b5a3b6409287d98cae4b1a3ebc0352bd20e3a3e5c3d305223b5440f8ed88f8b08ac41987472726020469c8ed900aa1ef64f08dac8f3300d41f487fd1e9a032a3c0cd891d2e044c01a8e53043a07449e78795000a4e9a3b6c2911db11d6e04c8e6700b234ca39bc125011d01fe72981d10fda01fa399c62108ad1c6e9cb8ed88d6b362401a8e970012143c72986b50f2a1d4c7cb93531b591ad60e887ed040a081c76a8e710ab64202319ced70aa63a5c01a80090a1e113c31b8dad1f2e1d5439e8e6b0c663b6231bc04100b63f1c11f808e8c4304bc71044238aea08fc5ca41999b1200a474b81131ca608742ac819901950f8601481130012143c2a983e901961d443a687551e961d5c39e958d1cd63b5476c8659089a10342108dad00a6026407543bf8456044c9b58e7f00520edc2a69393010620d473887492b320a9e1448dac80ff081c76a93b71ce1004e2b291b280130efc6c4801300120a9c524400980263624004807f1492351c014810b0e35004e004844b07c2004c00484231b1214660948e208847004c153c00902160a9a009c0131b120efe00481b7825a3882009c73307c1002653580131306004c06e8d8900123a5c0878e211b5a146c28c805b07c211148a84013877e11141df86450026002474b807f0612108c6c49357007a3abc6d680d9040a097c0db8e7e877f004c4c780091d2e01fc18489930eb60efc3108e7f084636249ab82791b5a394c92e87a70f260f2c1e98ed30d6a3b52211c00900260a9e153807e877f01fc18482591cfe0a9c6c49357007a3abc13c8dad23fa0814729925d1da63ea40e842a784b202dc38d827d006a4d9476940138012004c22282a71d2e004c222800900fe02dc0878dad00b6096473f828304fa026c32b80411db2023c9cb820504621e9c738879d03f1004e74b800900fe0c241df83cb07a63b4c76a84231b124d5c01e8dad01b2004c04b825f1cfe093c3d387930f3a399c738863704f2394c35ac21f03a118de76a8e9704fe18dc71b82311d8608a451b442380123a5c1df83cb1da60f4c76a854d085e01d41d9807f061233b405b810f292a38846d6851900b6096473f828304fa026c1278567008238dc3d38f8d1d8620cc7b5822927261b842118ed8877f00241538451081a3a5c004807f016e043c6d6805b0e6e3b6412c8e7f04fa026c9cb80410f56023c3e6823f1daa192c78540099d2e351c00480dd1b12044c4c140099a8e1ccc6c48009088a351c3998d8900120ecc74b807f06121ad44c7899304b239fc3ad82791ca60874016876d1b5a0efc76981d1279e1e3c0028f531f291db669c93d524b91d6e76b85e5132e13dcae746b580120ecc74b81111b5a028c1df80d91da6011c72983a1843a316a004ce9700fe0c243ad8645001236b408882591cfe49747a987ad0566087410882270456394c7388ec31daa011c86d95e280131d6c74b843300ea01fc05180d90012003c02381091ca609649228359043a09fc37483a10d691d6e03f830908a210343ad82591cfe1db46d680a301b20114493476d80a6497404e95bc8eb73a5c03f8309022236b405183bf0e6e03647698ed9008e394c10e81d10f1e3d4c12c93d91cfd1cce6a38e9700fe044c014871b8612096473f809b049e3d640614717816e3b5c14283e907c51c4e1f486e587963b4a36ac7a70d733d2c1c843e199be0f8235ac98100f628ca33dc6b92b85188612c807e8b5b0a446d644cf932601ec54d410d8132043406143e39eae3b4a1c3cdad108639c20efced91ce2172c69a402b80563f4c86b9586833b0da438d87ce80ff06742678a6b0c4238840e08e97088a0f8c0d78ed1090a38840e08e97088a0f8c0838075035e077cb36863100fe16b432e85fb148101fe1c3807e87c736b44c38111021e0f8a33ac0950e69133e0ce8a6b099e18860df8e20899f3a5c71081c1000e133c53144e3aa922a52242ca632826298220bc61d14e50f8e6a382a7a23236220cec19d054e44f4535407f812601fc6a343878f320c1476142a7833a0e1c1f18a6b0896286420b82a7131229e40ab8445086629dc53d83a32352518ca1b42a788960d1c1538445130e) (q (ReplayFast.packedGroup 6 0x1d443ce8f5322b239fc1f383871db20e461488dad00a60a2c738821103ed0e1eadf93a1103e154c2a88e711daa3b4c76d8233009e51920ccced7021a351c74b800907ce0ffc769855303320e1c76a864d045656c471a958c870f158490941a79d2e47741bd8b80833300241ff8ed30aa604346a38e9707ce09ac73f85cd03323b5432687b52b190666086826b1cfe173400480d31d2e351c0a68ed9080606640d3820511bd069e0868e97130208f47618985034e0a646d682e926ed069e74b91dd06f6262a0ccc5750cb204342b08d4703b23a5c0048ced022238846d68421033210e40e381af034e17641f741999d2e04346a381111b5a15d432c85610b8208f403d8a9b055a0a641bd8a86829b0ffc769855307ce56fc41c883d1ee63d4c7a593a12b1a39c476a823327b609ac73f87e31f7236b2086cd4700120f9c086840503320ff4769410d80120f9c74b8ed71ca615546a3802d043a238c3cb873d2b7e3b643c78f531ee605346d680530fc6043473f414d9ca63a5c6a3821d005a238c3c78f73052e39c402a81f6821b0a2c0fb8e7080130e1c76a810d072201040a685671d2e4d94769854d07420ecc004886103e23b6410282310c9615bc2cd8e71105e0f8e7b981f880130e841d9810d07224d94769814d07c6362401a83871daa153474b80090a1e09b435c43a1821a18840a683910ace0e844308ed91d2e043402081f1046239c41c38ed50c9608ec10283e31b120024287844f081a108c9b5875b1cfe36b4b13828d23ba262a211c10d072201040a683e31b123a5c08791911b590e8608680090a1e1ccc0a6810d07220f8c6c4826d1cfe026c9b28ed3006a0e1c76a80090a1e191432b8ed9272e1ea43d587530f9a0e84785810b081a113a1f1c279025603721c3c14d072204349e882791b120f3c76980350012143c43483d302160e1a1dfc7510f2601fa1c8ce531d2e04340a680090a1e21ac6c4803307220ecc1e98ed50a9e1f6a1c8ce53001204340a6886b1b1200cc74b850f24623b4c03f86b50f2a1e44322865b0ea61ebc76a8f97043e36b40928e2105620d8c0e741e3805a4ea4388410d9a8e3a5c0f18d89022600a408683bf07660e4476a822b07c6351c74b810d03c636240148113077e0e4476a822b0766260c0898029029a0024287826d07421fcc73f874d1b5a026c7a987d90e350e461d98d89029a196c1e48e291da639fc04d80c30ea21d347a58f5326b614841c843bf9a8e3a5c0f18d89022600a40a6810d0ace3d5c76983871daa56c42a687c50ea20e844308ed90c960efa1d0c26d0186026c73f43879b120534004850f0cb638a42268e7f0136030c3a68f53272e3b647c78421040a08cc1c341e3821a1ce40a6410d9a8e0e8408683b302163a5c729821d005a078c6c487811da60f2476a854f0fda1f143ca87510fe1078e74b8e53043a00b40908dad1a721d143c881e30e223b520f1ce971ca6087431781d11da504361d08d471d2e394c016814d0012143c2118d8903c63b5408687ec83c70024287814d0742108c6c48d471d2e394c10e802d0ab6196c086936903a2078c2ab8ed31db647f47b69359001a22ba211c10b1a8e004c0908dad0846212476a442380a6004c7698e971ca6087432d8559089a09cc20681d11cfe1e3c04e93cc8743351c74b8e53029a002428783a11b12044c4c1842307661e0476983b307921892211c009131e139c0a685e10a1e2634251851508ae206c32d85ff0ff23ff476a8997076e1a4a1d0cd47029a002421183b31ca63a5c28783a10c4b3b5431b8710884705340048d470a1e0e843128ed4854f0f247ab414d854e05343108d4687c31964211414d854e042c0a68d891dae3a5c31983e107661e6476983c91daa08ac1f1c5190fe636b21f0c14d1b123b5c1f083e28c6736240148ed71d2e394c10e95e1021b1e543a9810d1b5a14660938e20854f0a9c6a38e97029a362476b80090a1e146414293651da61f2c31984568a330a9c6a3814d1b123b5c74b80090a1e260c522810f07d21c4c6d68ed308ae113c1e78fc6854f05346c48ed71d2e00a4089898f13060fa438b82831da60ecc1e48ed50c9a15241158083132639c4145865c829b0a9c28c82a7007a3a5c76b80090a1e037406c80a704fe077c0a642a79d2e3b5c6a382a72252011c73f81b70012143c06c8097014636b408880530fc61ea47a9875d0f5a03ac074840d0336114c32286a305690a9e0db8d471dae3a5c729821d11a61e5c40987950e9200b4004850f01ba09fc05380d900920a9c76c887d1daa1934ad88e0f1a721ef243fc2971b5921f632c8ddf08ae36b41d98d38854f351c10e88d30f221ebc3c78f730c920a9a43cc54f0ae2383c41788311ee61e440fe80011de921ce9cb80031de921ae7298e97007a143c09588691daa087c43994671cfe21ac76c86572382115c3088d2f10e30ecc43848738a1e04ac4348ed5043e09cc73f886b1db2195c22b83b3079621c662d8ed290d721a476a854f043e21ac1d983cb27263b4c418879124d921ae4348ed50c96087c2279231081a3b4c78594dd24d921a632d963690bf351c76995b110bd218632b91c090bf00bc2a68d39259a4e4a424ce531a8e014c74b821d1da656c49e745599ca63a5c2ad865b0c5e183c8e08ed30bae3b642ac8e7f1f624dc231bc54f043a) (ReplayFast.packedGroup 6 0x74c6d6800900e208147298b8104fe0f8c6a3935707ce0a4476c862f03e10f8e004807105721db20e9c00900e2081402c81d31ca608fc6a381111eca0ada0e9c00900e2155415887b10f5e1e4c3ce881726da07449c58d471da61f9c1f383ce81b708ecb1340d790863dfa05dc0a704d6035a041c6db25a1016e76b8e711d2e020c05d8ed50c9a084c0e983e300822cf406d8d890506148c6d6829100b63b641d987130ef9036e74b8ed50426020c0e980db07c73a5c1098ed70c9a00240388e53167a0a1443c82b107661ec4a0d879d1cce36b20e9ce9704263b5c326800900e215c46a383e3167a0ae476c81d31b120a0c089935f0b59074e1098b3d00aa3b5c32688eb0a9215c40e9804704d6519473f87091db617343d08b71105a48da1f1ced71d2e193435140bb9ce2020c74b8ed707c6351c05d80070c920f8476c40bb87c6351c74b80bb167a0a141e9812b0c5e3abc76983e707210f8e04180091d2e02ec76b80710c660ae476c838b07660f2476986b91b12044c1f1874b0ff91ae603880bb05723b641c583c91da600bc2a983b300aa2cf41358e7f0b9a19ec35acdad0842048422983e7071e4e1c3ee467b82224dda319ced71d2e002405d8b3d00e2394c13f88d30f1e1e447b987af27423b64148939b1b59100e76c82b98c920e22041c6451d2e19ec76a865d0ae2084c04182b901b6362459e828305223a3c6d640db8116036a15cce97042600240388b3d04fe0a446d680979ece399a041ce970cf63b541098ed70a9215c43228d470d46025c085844908863d5c76995b10105025e322867b1daa15c474b82130d46351c02a800900e2025c6c4811305721ec43ce9048812f3a5c76a82131dae15242b88645012e0ecc21d859b2252204c3198e7e812f011c74b8ed504263b5c2a48571012e36b48f4880904d60f9c20140978426025c40346a39a8e3b5c2a48e97001201c4729802d0e222cf47da8797050a04444098dad0b3625ecad8467b9d2e0024038867b0d46351c32c8e97167a191400480711db20f4ca378dad00b6506c02082848d4719141c486591db119ee05d8e96810700bc04146379ece20aa1f1c05507c514fe26a919c8717158442b428d8a7e0e2c810828c8c6717343d045998ae2153c2cc92ef26d11896147833a8c4315c42cc40cb846208bc06545598c8201d40ee828f2435155e3408fca891b07642ab44258a1a3122211d13b0375032e9f0837a818f031c00180ca80c704240318f7887c700a404043d18222044c6ab406380c604221dfc48d0d850e267b393a0863f15ec360867a8577017c01e812b07a107c60f88839107a3dcc3c981d111c639bc0009382851b0e2421241f18aaa56fa0d3c3b3073d04362f58f4f1f3903262e68f86812f0f9c1ff879b1da5023e1d98f4b0ffa0f24769407fa76e351a01dc03b250a4da201dc0331f39002601d807f0ace04340208009080a36241fe8ed3006a3a5c1f380971db2195c2e883e11daa15340d38e7f013603243eb875107661e740478e711cce36b40929190811f01040ec805f046216040478295085a0fba0d3c10d00fe025c76c83e11daa00ec2b38041001210146c483fd1da600d474b826d052207c46d682311f2e39947384097807601fc2b3810d008200242028d8907fa3b4c01a840107e63a5c1f38ced040e39fc2eb8e5104da3b540f8864b040a08ec0d3831f04ce0a3404b8dad021e2102103c09b0576032203fc03b001210146c483fd1da6043474b83bf00fe3b6401d8009080a36241fe8ed3006a3a5c1f38f97019236b404d83e280ff00ec00484051ca636241fe8ed3006a043474b83e700fe1e3c3ca8f730ea63e5c0648dad000a026c73f82891ce2081c9c143e3852239fa0fcc7fb1b5900ee76b84231daa152474b864d0076043400483e7011636240fc8ed907c639c41098571011a39fc1488dad0a47043c9af41f99dae0024086803b0846022c6c485231d2e3b541f3881f107220fc7b987530ab239c410981f88ab3010400483e700be08c402d808f1b5a042c04c80c68a47043474b87cb0dc9022e76b8ed507ce148c04545578ad62dda291c5491d2e19341f383e31ce2084c2b8808d1cfe09ac273823b1679139e135828f034d0f8e02f82312795022e76b8ed51d2e3b640458e710426207c1f18838811704ac020805f0462022a211c03b2b3a043202dc05b0e6d0f861e983e0880739fc046c5cd249a1e8201dced71d2e394c00483e7007636240468e7108063b54326821f1e8e172c2e68ed9051639fa046c0331d2e155400483e7040e238c3c787950f2e3d4c3a9873d22b20232201d3b7021902367cb95bf0fbd00ee76b8e971ca61554086800907ce00f41ff812b1da600ec1c88ed50c9a087c47188e50f1e1e5c1d98f730e7a207c2f58ed90b9a39fc1488dad1cce39c402f808c8723394c01d8ed71d2e15540cc8e71040e238c3c787971ee63d4c39e95bf1db20e4473f93b3000a4e221c8c291271a36b20ccc05f047220da086c199021a351c1c88e9687430a541f7439180120f9c1fe84051da63624017811301961d443a6879d1e963d4cac68ed5074239c402a821127423b641c88e7f26b6148c0fe43a1880a36241fe8ed307ce15ec1198dc507660e3c290935b263e39fa0ccc10d1a8e3a5c76b81991b1200a400483e70226032c3aa873d0e9a)))) (q (q (ReplayFast.packedGroup 6 0x3ac15b91250c3a315a0fcce711d2e351c088820500523b5412387391b12035c27f8e2907fa56c204fcdad1a8e3a5c08882051ce200a417d8243243a09241bd85a7069a035c2eb826d04ce007c04f8b8a81af002403880d71cfd07c6149837c83cf123c38f408ba78200642bd8fbf0ab6170425c81db0ba24e1404541df880a115a0dbc58103b619041d0409f813e3f846e641b38c820a641f741998c8201d40ee862483230d541bd864100ea502c2ad833b1e4a4c9c02b854100421bfa0a6c5d103b2159c1f7413d827a0b0208ec04103e5037e25986810d85036e0ad81b281770efc2c3409f8cfe1efa047c5632b9501fe3028fe4808f3f848ab40298052011c1458ed70052011c03f8e971db219240038ed71d2e3b64324800900e2197414493b71b5a351c08882b50f621ebc3ce8817070e0f9c89482a72c51022e83095c280ff011c014828b1dae3a5c76c8649000e3b5c74b8ed90c9201fc1028e53001201c4014865d0472351c7cc88d280ff394c76b8e97008e00a41458ed90c9201fc59e8285016e022c5b680091d2e2cf42aa828b1db2172c324807105621edc12c87b116ba1e4c2f381e7032d022e76b8e970aaa0a2c76c8649001201c4045407f80fe394a045c65d051218bc0cc8dad1da6351c0888b2c80ff023c74b40479dae00a473f80470c8a01fc74b864d0c923b5476c83e104660e2c14b8d4707660f246d68ed30fc6154c01786d480ff011c00480711dae00a47298e9704fe19343248b811daa3b640508b3d043a01fa023c029008e022c102809f046208bc6a3837b0c660a4c6d6409f811608140238ed71cfe002403880291ca6155474b80a3013e3b62050c2370141028e15887b10f5a1e4c7a98872813f027c11a80a1852a0dea04fc2051a8e18cc43f40978f621e4c9b8408b800e3a5c04b80471cfe00240388ed70052027c14180a1052e36b43f18f530f5a0ac415a81111a8e196404540a185063a5c32e80bb03323b0c1bd8d470526089c3198dac813f3a5c76b85cd001201c47a48ed30aa6027c14b8dad0fc61cbc3d58f531b121cf43d685eb056a0f9c08580dc813f3d247698ed70cba4f6c3978d88812f00a47298e9704fe2cf4047c21d043e028a023c029008e081404782330462351c3198dad052e0024038865d184d011e73f800900e23b5c014808f1d2e2e041418047052e36b43f18f530f5a0ac415a81111a8e0f84045c08b03bd011e047800900e22e0414180471d2e39fc76b8ce919d600a476c80971d8651943848edb0176325c64e84eb0dde585c08582b50f5a3d4c9cb80a1013e203440c8b7881773b641418e971dae33b432e857b0ac20aec6a393c1063e053429d9144812f00240388e970052025c5b38229044e028e03f8ed4812f3b640238e971dae00a432e81991a8e089c0a68397036e06446d6408f801201c413f8b8080b71994a23402980b608140048ed71ce201c40148e97011e028c6c480bb1daa193404b8dad01be036c0f840bb9d2e362410280bb1b5a037c11e962681bf3b5c74b8d89001201c472995e105221e4476c87af0c920ac205dc00900e2081446640a39d2e00240388e711dae08140518ed50c9a037c6d681f90176047414884031a8d07e676a8e71040a394c123811d007a21e40e9c3b32321037e0048071012d028e0538e971dae081405186491db20a446d680df047a139a06fce970c5e3b4c00480711ca607443c887af1c420abc09681111a8e37bc1c840a39d2e08140e98dad07c6351c1209626811f3a5c00480711dae016c1028e7f0b9a023c6c4809b26b64dcc9b08f531ca6044c3d68d47056208fc2ce408f9cfe3a5c00480711ce23b5c02d820501463b542b885490c9a023c04b808d1a8e465c6d640a3814609fc7388e97005200240388ed700b6081411f823d1a8e0dec31982b91b5a0a6476c40a39d2e00240388e711dae016c10280a31daa1934047809703f2351a051ce7f1d2e39c476b805b01be19143248ed90c5e3b4c1e88dad01460484210917525e50f4673f82050c66210c6a3878f047e15a206fc5cd001201c410282b103a61ec43d687af1b5a1e4c3ce8f53102e1fec05182531a8e001446981fd1ca61f9c02383e701bd00a67388ed700b608140148ed50ae23a5c326800900e24e920f8c5231b5a00240388d4707121db2047ced71d2e193400480710c6d00a600480711dae016c102808f0b763a5c0f886491db215646c48b81050a0a0c11f82911a8e36b41e88029055e1ebc3a78d5f07ce1c5a2acced71d2e07c43248ed900b6023c2dd85b10b4e16dc10285ad047e351c2ac86331b5a048491a4559817644a42ee842d0ab2190a319ce97001201c476b8e7f0b9a19ea0f8ce9700b6023c2d885b7001201c4738820512ae25540f88b81050a0a0c11f823d1a8e0e2476c85dd23a241842ab408f801201c402d82051d2e18cc6c48b81050a08fc6a38113011e1ec4157408f801201c474b8e711dae18cc6c4805b040a2e04142823f1a8e0ae476c8575047a023c32c8f3a8c673a5c00480711ce23b5c02d820503e219143248ed90aea18bc76985530b5a08fc11e8d471e76015401783b30d6a00bc0888e151a7116b63178ed31d2e0024038805b040a394c0e887910f5e0abc710810b039d07c673881f1047e351c02a8e97001201c41028f65056107c676b8e711d2e) (ReplayFast.packedGroup 6 0x51640d584451d81011e0388a40805f0bdc0388ac71456055ca19402980e229ba009c07114e100260098d4700523a5c004810b022604446c480cb1b5900260238e970026351c0048071005e022c73882971db2025c76a822b0c962d9a04bc02f008e022c71d8e708117004c0238d471d2e0844017800900e214644d7402f808e3a5c0098d47001201c40148dad00a6025c0178ed504562d9c3258ed90ba20a2c2c0808b0ace25840db8d890c8610341c3402f808e00a42ad80970af617047df8ced1b5a3a5c6a3802f044e0ae2017c0471d2e351c0048071005200bc050874912c21ecc7c28d88812f351c6d680531d2e00240388e710422025c0518ed4812f351c74b8e710422011c6d680290546027a023ce970026351c0148047012e042c0898d890197388420281cb020e114a04bc0471d2e004c0048071012e0a5c76c80cb1daa192c28c89f68197011c04b8289012e08cc02380290026002403895f5024208e204bc2051d2e351c7388055012e3b542b8800900e207f204bcd471ce201540148f7d008e081474b8013001201c406580971db1032e2e8857508420a4432182990366053444d81212be9011e0238ed51d2e351c6d6811100a60814009800900e200a40658ed90c96217c2b78c97056e0ff43d887ad0f263d4c3ab8811057639fc2e7809d04ae188c81d80e88197032c6a38dad0516160401485d11d2e044402982050116159c075840d036e190a065c0471daa3a5c6a38dad0222014c102800900e239c4051c57103f9011e6d682051a8e011c04f8233014300a404585d70ab6028420282730c1d0286729802d1d2e0444029800900e2362404c8f85070e1ec43d7840d0e8e1d3c01793af0189027e74b8dad1db2351c0888053001201c473880978ae607f2023cd471b5a08140238e7104660a2c045ce531d2e044400480711cfe4ddc1578521012d011e6d68e970aea00a42e8855b1a8e044402982050026002403882490b7a022c0ee809f0c1a3eec27e804700ea10b444e409f801201c4014827304da07f41578d891ca6147cab287b081173a5c10280d68027351c0148e970116004c115865b1da9004e009808b0c8a3a5c04f8d47001201c401480a11b5a0a5c76c80cb0216044c6c4840512c2037432d8e5304e63b542a780a31cfd032e0f882971db219140938289001226cc2758ef910361fe47ef8e97005239fc9b58d89032a10144b080dd09962eac4d840a18026022c3228e971a8e0024038802902220a9c76c80a1056e1ec43c981911daa217c1c8826d1e91004e04586451d2e351c00480710052081400980cb1db2077c08581131b1210144bd80dd0cb63b4c13982791daa153473f80a31ca5077e04f8013011619146a381f905263b52065c013052e027a009c2050116191474b809f1a8e002403880291b5a04440ef8ed501963b6442f83fd056e1ec43c9874703de394c01687ed1a7236241d9801283df0ff41178f5707020dec2248353038d032e6d68e970222032c0efc205005219541438ed881173a5c04f8d47001200a40458ed504560e240f780e3052e07c476c864b16da0e5c4da81131b1225840ef897b10e2394a1cbc1bd15a2055c253914083df0e2474b8d4701163b54115809f001201c40148dad022207bc76c864b10be0adc3d8879301420ff415dc397005107be74b811100a608ac00480710b020a2c14a8e7f013a0aec74b800900e200a44b0814d1b1210340f743898052027c1c48e971a8e022c76a83a10216044c6c4840512f6077c25891c687433a5c14b8ed90c960a4e74b822b001201c414982b706f61ec4117879307210e2674b8d4701163b541158dad07123b6442f8e97022208ac00480710c960adc3d8879300520ff405083979c520e463888e5287133a5c6a38dad0222022c065809e870f02640f7c1ef1f0903ae74b800900e239fc04e80eb0eae3dfa065ce971daa08ac004807101960aee7298fb70e21022e74b809f1a8e33b4014857b0ab6022c10282270b7e0ae618f8ec28117027c0458d4683f307e404f408b8af6022c6d6951703f308dc149837a8117022c76c80290ab615ec74b800900e2044414381f90b810a1e11b837b050e028674b800900e24e0473f408b80520284045409f813e19147388d47001201c474b821105720e2476c42b9813e0a9e32b80288323196c014409f813e39c46a382a703223b642b98e97042201540048071005207f408581131b1208e62028238832339c404f82a71a8e3a5c0c88ed50ae2084402a800900e200a40fe810b02264e746c441fd9f0207f20c8c19100510a9e6a38e97042200240388dad02220ae476a82a71db23e049d042b99d2e351c0888211001201c47c08e66854f00a46d68e971a8e0a8e7c7824982220844004807103f33854017409f8052027c1028e711a8e07e476a82470e720922133c33f0615092674b8d89022600240388f81105507e674b802903223b649d08f730f5a00240388e9703f208140148239080a362408982ae8473114c083910e83f3081408582ae8323174421085750322190a017c3b3079234e40178ed2813f36b40fc8e711d2e351c08880291efa081402a800900e2027c11c85750b7a0ecc1e48ed3005e386a11ccdad1ce23a5c0888055001201c40148ed9053e0a8c9d093e3067e0d543cf8f731b121d743d6809901d2)) (q (ReplayFast.packedGroup 6 0x291c0b08a4286630cc43088ecb05e228fa1ebc08b262a41ac0e0806107ae0fae1978a44872f4c5483581c114562b1c1cb832f02650f5e5548aa71442214453c43b5838246d451441918c220cc46c640d780c2299a045c08b0a1e035a045c08b0051032ea048fab071a050c3ba408b8322022c614808b00c2143c06580a3002e2a52108c0611841032e045850f002e5544549408b8052022c03080cb05ee0842065c6290025022e1d38061019601c419e8a6f00e2042c18095750026387c0e2851b011629ca1d3c6ed0c51032e0388abd15822a8c55f84ad09da032c52d439ba1da0e9caab406188820182170c0291521098e5588071192907c659080711455069604d95ea832746a481291a281834eb49de406189ea018425b851d01820dcc983843f087210a403a86f90a1e064c00b8986832713d403084b70a3a03041b99307087e10e421480750df2143c00b84f500c212dc28e80c106e64c1c21f8439085201d437c81c1000e29a49548a41065e29cc50c8a6101ce0ae40d240f5a7fa3032060c061018213d425b851d038a44449fe83388183053453180f509ea018425b851d038a10a421c90bf264a121406040f58a1e005c85f8a6314e607c453840c1930e29cca50826314d1018621480c113c6030407a82e120aa018427a8439262a41ac1b9839b09e20254392872724be1a7c30b8b5f02862c1c0b981930eee1decaab906320ea328a1cdc07508720ed44bb814327d60e6c19d43b5994e32cc62e8b36818303d4170905500c201d427a84390a0e4c54257843f06ee41ac1b983b507ae02542a587250e4e1a8434f876516be283c8c683eb0096016c23d80c109c90fae12593cb0416266cb3089ac87af4c541b9906b095a415421c8a0113f626ac28083a302ae02544e8872502960bc4817868f20721dac25d880a876b0ed407a931506e641ac1bb843f095e0b8482a806100ea13d421c8507012a152c39287270d421a7c3b28b5f12b2283c8c683d7065e56a427283f10182511ca4893cb04160ef44468b4087af11d412593cb1c850ed607a931506e641ac1bb843f095e0b8403a84f508720ed4652896b196201ec2c8833b0a56157c5af8bf9231a0bc46a143b581ea4c541b9906b095a0b8482a84f50a0e025439287270d3e185ca528b5f02862564099832f2b5213941eb910916110b860a6806194de03d403082278dda0cd40994061887e03d41138061130e29a482a8a1902c30e8c28084ad02ae039c8d491a313721a9c244406181ea10fc11384ad08720184170899313224a844cc859107461a4430e840f0da2463c8d788150fde2214261908702c21cea170c1d505c22ab45598691076a218a170c2e1144e46a41788a5a85c316448b791a31459089e256843915362a744c68a99044e2a7c82a8a1f262a0dcc04a8a550e4a1c9c17886790d1e185c8c586ae844f1a448c78881102a24a452a40f58852216407a8075044e0b84038891907b50b8607a814d8a1e005a07aca6310b212bc03a843f044e13d421c814d1326265444783eb1322164417b83a301ea103c1ed8998829b10fc11380290872299425784f505ee053436d8f3f1f6601d44628154829b10e453286ed21b20bdc0a6847922de0b8223cc2f7155a11e45594227844e0ce21aec91902a9089e11384f506ba071428e848f10410d7611391cf06ba0a449808800844f10a41138c2d087e089c28784e3002e2a42271c4390a1e005c543898b151645bc547439989c62a3a113c429087e10e411382e0832b01c40a690af03290b860388a9f158a26645598ac1218e0bdcb2987f4844f10e4038843f00c200a434884af00e213d421c82f7000e089c1f583991321089e17b84ad00e2218c1568a550cf20b82030cabf15862b1c54e899722de2ac202ec05d00c23cd2081c1f10366089c081402b833600aa25ac1b714f1068e0388a210346288a22bc029185110160388a6088072c640388a1e87d727cc038898c87c70ae450c43e182fe533a1e8d4d91e010efe5608a2728b629fa1dac2f114ad0e961788a5e874316441788a54872f516c54143918a5246921c4cd191c1a08946fa438781365a021c2c6d92a7d06960bf878903490aee1de8ae885730d1c53042b7895223c2153d2df21fd0a8e3b191b4852750c40db42878bca13b403884ad14a219e4a17843525ae21b4534868f09061ffca6a91e684f30d7c07c911d262e0344797424980e2299211cc07114a1045e156811729b5089e08b87d0842301c4156836f0fa2045c53341fd954a4a4c540402b80e2294450c88b5116200aa0fcc071118e230c52d802b144d07c621486d100e2040c4c38a5114d21f3c3e982e90c3a403483187150872121c84a8a6483bf10d403881a314d1040e03889870206294208bc5e51ffa045c0ef41ef87b22e6c1f541df8ff23ff4349402b868a00aa0dbc5e5070900ae01584c1096906ce0388a66832b2a1453b8a7b0d221a520c8c07114e60bdc03890af14c105360388ac1215e29fa090c071133242bc4c440eb80e20d8c30183a51faa0ed206ec2f70b2201ec8af40a38d22005c52980a31511035e00b8a6281971b44348943b211d028e33c892909da499a050c071130d027e038897f130a0d149ba409780e229ca045c6d12ba60cfc17b8187095a01c42838a51086609649808679065a428c37486170542) (q (ReplayFast.packedGroup 6 0x5b2081c00f14d503763188355061e035e318910706aa48a419d84d503cd032e46c88e8803b01ec40a87ef20c60072030cb5902c641ec355402b914e26f403d881d0fde418c354401d8d52254a007c01d00563c9400e8c17003a089c015801d001e01842839315095e13cc1b980950e4a1c9c24c869f16be45844ac84510bb6139409b92fd214e119c7b7868c803b00ac06582f3003a01c403080d7262a06fc1e88bbf0b1a13bc6148071095a052c81c8afa81af216400e80cb005612bc04a88a11e7e01c41ae40cb803a00ac00780610672032c5c9832700e20f4418084f3088e316406b8c2904de0374081948900e22f8c25688be820701c45ef9661192103760388c9d2cc22f8206bc071163e0aec0f840cb803a01c44eb80d701960374030801d04de05aa06ec17b0039035e003800f80560254883913d01ae032c00e8071005602540308507001e0c041e884af09e611142258459191e27e44379092801f00740388b810056025403093fd0896003c19c40d781960074038802b012a018428386a5095e13cc222844b08b221bc0eb830107a201c484989d68197032c00e408b89da07ba00ec01d182e022c06b82f30055035e531801d011613dc22380d7005654e4180802f000e29944798a6e81af112c00e408b80c200ac00e8339244629c4533800702b2298c17b8286803b00ac045801d1e4a29ba00ec02b0116035c00e8a6f038a3ffa00ed11114dd003e27b85ff0e0e189c00e800f03b2077406c828081af00ac045833917260b82045c08b044e00ac045905500c2035c06e8a67012a29c450c8a51000e298427686d702fe50bc436916106aa29a439386171269037601590b50115035e045832f1481022e4c38a6300c200ac04583370672040c06b82f7000e0ab41b787d30fde418c08b8a69085e03745324117855a0dbc3e78a190a0a43b206bc08b067200ac1af80d700ea22cc994410394c613dc5339149088a10cc28382f714d20f6453480950cc6127424785ff0e0e19c403a86a51ff218c419f95910cba15748a585c304ba116430982812a6607841198143053e038c52882e30f761ffc87691530805022e1d3898700560184081819101160d6c0a38f1b0c2e045c5478a53143a2a4c23f8a8b285e1cfc961411786b63c6c30b814705ee064c00382ad022e0dbc131839b0f9d064e5158117144d06460d98a8882b32e4c537409f9afa027c752414786b64c62090c209145d040e911802a81d738941f48e2e81af0d7c320908c811713cc0ac402b829a29cc2878017262a00ac04581c3130d00ae98a8121011641ac085810300c200ac06b80eb036e17944368147280a21bc4298191065e29820c8c61103223a940898d4a81d7022c1b9810b020603ac0308a97144201ec4378d49068e0fac53c40d78056022c1b983770216040c07580611536289c267815714b621bc525832f032a29fa015c12101160dcc1bb810b020600ac25b806101ae051c0ab819310de10cc54c8a5700f6291c1978a7b032b0d1c9e9830d1a821e1c1668b828327055c27686d10a06039ca6784c702fe0654255819307461a3c8b1419594ee0cbc521414781d62862081c14d085e04843688103088a111c0a389910526264a0a3c1210da2040c276808b01d6051c0db86f110da288ca028a7b065e291a0a3c445011603ac0a3832f1495051e5138aad07c229fa090c08b20d629c2081c14d011611140308aa3088e263c8358103085e2a82081c06101162a9c0758a2101ce0a8c0a391c514f21304436832f05be420a075c1d50115032e038821081170534539808b005603ac21a84b71e4613dc89f844700c2032c5448a1d150e0e6454584ab23b2200c8319131223e0b9494840cb8056032c075ca7314c6022c22580d714e2077c003408b94e6298c015808b019713dc37684b700c20e9c19b9673269e1a1c3c19291009a050c01082e520e21b0c34e8699090a3c148f28cd4814718e4682409f87d23a82045ca7314c6022c003810314e1022e4c380d700c21114017886f10a610cc5388a6914ca13b41ec84ab00f634ec68280cb021e19c48a9873f1fa500be1748a5080570534045802b132a2b1452e9315089610d40df85b3145200bc60b8a90805f0ba41a2819c805700ac113802b0116018460b898f13322614900899709da1a447e990b9125100ae045806103fa027c01586ed088e44f421a802f152a0e9431480ea805f44f40308691005e2a2450e8a87151e2a2c0ab8950805f1bb417b8629032900ae030808b03fa027c01784af09e610d422584470056311452f8ac1153e0e945dd402b80c2143c05181f90056068a04fc98f12fe26644c58985068a1a4404f82eb132e13dc090900706d21b8426684bf09921f4487487f90ce250249f3870683fb022c4988986805f00bc549408b8a1e005c045931520d60704030833115862b145528a290da213b4526832f15020ed40bf8785299e3ff4557843303fa2af2198c08b262a41ac1bb81c100c20e5c1eb8331065e13b4279834b07e211d42198c59077e1fdc2f28ee907423b2a23ac4ed08ea214436b817f299e2aca23aca7b02c229da1f8ca17143628b417884ad0d22364a1a5c445085e0efc1f8847509da0e945428ab319ca0d2a23ac851222629ea1f8ca23222628b2198c06101164c54835837703820cc42228433142a) (ReplayFast.packedGroup 6 0x964194439d869a06da1cbd03b18c50dbe0378ae4851b14b4146436980de2c221aed0c517990d5e0378b06869701bc1dd434980de2be218ed0a505090aee2898595226d07f62c9867913d906c61558c851d2d063e9998e1681eb2f3c9458c6281731a74725406f80de02e4186818f0a1e01c407a406f8576063c03780710172052c5bc932d103a246448e89d7181a06c461588c90ce259040fe42bb8a1e01bc05c81cf05760c34a6942bb831e052c037807101722de4996881b000e275c6068b81057630ac37083330d0e4d3c7ed838d22f2308215dcb79103a052c03888c910ea19c40fecc211e523fec1c681ff183d063e05c84c48307045c15341759a3e384c0898d68817302e404a8175030e56e4485818301720d5c371809502ea061c07d925b1719060e05c8175012a061c92d8b7282eb02e41ab86e32b720da405c8095220e02e4adc800706962de440d8ffd177a2f349498bc282e32de45de8bcd091605c45e6416d891e1a7c36940b982da02e48aa8b79103a418c0ba814b102a05b405c8183171a4b0433884fb20f105d60b680b922aa2dca0b6c0b900de13ac5bc881b103a2054831816d02964cb44ea8b7f066a01f460c82f1258217e433894531ff612c4608965d071a45e20b6c0b902da05d420d92d317962ef4275900f16e60cfc8b8417596e623e419a90ee82db02e40378b73066a05b402b90fc82db27040039241167d02e60378b79103a418c1a980b9030e05b40ba814b031e0aec4f29127171e0cbc92282592a3a1ba45aa8feb003600347ae839c831f2de40b680b9030e0d4c40c8b8f065e096463180071fd63c2407181072b4631320bacbcd02db02e45bc881d20c6206c7fe8fdf00de13ac0b68175029603ec882818f0dee02dc2f08965136e449c5c88b8d074a2cf20bac16d017205d45e781fd0c8a061c184835316f220943b38819201a066c2758071179621548b583490c2e1f243d68b73065e491412c84d50dd246c415086d301c612c45e0876f0562554a0fecb7910363ff41d283530966061c2868b3f16e60cbc9228259036e13547f591b127e211b400a800d02b63dc435e936f063905b605c818706a62de440d8fdf00de143c0b6814b1192063c33881fd06ba459c784891486bb041caf841fd89aa13e492d911a82db02e45bc816d103106de197837a82db061c1a9800716e60cbc12c8feb1e12038c083835c81733f245bc881d20c6206c7fe8fdf09d605b40db80b902964cb48938369259e0e945a440b982da06dc25381fd07420efc5de814502861b443228b7910363ff47ef8819201a1f0c25384eb02f247bc6a79059017219c4841855106de45ac2e585eb10723d4c3a093b30cc10dbe0378bf106de122c79e436f89d62fc4215848b09f22fdc5f4861f08e107f60db84a7177a0e9c0c941b7872e05d603789c082db0dbc0b6814b265a2324b20867106d20d4c037850f0966304427c8ffb25fa07f4784416d86de2de440d8ffd103a129c0db8bdd02ea47bc82c8c0902da2fd20dbc3b5000e2de440d8ffd036e2ef45e1848b02e10ed625383b5077f064c5de43b586de0e9e5bc881b1ffa129c5de91ef20b24b845e1436f80de0dbc5bc881d20c61fbc40d8ffd094e270c4e6819320b24a4c33889c70832122c27c89ce82db13e483187ef0ce23fec0b68bec84bf097c7f542578b9a3d1412b43a585f6575c8ff43a187424cb407d8c8687432de440d8ffd094e13ac5ee91ef032641645fa81430ce213e4245847108562fb41c6908b17f50e5e037836fa65a27520bacb7910363ff42538bdd181647bc0c9905925c22fd203ec1750f0501be1b7806f0a1e01c403e830d01eb4cb49278153241e303203ec36f00de01f4038932d01e90dbe03784c4869756e45e6834b09162ef21a5cb7906ae1b8c0b8c81d20c61fbc40d8fdf17962ef45e089bd174213e45ac407d8696143c0388397265a303403e830d190501f61a58397265a01c46068919123a01f40d8817080fb0d2c0b8807106de01f461586d1086e308c2218c2112ce2e0430b8259073703e41ac82a0872f0d2c262436f80e213149968c0c869705c40de800b2c160d2a0b8c06f00e201f400384c5265a05c46068f8b185505c65bc881b1ffa3f7c2758071108e1b440db84cb18424d1c2168c2280df06f4275835325da4ab41bf815302e20b945bc8511103601bc7ef904722390da69968c1901f6306a1aecbcf2b462f121a5d2ad02e22de440d8fdf09d60d2c862884718350d2e47e80f0866f45ac906861b0c3219dc339882883df034c0f740f1837a0d4c97680f125590cc61068598863f08dc18f4327801e3b52187c00f1d8500be038802e861b55d41e842f389b21072171c00f0701037e34c80de85c31a642ab42df892e332a15dc54308f90a4e36e866e850f003cac742658a121942101c20321e1098e10992b8844f003c74b4211920647ca0fec10708a907e6083807523ad07c6375826483df480c142419d868a06720f3d03b1835076ea2d8c528323064461240cb83b6032a0f0ca2d00e22c8a0efc0471701075e80a93b50d09068e58e8071144906763e784811e86403426084bf280506560e78e1283273f6498d419180e229aa0bdc4e915ad03c626b849101e105b603d86a882d708041234163995a25b20acc0710205051e70f8e13120208a471541178962))))) (q (q (q (ReplayFast.packedGroup 6 0x5c6996806f183253fc57c4105800e13ec53081b114de29ac0828efd14ca206440e84b1201a20540b88a192b7229cc36c917b24220d4c1918a6882e3502c0b8433b860e0bd2191c671251e4bf2183c33504be0c0a17ac11500c60bd400e830705f60db402b417982f23202183c01d169d0bd60318115145e0b3617d8057057f29844338a708363129c2568ab6822b045419a81b104bf12cc27d8687269e1e0c89088a104bd0a3619a86ed2ce612cc27d8687269e1e0c890825f8e161c2497e8021009a3c1426d860923fa04d405c41fd80de005a0b8c30714e504560b881fd022a05320fec1710362018c08a81d5001e40241ba8a6114e607f4768420f9432516c53941fd868e28620d8c2050605062ea3086f28307197c4c3417997ae0ef463f417182f2060c7928171002d060e0b88179002e05e40b88063012a441c0c18a09036232e20c1c095220e0b940c1818b036232da0c5c095220e062c172819303622ff20c9c6791132001a0c5c1b118f9060e4f589cb140a07f4503417994d605c6031801d05ca05c41b8837702f229844c38a71040a13a436b88b7116629cc2538079242a05ec2fc8d1f143219c40a18183012505e6792809522c2441c392868f003a29845378a710dae589417a417182e20074530898714e2294436b84e9040a0b94253807902f617e4338814305ba12cc2378f711ca505c608a801d05ca29c400e817114de4a9c9448a5082e300745304115840a03d6792830281cf37246e9821f1bd1035e1c481791a2e08ac6fe4063869a018c06b86e10325035e1a68063065e194a035c0d102a21022031c06300d60d34197825925f624bc1464063851a0cbc1a6825906464bec035850702e20f3425b81c101ae045403184290866039a031c10901ea018a08ac2a1053616049e595c301eb005490440e781ae13cc07a8f7101ce11a2071c3fd0e59035e0c5801b04bd01ae06b806b03ce005a06bca6b00d701ac1a7818702e20cbc0378259255a3fac0068f09290e038c05b8a71094e4c6c4128767130e045403c8a2e80d70cbc1a6825906464bec4778171051a12cc97f81932356158c34086b706fa4104b3181c701ae01ac107428d82e20c0a0f3c35103cd08765b7806f147105e61c4821f043a34720b8c32f02e212bc27994a702f21b8415f417982e2529c17d832f051905c60b8915502f20bec537817914d605c40bc8057059a0cbc34b417182f20bec537817102f229ac27d95e502f20b94953833b1792288490f895c867713ec3708c512bca05e419782e5000e29cc0828ab914ca0cfc25882be82e305e402b82fb02e20ca6537831194d60b3653890cd14e505c6912817102f228620b8c171065e0d44a8e86e702f20bec12c88cb065214ac19d4171865e0d44373817905ca09640c992fb02e212842588a6b059a419498d8143000e2994813881c859b2afc0828a9c857f064c0b8417982f20afc1a88016857f05e40f38016851b4c0495d41e78dce2444373832f03261b9c444817083270cbc12c925b2c320c8a0bcc0fb00ae0bec1728179094e01bc2758515103a2054927848724be24a45844179a192015a0b8d2ff1f064bf207dc34d09f60cbc83c86e10d060e9207ad1951d9d039e7b8960328ca11ac0068fa7216103761ce801c81af096497d91ab08e6495c069811f2789018603a80fd05190076073801d00c213ac62f884510363f7c1ae40619836007606e806100de00749458ae4803b037403080e7003a01bc5958f27166a018403780e711ba236c1ab80d7167103760378af900c3018480b80e7003a03ec94580f5178623f479380dd000d03ee80b80fb127a24e406b8c6081f71d8462040e79e4a00ae0158c1b005601861f5834880570c4481d9322803b007460d801d07d600aa018c15721a5007600e90b502e1007607d8061005600c499684f91806301c0ab801d24de2fac0738dca82e303ec030802b207603d466041459bee0b346fc40fb80c200ac792839680c30f64015803100c2405c85a83a080c34cb41ec8171000d00ae1a4806f161200c427c806f09160f64030928b00562baa00ecb79003a2072030c06f265a2bca018c06f00c200c407d8b15129e079c06e8c8881f70f8401888451032018407d8349077623fc06e8bdc8063018401881452076318c4a0893f01ad05161b4803196f2206c7fe8fdf10321f0c7a1932d02f20f8425283e70dae26f4a8281930ce600c40a28311057e451a188d32d06dd01861a583e106222754422881d20c61fbc40d8fdf09f213ac21e8c0f00c2001a1a5c06f15f20c461f084a50696561440d881d1fbe1fbc8318311000e0fc461c911725e10fc627c84eb00c301845cb431186960f84252958510323d0c40d8ffd1fbe1f0c0bc83e70dae353c94589bd032600c43399147028a0afeb418311057e1ee43a98d5e869701bc1a58b0880c3164408284a500c10d2e1f084a509f201bc1a588452516122c4de8193103a2bac3f7906316b10f861f08f2516250f861f08c6106ae0f861f083f102e6106464483d117b910661ec932d18150f861f081e720760fae0b983ea86af0d5c81d8c1887e301bc58b83d916750fae1e88bbc87c30d240378b0907b3129c0c992e128a10f5e36884a702f50f464518b78877f1b8492d43bba80a2ef21dac06f15ca2ef481d8bce874f2e4481d8b7e874b) (ReplayFast.packedGroup 6 0x5c4a05819f06f60cfc0eb816118c2306453794050db246d4a1f87eb0ebe1e3423b8483110e1c6430b811b000e17fc222865d186e162483f411b8342312c2178429186e310403d80bf229e046a0b0c15709ee0cd40c18173252e1e143fc816128b61a443d286cf0e1a4b442f0817d182105860ab8183252e1e1c3f78815066a07fc622843903b630ec00381610856313a0ffd2970f0a3f7c27792ce83b7182421c8709187619c44a941d793ce278ca2d89d4833f30540ed8c56830729cc953904f14c105f605f91de82f7066c4a281088297015c1bc410980ae4ffc01840a3aa821f82049c057070101dea7680a30222044c6ad403180ee2f34049805705c6070403b8b090126003c02b837b067e042403b817302ae27940cf878720c6052c01891bd188610e461c409382e201dc049410980ee29c2049cc5500f30074538407780f2003c03b805706f6060cb34809302f621ea049c0790126143c0be807900ee015c0078381038205c40c182e12cd213cc25b81d71206141c0ff802112b2283cad4820f048a1a2467f854504ba3da4141827f10a610a4084829f0466003c1bd8007166256b4193424580ae0b84279800f0d8a3eb4a048dcd0c5e1f52107c077001e59a427984b70a0e10e490590eb1e3e3bcc3e3906083ff0dec19f80f483af0b0c97a866b0d8d060e03c850f030605f403c8057001e060c28780171d8606de1788a6e8307024c03c417d802e294207ac5ef061501e603c8171003a03d4792801682f71a642db963f254655cc32e81eb048905e60b8820e81eb01e407a817d178d05b64b78bc681eb007403781c7255501e6535805700ee01e40bc91ff0ce205ec07a816d07ae2a14253945082f729ac03b807902da05e402b817b067e47fc338900114e505ee02b81c706fd05e6535816d14de29cc8668a5082db42d403cca6b02e201e44c384e92992206c40e8ffd000e298480d92930ce2299cab58f291ff6050c1c681ff14c901e603c8a6a81e303c450c407994de29449458a6080ef01dc03c8b5481eb015c1a781b680f301dc07a8079001e07040c1833f145e2b24aec8b3e80f301dc07a81c700f201bc5a74093801e041203cca2f00ef03d402b8093001e0cbc1b981c700f2007410780950dc64c0c39280770d42075c134816d055605e40bd862b0ee24cec4a6417b8e6a2ff20b6ca0713960ef450440798126003c197805702da261c03c8a6114e229ac36b84a702f6294433882ed0d8a3514ace820882db024c007832f14c229c45358a51251629ba03bce9100ee314a049c16d0a1e024c082801684bf010446c40b9897202e20c1c05706f505c602b839c8127041407a805702da07045398a71130e28643688093244229840bf843f14ce13b4a67843314d1024e4c38079000e060c1bd8d3b067e024c0d0842f14d105b602b80f521fa071a078ca7301e213a4538410580ae5a2207ac05705c604145a7805701ea04145174147803a28ba082c057028d03d68b9801c81e3485453040cba95a032a03bc2ef178d018e2fa8f0520c255ea02bc06300ee03d417d805701e2002c082801d216a005a082c00b182e0afa078c07701ea305c02b806305ca03c40de816d020a4cfc00b932d02e105b602b82fb04be0afa078d16501e1041603b818b00ee305c535816d020a07bea058a6714e64f7450c40f185ca018c07a82fb00ae01dc60b816d03de007413382f3059a25c407842f380ee305c4b980f0859b018c07a8077182e0b9417d805702da07bc00e8267182a06c4258838301e1099e0a5897518a612b481c8b0284bf00744b78c5483df018c07a8077182e0b320b6c077088603d403b80d3182e05b419a8609050a08ec0044171a5aa0d220b6c07701ea305c02b82fb00c605c41bb8375037a05b4107832882db034ca4a84f90a160254392872724561a8434f816d03de2564ad481eb1fc505c60318171003a01dc07a843d182e015c17d82e502f2007462a8c53036319e44f694e7000d05c603b80f500c613e42168c1714c201d40d880f102e106c603a82fb05ca298402b809504ce0dc4392868f02da050c538825f182e06c45358d9320ca03c45144267a5c60df212fcc1709d229aa07ac077182e0c1c07a4193866a097a07ac06301ea064c107c01d002d064e03180f5003a2d3c07a819300c6007462a4193812a018c07a801d05ca3c948838c15178e064c62940f580ee03d40c5c8b701e103d608280f502e329c45358115943213a4a93410580c6298203bc0770a1e0454a538105212e005a082c077020a01dc08a814d00ee4c541ba86e306050416a5382fb022a018c082814c822b01dc03182f505f6529c2578a6f14c2045484b92db041d045617d8a6f1166018c53088b709e612bca538057001e29c4082867914e64a9c4288929143221740e082a71ffa07a45d3818a820b12bc279854b0706003c2839055012a1c94393816d12b256a427285d905e60fcc85083f503d60a1203bc115020a05c41338b4f125624b41918c55066a01dc00b432385f6314c1de805684cf05c403182e5003a01bc19a81c704ce41da0b8ca6b020a018c17284a705ea0bec02b8a6f116e2984459928b14e20cd42ff84fb00ee1c246288a730ce21a2c0b842f5822a28ba0b8c6cf25f2428c2d19246820b018c17282f5066a0cec17d8057020a05c400b94490615)) (q (ReplayFast.packedGroup 6 0x19a409984e5030e050419c8309001e0c5407d811482970ce400784110632061c21681cb02d2387a07fc01100fa156c07f85750ba24d542a2814b0c860b8421394c68297004407f857500fa156c2e8854500160ce434f882081ff03fc0b0866900160ce437485330ab60cf413b827104f605b41ac800b067a09dc07f946d02c2003c0b8866907ce14cc1708f0708ce0ecc0a5843d02d105c6299820505c23efa0b6c00f02820ce4184832d030e119c08a820527921a120a0ce451d220b2c7454115822a393c73e8d831d8e026c1278fa924d904560b4810b02820b2c7598eb7022a39ea0b4c1cb031d058607f946d0a66002c19e8277031a19ac7e58ffb298d053e0fe8a628297393c4728ec6828338f472a81151cbd03fe005833d04ee3bdc0a0818d0022002c19e807d240615dc2bd814304ee09c419c86710422479c104829d067e0d640a58071002e03fc565414b801e284c5188a3d1476400c51a414180223bdc2ad800b067a09dc138833900fa520c7988141065a135c0c3818d26121aec082c00b001e0724082414788d212cc18641419dee002c19c833d04ee0c540c693090d76119478f813399ce336c1658ce28263391474882d91d5104561b287a28057387c0158e00820b002c19e82770672336470f8e011e3e0b2c18c8e1681f70814a8c88d881eb4b7c189814081e30044a60944c81bb0a2409840cb801e40b2059c01100fa2d42051c5ff0041024e7008e1705a638ca043c071115501f603e800b1231021616a88d680fb01c4459402384fe0082008c0110017002c010401f84b2008200cc283004100460088023003e006448e8071283101e60ce90de808f56d4700402180f22e2452080711702011c03e958b171e01bc010407d948201c45c080471e4a01bc03c8ad3074e0212010cb7300422b5203cc047148201c45c08f25029a2902023c047171229040378ad514822e34a7f8b72808f011c5c64075868e0e148ad404780ea011c5c08c17136d01d60ef807922da01d4b07407980ea01e40ef905515a901e603a807900fa2b8403a800f262a10fcb2d8adb2052285203ec1d503bd01e603a931500f21a4443182f72c1e2e0203ccae303822e040388a4e80eb04cc520966116e501ae10b862080c307741304057959601c4509403185ce0bac51c402b85b238ca010c17307a100762b08f40801700740158bc7003a00c4010800b00563154030803100ae58cc03a4061803a00ac0b88061016601ac5354075803a00ac03c401d8062008400580dd14a205c4018802100160074538807500ae00c4010800b02e20074592811480eb00c4010805700ea1b8c19f9633001605c400e819280eb00c4010800b02e2007401582be80d757645814061a16a0082015c03100ae070c17140218056502c0308021002d0186010802b14d600c402b81c327fd00860b8802100d60ed4030406b80560084adc9097067e29448928ae480c32944010c06100d60214030807500d600840158335207601f460c407580d6018403a8085a65a0d2203ad4ff00c101ae01586e1066a00c402b88a9077e0d34035402180c200ac02b929100ea01bc0108087265a0212010c33500ae0dec19f912109f6142c36d908928ba14940c1860501ea00844ac95a902c201fcb11863b0bb5021e29a8c86810b01bca7f8b1680eb03ec015406b84b20624b0d86e109f63c64051806b02d2178ca96406180560a34537802b066a00c403081bd02950186030800700ea021c1f18084810f018400380750d2200ac95482f129be07bc50d82b9157101d6030869100ea0bc482d8a64810b0bc455c85c70d6101d6030869100560cd4018843d05e201d4338895d14cd01d627d905c80c35684015c02b00620184037818a80c301d4015c0610056003c03cc01714d501d6015832f003a29c40158061065e007408a406180c200ac0078c5500c200ac197807880c33c940158095001e00c41aa8093037a4bb48f181b9093a4724030872b04f218f40438085276a01d422640938056003c049816d14d5024e015832f001e007415f802b065e067a03ac03100560cbc0078057085a01d404980cb029e10f42e280f1043a2d145ad8a3528be06c2065c1d90195024e018842d00ea00ac1978057003a024c0a7843d0b8a051c078c25f0429024e0ec94ad11b222b2015c03100ae177c0788093020a00aa078c179012603c47f7801681e30374049c0f10062024c0e18a6a81e303c40b8810503422a0c5158ac727ba2a9a0d0c4a70342129c98d881b1ffa20640e39405096a29fa0e3c4a72636206c7fe8aa915824a4c54241a19436071c51340f18062024c0e1810502e200ac0788a7d15762ad451282a3085a2aaa078c10502e200ac0784115822a06840eb82b91435075e08a8a84805700ac00b40fd81fa203a0e3c6351441068653881939432581c53041798062015c1bd833f0702070c0c9810502f2297450b8a591572297a0c9c1a1032605e45374193834200c402b83810386079c0c98c52834304140bc803100ae0e040e18310833f00745284193803a0afa06ec05701b9060e97a907d0585042627d94be806300c40c9810882fb136c2bc8d0082f7297c0378c0082c33404982411b8b162e9c1424109821200c408d81610a1e070450c940b002d0586018833500ae43f40e38108823700c419a805702f6) (q (ReplayFast.packedGroup 6 0xa2009c1450025055e07484a702ae0ba492840e9801608e45df40cf89661b2423383d480b300bc531401d803a01bc02c401d8886001c00e842d082e29a200ec00b14c6007402cc00b03090076005801d0882110c00380e900b2333427486d101f2042c0cd83e701a6033c88e94c91032206c8068ffd0e3205ec69d929d1b4e014c04c8897018d05ee19f80f90552558c00486710672483c16c8a6f109e28ba067c12f094e582c28a848527c9016602c843d153d01662208abb0886001c005801d01d210b455984e901f2042c0ec819b07ce0e8c28988190ffe104c26480d302f6016415d8ea7050a177451e8339019e07a417d417b957613a4289881d0fde206c7fe84a302f642cc37a86f7158a19c432683b9071a3ca2074c441003a002c1798a7080b335f47538da7018e02643a6875701da03a420680590c861604734401d8882110c003825b09fa1bb4085850d07ce0c2c03880cb01a610b400e8f710816081c19382a9018e39e47528ea10eaa1cf418e401d84b610b406980cb061601c4221800709fa042c1f3801d034a35f47528387018d06961028071021606946c680c701361d347a98253272e172477783230c85069608586490b9a19340d48d8f034a031a0d4c10b01f206a46c58db3018e3d643f141a981f21434119959d0aea0a6c88e81a91e6500762218e791d0a19343248e831d0e10f411e92910039081e069850d07ce102c2708327040e39e4742864d0c923a0c88a8e86840f01c408580c70e9a3d4c04d820727663b92193c4e11afa363432686491b1644546c7420789c2042c28680c7006a1d343aa873d063a081c7778f330647160407c8e77108636d218ec5531f3d0c2e005830b03fa2a32188c0cb0e110c2e005806f152a0c2c36c828314e90c2e221800b04b601bc18882a3085a0c2c3438a90862310b406980cb03b21b7436f853f0ada3dc4185801915221bf40d584b303aa1b0a185c4a5152a0e6454591691106221440290430a2a12f421e940f150d096e07c800b0886076406580d304d2096c3848007051a49942b5853f009e119c0e082110f061174008828f061a0c04766430783aa101a0c2c4410321033e06781852acd0bee0e0920e85eb01bc0c842f380e201bc64d40f18d321a740ce81790e1d008607880208237046c010410982120082030c06100410bc618e802081c7038c01042ed87be0082041c08300410b8e297802085b354bc01042d5aa060082166c613004107be0f7802083cf079c01042bfa48a008203fc07f00410ae68d68020854f46ac01042a3a1ca0082146d2d100410a163ea8020838f071c010428397920082140d459004106c60d8802084ff4954010417982f2008213ec5f7004109de13b802083d307a4010427b84f6008213ac275004109ae135802084e709cc01040d581aa0082138c271004109b6136802084d309a4010425d84ba008212dc25b004109e62f8802084cf18040104265850a0082130c2810041097e303802084b3181401041eb83d60082127c5fb0041091613e8020819b033401040d181a20082065c6090041018e27984af001e1e0c343934f224209140658709009a1b7c1fe91fd00c6450a122c00f1a5e1a2ca04421d9d9e0082069c0d3004105fe8aa802082fb13947b483e480eb05fc03a4011802205f2084c01102110186008806080c7004403141018022040210bc011054d08560088bb084230044211420f802241420aac01102a907fe00883da83df004495141e78022480a0efc0111739076e0088d2883af0044132407f802201fa0eac01120c1071e008944c8387004490d41c1802244ea0dec0110f1506ee00890bc83730044a7041b180224f5a0d5c01123a106860088f8c833f00448e1419d802234020c9c0112141062e0088f30831300442f9417980223c120b9c0110a890096008802482cf05cc99c414782a20134b2e414586660082082c2ef185103fe0039513185503ee17685fc81eb0ecc2e0408f811e12cc07a408f81fe023c005833d04ee19f207ac08f00160cf413b833901f6023c005833d04ee0ce44dd8319063603d447a83f719ce336c16b8cd281eb002c07f86810ac6023c19e827704e209ec19c860b0baa04146e384d1028e26ec0078145039e03d20a3c339001e26ec18c8145028e25e40b8816701eb03d47d341678246059a0b8cf091f4d059e03e80510296126c09381ba8297004424f842503563caa0a3c6cb093a483a0a2c1c926a104160058339011e0cf413b89bb063203fc230948b0a1a041208ac1151182051208acdbd1b7e0b2c6db40ff811e002c19e82770e3902f605e8a2e81f70c4c4dd408f81fe03ec259808f092a1b2a047c011028e03ec25980ff00160ce4184833d04ee09c413d807d001e58b434c869d1dee480c0c6814108ce119478f808f1d92393c18a818726aa087c08a4147802203ec25980ff00160ce4184833d04ee09c413d807d001e1b1406f808f0d96119c24a90611dee17440b38141062a061c0a5811481f7002c19e827701f651b4a3e814682db3b247278e7d1b061fb40b0c09b1c7d052e10d82291cb503ee005833d04ee03ec98481479dee063207dc01100160cf4303833900fa331c299800b067a17dc13d8277001e0ce4374814b0c8613e407f827107e60ff407d818d028e04e447381c91c3d03ee19c86e90a66) (ReplayFast.packedGroup 6 0x34aa032c9bb01d101469d48ef48043284c0098a3080370084028803f00ca006c1fe80cb07ce09dc007800b0672054409a920f004e38ac7098e011c4a087c483406999ea192c679405180ca006c1fe805104ee01f400582fd0602091c79482010d02079a032c01b00a2019435e83fd1e510196005830100a3006c06582670369008600d840107fa032c12f800b04f609dc138826704fa008402884710cd2371a028c3f308020ff407489bb010a52a46e3866709ca0c0407480850cca14cca5489bb00fa1afc03c83ef0842107c14d849f00d20b7c09d823502be01440a5402180360fcc20083fd04be032c138827704f601f4074800b004226ec04294a91b8e14cc332866709ca0c0435f8079053a0a8403295c3046a01440d0833880f30c5419c402180360fcc20083fd019609c413b827b00fa03a400580210a6619b4334866b0e3a0304180829d05420194a8b95e3046a1b0c02880ab28e204fc012402180360fcc20083fd04be032c138827700fa03a400581e71b8e1c74a2282c3020e0a7418c831b0b060804a3886c305fd006e00d86570041009e00781c880430084013801b00f214cc0478ff102ee0a04171823502d2009c01080790a66023c7f8817705c6006c14082350016003c05781c901ad023e013801b0146002c04780c186260ce2047c00b0042023c17f8205004e01e433586690cda006c32280af04e209dc13d80e9001e0a74150872b046e08d40bd80c106120584067812702f9033e0e5817c811f01e400d865b01bd01e601080270036093c138807d0016071ca22825a8043006c013802101d209dc013807921761c7203cc01b0cb601e2010c24f014601f43348f630966008203cc0270036093c051808f1ec609dc125800b0036028c0478685015e0ce413b80e90e3a050c098800b00f209c413d830902da00a45188b69245e2b2a047c07d03de58b2013c08f030a033c00d80a3015e002c19c865b0cae1914138827704f603a4007800b0612072c0858449004d023e06782770061009e047802723fa3572047c1610372039c15987b10f5a1e4c7a9808f05a23bd42a78de8811f023c71e40e781ce0b4472d822b1a5906e66bf8e7b1a7a3adc75a822b26d5061606780af04ee03a4007800b008e04bc0e640cf819e02bc007800b0ef105a6051800b06720c2432d827104ee09ec0b0cea31c8a35f473c8d3b02c21c42067c01b0cb6195c05180af04e2003c00583390612033c0e580d7277e061414f9407046a09c413b827b01d2003c0058168830b006c005865704e2003c05780cf0396035c9df818482d305a40b641a983160cb20c2c03f12b252ac8c840d78cae196c322827104ee09ec06b817d9a3e38c470396751ad1033e00d824f08923db408580cf0146002c19c83090cb61914057827104ee09ec007817d0392035c15987b10f5a1e4c7a981d11c0a209c6b3417d8036112432b8271277e0494097829f00fa002c9a18201046a071c17081a8819f006c00580af04ee003c067817d025e09dc700417d83963802067c65b0cae093c322827104ee09ec007800b02fa11247b680ce82fb072c68b8dff1be6358c06b9674819f028c00583390612196c32b864504e209dc13d810b089238f40478f530f5a0ad400984031cb2396c1db8d2c811f209c12885cf1ae1006e0be80e9011e033c0c282710016006c14f823705f9006e0be80cf0372002c00d80af04ee03a40078ee7012506e635e947c819f0614057800f00160724067418582fa4d542b1801b015e09dc007800b0392024c0744085810a39240c28eb882fb006c057827700fa03a40058701028a05f406083611dc239541698eb282fb0964776807e820f15d42bd829c803702bc13b807d01d2002c08392f505823fc4161801b027e51b4336870502fa03041b0817a82fb142c03f864102f905ee7708e5505ba3792083c0af001e002c0e4814504ee002ca368ef701d2023c18081630d7a041a0b1c0e9022f0eb470041078ac64d54067d473000d02be007800b02f602bc067816300de002c083805929a5041e03e800b02f606e4103824f020e03e4138800f03de045c25c844e822f0ce403e8359030e0cb408b86e90316096e1a082fc840f041c07c800f08a506e6067817b00164ba419c41a9861a387a08bc65b0d95033e0bd82710016033c08b9483035206e403e80e90672023c1ac832d22ce0a6c0c582fd0602158c42741b9830e0ce20dac08f01d106a607c81a5801e055e00581ce822f05ec0058157049e033c0bd8271001601f40078339030e0cb43748b770736073a067c17b001e002c057c33906b202bca3680ce815f002c0bd8339015e045a0c8c00b0671061616e8dd882f7096403e8155028a058c03780e900161214a928a6282c7003c0acc00b0321045e1ac8271022e195c1504117801e03e4083844e819f03cc16240af849e09e4258800b0672061c1ac850d04e209ec03e800f036a03cc24d849d015e033c26a832d1f4e056408b814b8296085a0acc4b102a2118c01f865b07a9033e258818706b2143403e92fd037247cc2d0862d0b0e0a8410081f905fa3cb40679102815f10c400583e5015e112445d415786b20ce203cc00f159e004c5b24031808e03a2009c013282203a2014c0710061004e2028159002603a41748079012d004e009836302c6055c19f86e721ce)))) (q (q (ReplayFast.packedGroup 6 0x3fec1f681e505fa036c2d381d700cd00ae4ad84f90966143403e868703ca0a8c36f819d00220c1c2c2857f0175009e0a780218286009c010800f039203a4100819106120484700802b1b860b7405580ae8243006c7178f7103da09a47128d691c0e384c09082ab0265009e00781c901d21a940cb82091b86006c01381e91c663d54ab582db232605b470f4197801e07240748197004e045a0cbc00f0392380410284b301d20664712801b004e241c717809307d23e8c6b441438966003c0e480e903ea050c1038205002e082470081991c4a006c4838e2f07d2065a104c00f0392242409c8e17004e0f0c07486a51c660b3c70f81c102db08bc11d816c840f07d4015906f2c0606ea015c00f03920804074802b2c6a03cc032402b801e072407482fd0055080625980e90d0e13ec9a792ff1ee2024a0fac00f03924a7c07441df8a1e046c00b41c1809638420ddc2fd0d8906a634381908333119c23192ff012503060608e2a83274ff40fe40e1801e072c07041419b1a19346c5413b9dca193477141379d4a35f47508e79026700d404d95c507d238e2090ce2504aa38ba08fc2f5090903be0f581d481db03b400280ee820f04ec2cd4105834206a2066c01f032102b684f883c8153047c06680d1042101869078190808b004c03880e9143628b4a718a2880770ba48578a6e805303a4007800b00c202b40a281991f5e01940748061015a05140cc8faf02661bf4381800b00fa003c17a8029008a02a40a081c1007608140f0846708be0824103857907663c1a01dc00f00160bd40904029801e002c17a8121005200ec0748061015a05140cc8faf0266002c121803f02a2003c07482f50286162409b810503c212141008ec4807703a403080ad0332003c00582f50aba01f42bd803b040a1a0c2338173020e0e440f083b3040d041e0748061015a05140cc8faf028204cc37e87030036002c05881e1041100ee2bd86fd003601f47de825d037500a600780e9001602b4030819905ea1bb400d803b03be064c01482ef020d077e7658e7d1b06026c2e681df08ce3b1a01dc01b040a01840cc800b00b2393c7658e7d1b06155401d846701ed0666056814500c207d4074419381d2003c0148114820b1bf4381855d00fa06641928192815b064407480ad031a0c5c030801b1f460982056c0610aba119c8f58f630d1a119410780e90266018400d800b020a02b410280b102820c34104c6450036393c763890703a20f9c07b87911de61ebc9ca4105801603a41d985b9020a0824103420f801601848f9846723ea3ef41d98205061a081e7278c5b1d8d01960e4808480c303a438e80650aba01847b140b1815202c41304201867e03a41b081fd03c2298c80e8a6e83cb056c97e41e185d2298a0efc0350aa60fa47a841db801e03fa0e6c071002628620e2c01314c5019e03391f88387141c9ef41b9832606660cc8722816302c479c41b5801e0bd20d5cf4b1075067e00583010d0e002c079418b845e580a0b6ce131c5e38ac701816d1a3d03ce0c2819101e6006c0c582d481e7003c2b594a30096009c1ac80f302a1062e0c28191001e3e8417e8135241e009a0c2c00b060105565b280711469052e14680cb0a7d04f600293ce820b00a40828b4a822b04545b2407596d22dac565807516ad046e279814b001e04f4011811b051e1b8a08dc3cd1e4a046c34d87c10e5104f609e856b079a3c9408d807d02a905f6007817c829712dc0a5807d079a1a6c9a68f25023605560aa81c48297105426a832123a5046e25b84150882061489c800f0a1613cc223818b086a02540a5801923a6046c2ee9018831f0a3c8e9418b825a0f320c2c13d00fa067a0bec4f728b904f6839800f00fa2e1c0f2813d096e10541438441227206140be8b8700fa063c2b0818a831f12dc20a8287027a110489c800f04ca0a3c096951a83170a3c0e14185847a169c2d886e300460a3c107413d83ca2e1c143807d082a1a6c25b800f0a1606140c5823d0b4e16c40e1820f034606ac5c98fe7058204f400a83b1051e10a40c741a38bba1744011418fa272008a0c5c185170e062c37181e509aa0f341ba87c08317105400790e723a63e3c1c5828f0045061620a8b870b5e169403e81c3041e0a3c2dd84b7050e10e489c800f02fb008c00c94bb11be2e1a050c0a10016275a0b6c05502d904463f1811100a648ec3d4413d8d8204f424f417b8472294a0bbc65b04c904fe09f818a82db084c15240bb8d3a02ea09fc537027d05a6005827e82c3084c41a415f892a077a0a5c4f3001e046ca4d413f8a66149c1a0413ba73220ba098c301049504560378a30820f2a440378c9881ff30940378a6281cf27d4037898a81af003c0e740cf801630a2047ccef093d01860a292f4804f023c0038061004e006c7158e2f0183193470940af801e2a3454a83d7152502ae00780710026068c0f083d71455023e030801b00fa1a04344909a80c316dc35e85a7004e006c03e800b00c219a447092910672387c66c8e2f005e076c07f4085831e387a030c5b70b4e1aec2d88027003601f4005808508ce4d3c3408465067206ac03082cd08f6001c7098cd91c5e1764ae0408580161af40138205003603a408a82692b3a08cc3c18339061202141b38e1e810b37046898db91b76015467840278016009a03cce57076e) (q (ReplayFast.packedGroup 6 0x54047008093120e119c712400181d2004c0058001004e00a401f8fa3010900a60138001002603a4014812926a100a6014800b008100a60748027002626ec38e801b000200ac01c8e7d1c9e3b2c6ee85cd006e00a41638191002a1bf40228205177100a600d80131d963a440138e4f005639f400583090626018401488231d921e9c10f90ce8073006c01380e90072397416b8dea807303a401380131376002c01580651c7a391401c833906120c4c72a806106ca00a44118e5b1ea608a43664039804e3724000802b1c7a03a4009871d1376006c01e86ed0e061bf481880b101b20f9c1fc8e590072154c18e8839107a3d4c7a587e3071e074c6ce4065804e03a4009871d00560b5c6e98dcf0436173403281910dfa0112032c0e905ae374c10d802b1b9e009c00989bb00160c241898de500c20d9401488231bd23d4c36640458aaa03a4013801313761c7400d8001007a1bb43819031016203641f383f90bda379c05640418a1a070a013c2750003002c0098001005603a46678cd11af2360c01380412b3a35f46c5801b1b1a05040228d770462519436282f8808b15242e682290ae24e8c3d0808d2766094439e881307ba06042f4806b09da05ba013c0010026360c0748d7305ae0b2c6b090bb1afd004e00580130256011401380318cd251140308300804f004c06b90a9004e00c2022c04501ae03a401380132152045a022c0132152009c09481628027002c0094027804e061201fc12901ad009e005819f007e009c0098fa1141e007409a84b30d361b0c24f83c50121004e17e802b0476004a013c50b0039000601580b70002004e00d826080030104ace801b000207cc7b885470026009c032812f0089019600580d700265674020801b00023dc40f98547004e01167098e2f1c5638942e6864d006a0fa408640278026026c020800103e6151c7b89465016e006c005959d004e01140338e2f00ea030403240758026010400d80011ee207cc2a3802700ce38bc2e6800b008a026c37686150bd9019e01381a480cb01c400d800b005603a400783390612095c0708ef105e601bc0c9867919310116038800f017e039c0e580ea804f004c020800103e6151c7b880b700365674085802700ca027c022813a80cb026c00d8065027600d406287511e960e4a032c09b003602dc0158ea51d4204dc2e68035061203140c887550dda340a013c0011ee204bc7098e25021601c4009801b006a009c022c3e9025e38ba013c09b1eea0312009c0011ee2006c005959d00563a0c7428e7900263a043268035008a009c0388065024a368c7ba8d5e80cb00ac00780e70396381a022c02b0082000473c810b021e51e46d14027818e06ac3a8400180365674015823100023a0c7428e791cc619342918da31c0e048c0d240138056006c74283e707d24d94740400184620004734959d1d4615c4102800f0016006c75280c91b4e04940ca4001816e08ec02282052b3a002c00d807500ca009c00080130c9a019c15787ad108636d409289d680cf006c005800f0216073c71740138036002c04d8ee90b9a4d8408580d71c55000600d809b00e2004c1b282ad00ce3ba48ac87a70f521e743a981f70002030a033c64d0ae23b7c0fd82991b69019603a801b013602dc11d8045040a5674074800f00ca3ba429185711b6a4e8c12993970a423bbc03383e7024a108422783b3020d019e2b893a500e20bac692806a80cb01d405b823b008a081403291590f4e1eac3ce873d0ed2019c3f340758036026c05b823b008a08c4ace8e751cee19342a485cd00ca492c033c3e726c90196ace80e9040a08c43978ea11dc639cc2a491590f4e3d4c41987ad00d60bac158404580563a4473e801b04c23b2cace8ec90c9a01147b8872f1d8d011676585490c9a173410282311cda15c40b0808d07660f9c7ab80f6807708ec08e402b819a00ac01d807d03fd00ee015800b03b600ac0fe8a73019a0514202802b03fa03a4005801d007500be32e8027000d00ae066814504d2006c005802b09f600bc0cf87070dba0b24033402f819a00ac0a2802f001e002c0e48269049a03a494880291c12011403a824b214e04e4032402f819a006c03e86db0fd21a2c12e81b8805702ac066814504d2002c97a802b060200ba055c00b001e07241348030804f009c7758ee90c923a8a028c03300a102a60fe8a2e81230904048406781d2003c0e4809280c31b8c00e402f81d2063438e83171fe100ae005801d0dc602540c74027ab5a3a94323864d1d4d007601084b3005606443c18687028e0074784833f09f6006c38386dd0dbe1b3c94882e5004e01c4059868f200e29ca00ec02b032213ec343801b0e0e1b7436f8783269e0134259895925220074010807d005e018477981bd05fa02cc077826080c303e4010402f801e41b2015c021001e00ac836802b004201f4101801b001e009c038802f0206387c53882fd01f2483c1ac821709d20814050815303d249dc16a8e0118b625ec712402b8042006c0c3807d001e483c1ac801f25d2057445d80a905b2098415093cb0b0207a442781eb02e2041200ec0210056064400d8061003a034c16a4061801e009c010802b032212cc03e81cf00c2019c0ad802f1c3e03cc974822d03f10186007802b00c1019e0158191030e256c03e84f902be12cc28686c725fa) (ReplayFast.packedGroup 6 0xa2086c3d3005103f61e3802881ef12c401440f1875600a2070c1b3029d025e04b8102810f021c08a40cd875e49d205cc07f01ed024e038814e811f00a422380a080db11140144063887200a2012c05f03b2013c2b68f5709f6024c7b881210d0e1e0c07880251fe20a4c047822f1c221a1c3c18ff1003a076403184b100da05dc05c408f833a045a036c3b3092e124c26d8509023e0384066845319ba33140478739021608646644025809e13ec09086871ee200740ec80630f063d5c91e826d0252125c26c84dd0a120434229813900da03f401241298ada13ec090868703b203c47ab84b1078205dc7c84121830a024a08bc1790199024e049856d1eae07647b885a90211024e2b681d90212017cab88f7080bf4d941e7809300be045c09480bd0222382208bd36502f603aa02fc093017a4d941e78f1700be283c3c1809b11b1024e0bd9365008604cc27d817b26ca010c044839f21ee0484295923d025203a404982c9022d05ee1e5923082ef163caa041738b46426a03bc28900ed05c600e8060804329c40388020828b10bc014400384ba000a062cd6f1aa2399c6b5404180820312001c0db004614c429e8539028a071c0f381790256000c00441458046174c06d814502e212bc28384f308b105c613e8022828b008c13e802304f217540a283a901b6008c13c800904fa4d5a0b7c24b044202f2054ca1900e202a20b6c3d5005103060608071155505a6326803082bf10ec01440ad9eb602b205dc0ab02be02ea0b0c54902c1059e075856302a9037606e82890ee602820b1c571041a3e920afc3b7019d0576224802882ab03aca4280da8287061403540df81be01c4511400b801605ea098c00b026101660058058827f002c137413b801644f208fc00b2755045600588d48223002c17e4103801630b207fc00b123503ee005891681e7002c54540df80162c6a064c00b184503060058c92816f002c54a40b580162efa054c00b15f5026e0058304810b002c61240738416091c05e4025804a06840d880b480cb134c26f80c880c3002c22b405780160bdc07f404780160182022c01901b6159c305402b8bca009a014c2490016307a010c00b1855007603e80f2800712bc27980210205000620a8001010a000c015843f0886007401480a88057000c000802b0285010603980c08057000c042800100560104014c031018a086c0144041801601c42da9379016e2d845b18041096e13cca04865b08961c840874041801613bc0388155022a128c0b380568057021405e801b0002000c07482e7005300ac032806b063e00a200dc00b14c5000e00d80010c8a1a940188013018a087c02380410006195c022401b80021a9400d40858b6e0814000807d0c8a1a9406280310026006c12780470082000c02280df16ed01ce16e80748007153c7bd882f10623d4c3c8939700064372023c54f04e602143f683310f2e00a4409828b1ef6011200dc013018a153c01886450046197414582910052098c0394001800201f4259801b0b6e16ac2cf81111ee241bc12e846f0d0205ca00dc07d0002197406f909b091a07ac09f40018016000425b826d049e01f40f7826709e64c54222858b1a6254cc32b8c9f10f644f40c5829f035e0a72000c24f0e7209b4000801a803b002c00e401b81f603a2000c00b082a01f432282050062021400d80010082042c09d80f9023e026c9b182b300e6011c02287ad10860a54014415b858e03ba09fc00b037504ee1ac801f027e04ea089c085044e044c01b401b8016006a07dc00b01f60bf403541538016000205ec00b0179053e0058c208297002c656800e829307640ee8038800300040d641478002052a0a2c0010345050e000817682830004146413b80020afa078c00101e104de000818282130004084413380020bc2071c00101c5048e000961a82430004176411d800207c2041c0010105044600082b8821f0004153410d80020caa083c0010df5041600082848207000410e40f78002517200cc001003103ce00090ee81df0004ad940eb80020992073c00120150386000816881b7000412240d9800235d206bc0011b09033e0008e92819b000438740c980021c32063c0011b0d03160008e528047000401140c380023742060c0011bc102fe0008e888177000474a40b380023afa058c0011c8102be0008d9e815b000468d40ab800234da04fc0011aad02760008d0c81230004746408d80023692042c0011b1101d60008eda80e700046d6406b80023b0a033c001033a06248714065800233b2030c2bd14c1011e0008ed0808b000476c4041800239fa01fc0011c3100f60008310807300040658022806f00046a3403180023a5a015c00102923a5a014c0011ce1009e0008ed6804304b428e401d8396003a00dc1cf001d004e0008ed4801f0004710400980120006007800b000201841af801c8003008400580e903c2003c0cd801b0026000401581851d96351473e80f91d2236ac04e81108043002c0da800f8016003c010802717260ce2013c00b001e008400d814503521fa2007c00b001e009c0e68a1c804f002c0e2800f80e2002c57d80270016003c039402780e2033a009c00b01ae000468f80131ad2384c08980a08027002c00781cf002609d4074811726a200c40234013801e073c00080e912b23e8c779827507ce))) (q (ReplayFast.packedGroup 6 0x34e4359801880e709b40938073052e37fa029c26d016209cc041805319fa04bc6b24053810609cc0068d7b076e08949e780531aaa049c6b240838106153c1368589001a0222045c127017a03741234089820e02ac05d80cf027a005a041c54f0106026400b8205044604440484083824a023200ec5890039007e00f856500b101fe3f2801680bf00349a7405d80b6009201ec07f00ba089a000c03d0001013e0278000803f007c02f404d8002007c02640458002007c0224007803e001c000406980d2000203ec33700010026004800080f70adc0004077a85a0002038c95f0001010e000801f008501be20780008083007c0208000807f000400f803e8073000400f803880db21340004037803e00dc000406b8002007c71340678002007c9bf4065a5260002031c64b00010176156800080b717940004059803e3e4c00040518c9e0002017c5910001009600f80e08003000407486a5005e050a000c00100c1008e17b8010803f008c85f8025003d013e32280f4809b19140b340458c8a0552003c645008900060008006808f048c0234049823a011a004c6450011010e3228f6a80831914afc403f8c8a569a01cc645290500de322946c80631b84023402b830e011a014c359008d009601280308047003c0ab801f82ee058401c8008802b473c023400d803e003400a802b011d007e2b2800d002a023c03680630052047c07e800b006e007c0b58731000608540114037801a00a408f800b006e0034014811f001604c201bc09b02dd008e2b2850702aa01249c880a509e63c7a00fc0bd001a00a408f800b020d005603f800d023e00fa006c00b001e005409680db003e04b40758023009a003401b4015801e00540ab403781d2056c020402b8016038c01b40238aca060a00ac00b002a010c00380e300be013c01b80eb004603440bc812d0055013e00580e30aca069c0068049009a036c7d580e9012603ba021c015001610fc0518037027100560058015000e10fc09c8037049e196c0d380490086036c03b8072806f03ac0118049014d00ae039828b11a100761458072802b008400a86450056002c2b281a70092055200ac0e3001715b4027800b003a12bc02881a707fe0fec0b081d900f6041401b810b002a017497e81d500b5014600e800b004203a41c6806300da0514047800700a2046c03080b3029e0324a1785e50115014600380210166040c0a786f1019100762b6805100760074035405180fe01440bb800880a33dc403f804f0ada069c044803f8142002201ec1690025009615680108017002c0124039825e003a00bc01700a100be00b81b6803b005c02c401b802e078a00cc0171f2d004600b801a8017005c00c803d0ce2002c00880bd003a00e4135803e803b00bc00e82ef00c100e601c8011017a001c15580308073032c06980ea805f10fc0af81770856007403880610d5a0dac4328119018100460658011007a01f40a086dd0d1605cc0844011802e025401c800b007a01bc065807d028203bc05684670a7e034c06a806708be01943458109019a18fc080802f026a0042033c08302821b3c00380610242019c059c2ad044d02b600b806f0072002c0778141007a032c03e81170d16117c084853f022a03c406a802f02a215f465040958d0e00f201cc039012a05dc0b080088073025401e8969025e005c01c4095803209ac0a38017003209ac01e800b015a02543c18061016a10fc00385910226005c3c1800b2b3a25a40db80b2816b19c400b8061095206dc05a86af0d5a4a9c2c880e6816b2194821851702b10256031811f012902b6233803c812b055c0ba4067802e02dc0b280f2807f3dc40a3403980b200fa00cc0170072032c00c84af096600f400581b700ce043c05a823d02ae00fa033c017003200f400584b3036e019c04a8303017a01c40594095802e12cc0db84af007202d40ab803f047612bc22e80b502ae02b200cc0cb012a59741ff8018812b025405ac0cb01a6006204ac687016a005c00581b7012a019a05ac43f00fd0256030867101ca001a033c017007213f4065817b01ee045c0ae965d2c0615ac3418067022a0254005823b0462009c01881b71d9239f40948e6c812b03c408a816c80df13f40374093803e0b1a03fc157001d01c62ca859702e2001a037c283026d005e037801703be018200bc6a5029a02540378017087e12bc00384f500c61644009855f175e4d1200bc07100de143c04986830d16005c03e806f02fa408403f409380e201bc2878287002d01c603784f3095e141c0388021027e024c09d80070bca062403080b5285e009c43b8f1f28fa1dfc61e418983be01ba09dc14d0cea04ea0a6c14d00dd05fe1ad8046805700ac070413b827601ba0a9c01f008d02160bf804680df02140378152810b01c4042418387fa069a094c5cd0251029e053939083030ba4187417b822e4d3a0bcc16120e1039e073800682bb03dc08b846a8217042c8db4121821604820abc10b02ad02860ae80a08113022405040d381a602820bbc4430141058622080a0829310d40504127824e0282096c12d014104e622580a0824b0494050412f825e0282095c12b014103e607c80a0826706fc05040d181a20282094c64d02c1019e0a4806682430ecc22a4029879200a208fc3cb0051045e1ca80288113022401441158b52) (q (ReplayFast.packedGroup 5 0x205403780df000650a2005c00b0029001600a80050017017c0304005805e001404b800d002a003c0008023050e05f433885e10d5a01b442d86171e8602e40088086800f005c0a4800c800b003400a803102a6025c143817f008d00060068015002e023c0998001004600bc0058097002e003400a81330002008c0478085000a001a007c00d09ee0052006c0170026003a000c001001900560008020802340cc0084009a84e0042002c3430021000e1a28010800303a400886ed000600040c04003802200f4012800500b6009c376800300b2175c01c80090256043406d823f009d001601280050dda0004362867100ee21dc8218efb02b1000e012800500b6009c2b1855b00061b12009c12f001100360108fff00c1002e0be828708b61784338861700d9001e36c807a800b05640a580a9001600ac3768005007a00a40a98049001e04b4003400580c2002c0548003000a03fc07d84ed25ee207440a881b1ffa206480684a501f20054081802300e201f46d5875901d9002e276806125ee206c7fe8064800b055c02b8e1e80071bb4000c0010042017401340018002000c2b3800b007650240044003800a000c009400581d200640028063006e02c416e82d3017e3bdc06140058042003400b85e1000a0144012884b1ffa01940a9400d81b6004401e800d02560022006c001001a5022001c041003601ac001401b8082175c00d803f0ab6000402281c100163d5200dc23d01b5006603a80018002061200bc03d00210006000856300b2005c39c8002802f00340268969002e4fac0044017809a000435e856300ce005c232804b08f6010a00bc06919c1000635e8001004d001600c854f00a6087c002801700c609cc063800d01ae07443c78f731cce0a2c06c40178132005a002c05300c6006c092812f1b2a006c09280530032087c2a78273013e00cc00b80050516058c057401b801a014c00c821f00c609cc00e801b003e00b41db87110f1e3dcc145882b1b4100b600e809c803f09cc02980630032087c006801d0036153c145801f19ee342c0198017000a058a00fc54f0e2200b43ca874900fe020402a8d52803716246878daf1b62356409e801a803b014c00c821f04e609b42c4808a80330074029806304da04bc6ff801d025e175c00f826d1bf60a2c00e812f00a609cc13680351be200646b1403584da007409781251b210076029806304da00d4006801d00f100d6029806304e609b42c4800d00e6020c1458d23011234246938cfb1a42006601a8e65003102262c4897d011235446cb909d1b31022669c87430e8a3dcc3a780190189020e0318e571a56366c6b880350456) (ReplayFast.packedGroup 0 0x2003400b808e8003001c0008005001600bc348800910b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36535 : (runProg 6 (evenMask 217) (s36535,get4 s36535 0) p36535).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4481 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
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
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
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
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 33] [40] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 33] [40] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h12 h16 h22 h27 h30 h64 h76 h78 h87 h88 h90 h91 h104 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u40 := (R u104 Z2049 104)
  have u42 := (R u106 Z2155 106)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u105 := (R u109 (R u107 (R u106 Z2129 106) 107) 109)
  have good : Claims4 f s36535 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3682,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u87 Z969 87),Z4887,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u104 Z1983 104),(R Z5646 u90 90),(R u104 Z1983 104),(R u104 Z1983 104)⟩,⟨Z2776,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2776,Z2776⟩⟩,⟨⟨Z164,Z3883,Z164,Z164⟩,⟨(R Z1144 u88 88),(R Z5145 u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u43 Z2221 43),Z5745,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u106 Z2975 106),(R (R Z7617 u64 64) u128 128),(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩,⟨⟨(R u87 Z342 87),(R Z4436 u90 90),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R (R (R Z1462 u76 76) u90 90) u91 91),(R (R Z5251 u27 27) u91 91),(R (R (R Z1462 u76 76) u90 90) u91 91),(R (R (R Z1462 u76 76) u90 90) u91 91)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6722 u30 30),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3202⟩,⟨⟨(R u45 Z638 45),(R Z4752 u78 78),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨(R (R Z1677 u88 88) u128 128),(R (R (R Z5444 u22 22) u27 27) u91 91),(R (R Z1677 u88 88) u128 128),(R (R Z1677 u88 88) u128 128)⟩,⟨(R u113 Z2614 113),(R Z6992 u30 30),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3762,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1003,(R Z5065 u78 78),Z1003,Z1003⟩,⟨(R u104 Z2032 104),(R (R Z5664 u27 27) u91 91),(R u104 Z2032 104),(R u104 Z2032 104)⟩,⟨Z2804,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z2804,Z2804⟩⟩,⟨⟨(R u1 Z213 1),Z4040,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z5165 u78 78),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2242,Z5794,Z2242,Z2242⟩,⟨(R u107 Z3042 107),(R (R (R Z7672 u64 64) u88 88) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u104 Z383 104),(R (R Z4481 u27 27) u91 91),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1507,Z5275,Z1507,Z1507⟩,⟨(R u49 Z2491 49),Z6779,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3252⟩,⟨⟨(R Z748 u16 16),Z4773,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1784,(R Z5477 u22 22),Z1784,Z1784⟩,⟨Z2660,Z7088,Z2660,Z2660⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3817,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1035,(R (R (R (R Z5090 u22 22) u27 27) u78 78) u91 91),Z1035,Z1035⟩,⟨(R u104 Z2090 104),(R (R Z5684 u27 27) u91 91),(R u104 Z2090 104),(R u104 Z2090 104)⟩,⟨(R u87 Z2833 87),(R (R Z7425 u30 30) u88 88),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z265,(R Z4172 u78 78),Z265,Z265⟩,⟨(R (R Z1301 u90 90) u91 91),(R Z5189 u78 78),(R (R Z1301 u90 90) u91 91),(R (R Z1301 u90 90) u91 91)⟩,⟨(R u45 Z2301 45),Z5872,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3098,(R Z7739 u30 30),Z3098,Z3098⟩⟩,⟨⟨(R Z455 u105 105),(R (R Z4508 u27 27) u91 91),(R Z455 u105 105),(R Z455 u105 105)⟩,⟨Z1575,(R Z5341 u90 90),Z1575,Z1575⟩,⟨(R u113 Z2519 113),Z6840,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3339⟩,⟨⟨Z813,(R (R (R Z4826 u27 27) u90 90) u91 91),Z813,Z813⟩,⟨(R u104 Z1864 104),(R (R (R Z5589 u27 27) u90 90) u91 91),(R u104 Z1864 104),(R u104 Z1864 104)⟩,⟨Z2677,(R Z7184 u16 16),Z2677,Z2677⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3861,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1077,(R (R (R Z5127 u27 27) u78 78) u91 91),Z1077,Z1077⟩,⟨(R u106 Z2198 106),(R (R Z5706 u27 27) u91 91),(R u106 Z2198 106),(R u106 Z2198 106)⟩,⟨(R u49 Z2902 49),(R (R Z7488 u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z299 u78 78),Z4252,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R Z1330 u30 30),(R Z5218 u22 22),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u109 Z2326 109),(R (R (R Z6492 u64 64) u88 88) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 Z3141 109),(R (R Z7817 u64 64) u128 128),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R u12 Z573 12),Z4616,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R Z1621 u91 91),Z5373,(R Z1621 u91 91),(R Z1621 u91 91)⟩,⟨(R u113 Z2552 113),(R (R Z6916 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3393⟩,⟨⟨Z883,(R (R Z4845 u27 27) u91 91),Z883,Z883⟩,⟨(R u109 Z1924 109),(R Z5613 u90 90),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2734,(R (R (R Z7264 u30 30) u64 64) u128 128),Z2734,Z2734⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3688,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z991,Z4896,Z991,Z991⟩,⟨Z1988,(R Z5651 u90 90),Z1988,Z1988⟩,⟨Z2780,(R (R Z7333 u16 16) u88 88),Z2780,Z2780⟩⟩,⟨⟨Z186,(R (R Z3926 u27 27) u91 91),Z186,Z186⟩,⟨(R u87 Z1186 87),(R Z5149 u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u43 Z2225 43),Z5752,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u106 Z2986 106),(R (R Z7634 u30 30) u88 88),(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨Z348,(R Z4460 u90 90),Z348,Z348⟩,⟨Z1466,(R (R Z5256 u27 27) u91 91),Z1466,Z1466⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6733,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u109 Z663 109),(R Z4757 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R (R Z5449 u22 22) u27 27) u91 91),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2628,(R (R (R Z7008 u30 30) u64 64) u128 128),Z2628,Z2628⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3769,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1007,(R Z5070 u78 78),Z1007,Z1007⟩,⟨(R u104 Z2077 104),(R (R Z5669 u27 27) u91 91),(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨(R u87 Z2817 87),(R Z7389 u16 16),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u65 Z227 65),Z4048,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1219,(R Z5171 u78 78),Z1219,Z1219⟩,⟨(R u43 Z2250 43),Z5816,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3067,(R (R (R Z7687 u64 64) u88 88) u128 128),Z3067,Z3067⟩⟩,⟨⟨Z390,(R (R Z4488 u27 27) u91 91),Z390,Z390⟩,⟨Z1516,Z5288,Z1516,Z1516⟩,⟨(R u113 Z2507 113),Z6788,(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R Z3262 u128 128)⟩,⟨⟨Z753,Z4781,Z753,Z753⟩,⟨(R u107 Z1815 107),(R Z5485 u22 22),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2664,(R Z7128 u30 30),Z2664,Z2664⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3826,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1040 u88 88),(R (R Z5097 u22 22) u78 78),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u104 Z2094 104),(R (R Z5689 u27 27) u91 91),(R u104 Z2094 104),(R u104 Z2094 104)⟩,⟨Z2844,(R (R Z7443 u64 64) u128 128),Z2844,Z2844⟩⟩,⟨⟨(R Z272 u22 22),(R Z4176 u78 78),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R Z1306 u91 91),(R (R Z5196 u27 27) u91 91),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u45 Z2309 45),Z6072,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3102,(R (R Z7762 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R u12 Z470 12),Z4534,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R (R Z1593 u23 23) u27 27),(R (R Z5352 u27 27) u91 91),(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,⟨(R u49 Z2523 49),(R (R Z6862 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3357⟩,⟨⟨(R (R Z826 u76 76) u78 78),(R Z4831 u90 90),(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨(R u104 Z1875 104),(R (R (R Z5594 u27 27) u90 90) u91 91),(R u104 Z1875 104),(R u104 Z1875 104)⟩,⟨Z2681,(R (R Z7201 u64 64) u128 128),Z2681,Z2681⟩,Z3606⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3866,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1126,(R (R (R Z5131 u27 27) u78 78) u91 91),Z1126,Z1126⟩,⟨(R u106 (R Z2202 u105 105) 106),Z5720,(R u106 (R Z2202 u105 105) 106),(R u106 (R Z2202 u105 105) 106)⟩,⟨(R u113 Z2928 113),(R (R (R Z7511 u64 64) u88 88) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z321 u23 23),Z4294,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u12 Z1425 12),(R Z5237 u90 90),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2332 45),(R (R (R Z6597 u30 30) u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 Z3150 109),(R (R Z7845 u64 64) u128 128),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4648,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5379,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2556 113),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3418⟩,⟨⟨Z921,Z4850,Z921,Z921⟩,⟨Z1962,(R Z5622 u90 90),Z1962,Z1962⟩,⟨(R Z2756 u22 22),(R (R Z7286 u64 64) u128 128),(R Z2756 u22 22),(R Z2756 u22 22)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3733,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z995,Z4903,Z995,Z995⟩,⟨Z2012,(R (R Z5655 u27 27) u91 91),Z2012,Z2012⟩,⟨Z2784,(R (R Z7340 u16 16) u88 88),Z2784,Z2784⟩⟩,⟨⟨(R Z191 u76 76),(R (R Z4001 u27 27) u91 91),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u87 Z1190 87),(R Z5154 u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u107 Z2230 107),Z5766,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u43 Z3005 43),(R (R (R Z7651 u64 64) u88 88) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z359,(R Z4468 u90 90),Z359,Z359⟩,⟨(R Z1491 u30 30),Z5264,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R (R Z2456 u40 40) u64 64),(R (R Z6747 u64 64) u128 128),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,(R Z3210 u128 128)⟩,⟨⟨(R Z693 u16 16),(R Z4761 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1755 u42 42),(R (R (R Z5453 u22 22) u27 27) u91 91),(R Z1755 u42 42),(R Z1755 u42 42)⟩,⟨Z2645,(R Z7053 u16 16),Z2645,Z2645⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3794,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1018,(R Z5078 u78 78),Z1018,Z1018⟩,⟨(R u104 Z2081 104),(R (R Z5673 u27 27) u91 91),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u87 Z2822 87),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z4141 u27 27) u78 78) u91 91),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1223 u22 22) u23 23),(R Z5176 u78 78),(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨(R u107 (R u106 Z2270 106) 107),Z5848,(R u107 (R u106 Z2270 106) 107),(R u107 (R u106 Z2270 106) 107)⟩,⟨(R Z3077 u64 64),(R (R (R Z7704 u30 30) u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4498 u27 27) u91 91),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1549,Z5296,Z1549,Z1549⟩,⟨(R u113 Z2511 113),Z6796,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3319⟩,⟨⟨Z762,Z4791,Z762,Z762⟩,⟨Z1833,(R Z5500 u22 22),Z1833,Z1833⟩,⟨Z2669,Z7164,Z2669,Z2669⟩,Z3547⟩⟩,⟨⟨⟨Z87,Z3830,Z87,Z87⟩,⟨(R (R Z1064 u22 22) u23 23),(R (R (R (R Z5115 u27 27) u78 78) u90 90) u91 91),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨(R u104 Z2098 104),(R (R Z5698 u27 27) u91 91),(R u104 Z2098 104),(R u104 Z2098 104)⟩,⟨(R (R Z2864 u40 40) u64 64),(R Z7459 u30 30),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨Z285,(R (R Z4208 u27 27) u91 91),Z285,Z285⟩,⟨Z1315,Z5204,Z1315,Z1315⟩,⟨(R u109 Z2313 109),(R (R Z6099 u64 64) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u45 Z3108 45),(R (R (R Z7775 u30 30) u64 64) u128 128),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),Z4556,(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨Z1602,(R (R Z5359 u27 27) u91 91),Z1602,Z1602⟩,⟨(R u49 Z2527 49),Z6886,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3375⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4836 u90 90),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u104 Z1881 104),(R Z5599 u90 90),(R u104 Z1881 104),(R u104 Z1881 104)⟩,⟨(R u113 Z2708 113),(R (R Z7229 u30 30) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3875,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1130,(R (R (R Z5136 u27 27) u78 78) u91 91),Z1130,Z1130⟩,⟨(R u106 (R Z2206 u105 105) 106),Z5725,(R u106 (R Z2206 u105 105) 106),(R u106 (R Z2206 u105 105) 106)⟩,⟨Z2946,(R (R (R Z7538 u30 30) u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z328,(R (R (R Z4322 u22 22) u27 27) u91 91),Z328,Z328⟩,⟨(R u12 Z1429 12),(R Z5243 u90 90),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u45 Z2339 45),(R (R Z6649 u64 64) u128 128),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3179 u64 64),(R (R Z7851 u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z618,Z4700,Z618,Z618⟩,⟨Z1652,Z5413,Z1652,Z1652⟩,⟨(R u49 Z2579 49),Z6943,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3436⟩,⟨⟨Z932,Z4858,Z932,Z932⟩,⟨(R u104 Z1970 104),(R Z5629 u90 90),(R u104 Z1970 104),(R u104 Z1970 104)⟩,⟨Z2764,(R Z7293 u16 16),Z2764,Z2764⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3758,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z999,(R (R (R Z5061 u27 27) u78 78) u91 91),Z999,Z999⟩,⟨(R Z2021 u40 40),(R (R Z5660 u27 27) u91 91),(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨Z2789,(R (R Z7353 u16 16) u30 30),Z2789,Z2789⟩⟩,⟨⟨(R u1 Z195 1),Z4006,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1194 87),(R Z5158 u78 78),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u107 Z2238 107),Z5780,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3028 107),(R Z7662 u88 88),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R (R Z4474 u27 27) u91 91),(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨Z1498,Z5268,Z1498,Z1498⟩,⟨(R u104 Z2476 104),(R (R Z6767 u16 16) u88 88),(R u104 Z2476 104),(R u104 Z2476 104)⟩,(R Z3235 u64 64)⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z4767 u78 78),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u106 Z1772 106),(R Z5460 u22 22),(R u106 Z1772 106),(R u106 Z1772 106)⟩,⟨Z2650,Z7075,Z2650,Z2650⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3810,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1025,(R Z5085 u78 78),Z1025,Z1025⟩,⟨(R u104 Z2086 104),(R (R Z5678 u27 27) u91 91),(R u104 Z2086 104),(R u104 Z2086 104)⟩,⟨(R u87 Z2829 87),Z7406,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z249,(R Z4146 u78 78),Z249,Z249⟩,⟨(R Z1227 u22 22),(R Z5185 u78 78),(R Z1227 u22 22),(R Z1227 u22 22)⟩,⟨(R u107 Z2276 107),Z5864,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3087,(R (R Z7732 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4502 u27 27) u91 91),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1568 u78 78) u90 90),Z5311,(R (R Z1568 u78 78) u90 90),(R (R Z1568 u78 78) u90 90)⟩,⟨(R u113 Z2515 113),(R Z6824 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3326⟩,⟨⟨Z775,(R Z4802 u22 22),Z775,Z775⟩,⟨(R Z1858 u40 40),(R Z5505 u22 22),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨Z2673,(R Z7174 u16 16),Z2673,Z2673⟩,Z3560⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3854,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z1070 87),(R (R Z5122 u78 78) u90 90),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z5702 u27 27) u91 91),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u104 Z2872 104),(R (R Z7473 u64 64) u128 128),(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨(R Z295 u78 78),Z4224,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1322,(R Z5213 u22 22),Z1322,Z1322⟩,⟨(R u109 Z2319 109),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u45 Z3121 45),(R (R (R Z7795 u30 30) u64 64) u128 128),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u43 (R u12 Z521 12) 43),Z4582,(R u43 (R u12 Z521 12) 43),(R u43 (R u12 Z521 12) 43)⟩,⟨(R u87 Z1612 87),Z5366,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u49 Z2532 49),Z6898,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3385⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4840 u27 27) u91 91),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u45 Z1892 45),(R Z5604 u90 90),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2718 113),(R (R Z7247 u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3879,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1140,(R Z5140 u78 78),Z1140,Z1140⟩,⟨(R u43 Z2214 43),Z5736,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2959,(R (R (R Z7577 u64 64) u88 88) u128 128),Z2959,Z2959⟩⟩,⟨⟨(R u87 Z334 87),(R (R (R Z4422 u27 27) u90 90) u91 91),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u12 Z1433 12),(R (R Z5247 u27 27) u91 91),(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R Z6715 u16 16),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R u45 Z628 45),Z4724,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R Z1672 u88 88),(R (R Z5439 u22 22) u90 90),(R Z1672 u88 88),(R Z1672 u88 88)⟩,⟨(R u113 Z2604 113),(R (R Z6970 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3452⟩,⟨⟨(R (R Z958 u23 23) u27 27),Z4865,(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1976,(R Z5636 u90 90),Z1976,Z1976⟩,⟨Z2771,(R Z7297 u16 16),Z2771,Z2771⟩,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3683,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z986 u91 91),Z4888,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u104 Z1984 104),(R Z5648 u90 90),(R u104 Z1984 104),(R u104 Z1984 104)⟩,⟨Z2777,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2777,Z2777⟩⟩,⟨⟨Z173,Z3884,Z173,Z173⟩,⟨(R Z1145 u88 88),(R Z5146 u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u43 Z2222 43),Z5748,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u106 Z2978 106),(R (R Z7626 u64 64) u128 128),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u87 Z343 87),(R Z4440 u90 90),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R (R (R Z1463 u76 76) u90 90) u91 91),(R (R Z5253 u27 27) u91 91),(R (R (R Z1463 u76 76) u90 90) u91 91),(R (R (R Z1463 u76 76) u90 90) u91 91)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6724,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3203⟩,⟨⟨(R u109 Z657 109),(R (R Z4753 u22 22) u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1678,(R (R (R Z5445 u22 22) u27 27) u91 91),Z1678,Z1678⟩,⟨(R u113 Z2616 113),(R (R Z7000 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3763,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1004,(R Z5066 u78 78),Z1004,Z1004⟩,⟨Z2038,(R (R Z5665 u27 27) u91 91),Z2038,Z2038⟩,⟨(R Z2809 u23 23),(R (R (R Z7376 u16 16) u64 64) u128 128),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u65 Z221 65),Z4044,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R u87 Z1199 87) u88 88),(R Z5168 u78 78),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R u43 Z2247 43),Z5799,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3047 u91 91),(R (R (R Z7681 u64 64) u88 88) u128 128),(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩,⟨⟨Z384,(R (R Z4482 u27 27) u91 91),Z384,Z384⟩,⟨Z1513,Z5276,Z1513,Z1513⟩,⟨(R u49 Z2495 49),(R Z6781 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R Z3258 u128 128)⟩,⟨⟨(R Z749 u16 16),Z4775,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u43 Z1789 43),(R Z5478 u22 22),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2661,(R (R Z7106 u64 64) u128 128),Z2661,Z2661⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3818,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1036 u88 88),(R (R Z5093 u22 22) u78 78),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u104 Z2091 104),(R (R Z5685 u27 27) u91 91),(R u104 Z2091 104),(R u104 Z2091 104)⟩,⟨Z2834,(R Z7429 u88 88),Z2834,Z2834⟩⟩,⟨⟨(R Z268 u22 22),(R Z4173 u78 78),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R (R Z1302 u90 90) u91 91),(R Z5190 u78 78),(R (R Z1302 u90 90) u91 91),(R (R Z1302 u90 90) u91 91)⟩,⟨(R u45 Z2306 45),Z5953,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3099 u128 128),(R (R (R Z7740 u30 30) u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z459,(R (R Z4512 u27 27) u91 91),Z459,Z459⟩,⟨Z1576,(R Z5343 u90 90),Z1576,Z1576⟩,⟨(R u113 Z2520 113),Z6843,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3351⟩,⟨⟨Z823,(R Z4827 u90 90),Z823,Z823⟩,⟨Z1866,(R (R (R Z5590 u27 27) u90 90) u91 91),Z1866,Z1866⟩,⟨Z2678,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2678,Z2678⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3862,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u87 Z1082 87),(R (R (R Z5128 u27 27) u78 78) u91 91),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u106 Z2199 106),(R (R Z5707 u27 27) u91 91),(R u106 Z2199 106),(R u106 Z2199 106)⟩,⟨(R u49 Z2908 49),(R (R Z7500 u64 64) u128 128),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z300,(R Z4264 u90 90),Z300,Z300⟩,⟨(R Z1333 u30 30),(R Z5221 u22 22),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u109 Z2327 109),(R (R Z6532 u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u109 Z3143 109),(R (R Z7826 u64 64) u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u12 Z579 12),Z4632,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1625,Z5374,Z1625,Z1625⟩,⟨(R u113 Z2553 113),(R Z6917 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3394⟩,⟨⟨(R Z904 u22 22),(R (R Z4846 u27 27) u91 91),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u109 Z1925 109),(R Z5615 u90 90),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2742,Z7270,Z2742,Z2742⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3716,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z992,Z4899,Z992,Z992⟩,⟨Z1994,(R Z5652 u90 90),Z1994,Z1994⟩,⟨Z2781,(R (R (R Z7334 u16 16) u30 30) u88 88),Z2781,Z2781⟩⟩,⟨⟨(R Z188 u76 76),Z3942,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u87 Z1187 87),(R Z5150 u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u107 Z2227 107),Z5753,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u106 Z2989 106),(R (R (R Z7642 u64 64) u88 88) u128 128),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z353,(R Z4464 u90 90),Z353,Z353⟩,⟨Z1477,(R (R Z5257 u27 27) u91 91),Z1477,Z1477⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6734,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u109 Z664 109),(R Z4758 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R (R Z5450 u22 22) u27 27) u91 91),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2633,(R (R Z7030 u64 64) u128 128),Z2633,Z2633⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3773,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1008,(R Z5071 u78 78),Z1008,Z1008⟩,⟨(R u104 Z2078 104),(R (R Z5670 u27 27) u91 91),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨Z2818,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R u65 Z231 65),(R Z4122 u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1220,(R Z5173 u78 78),Z1220,Z1220⟩,⟨(R u43 (R u12 Z2251 12) 43),Z5821,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨(R Z3073 u64 64),(R Z7688 u30 30),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u104 Z392 104),(R (R Z4494 u27 27) u91 91),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1517,Z5289,Z1517,Z1517⟩,⟨(R u113 Z2508 113),Z6790,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3263⟩,⟨⟨Z755,Z4782,Z755,Z755⟩,⟨(R u107 Z1818 107),(R Z5487 u22 22),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2665,(R (R Z7136 u64 64) u128 128),Z2665,Z2665⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3827,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1041 u88 88),(R (R Z5098 u22 22) u78 78),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u104 Z2095 104),(R (R Z5690 u27 27) u91 91),(R u104 Z2095 104),(R u104 Z2095 104)⟩,⟨Z2847,(R Z7444 u30 30),Z2847,Z2847⟩⟩,⟨⟨(R Z273 u22 22),(R Z4180 u78 78),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1309,Z5198,Z1309,Z1309⟩,⟨(R u45 Z2310 45),Z6073,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3103 u128 128),(R (R Z7765 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u12 Z471 12),Z4536,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R (R Z1598 u23 23) u27 27),(R (R Z5353 u27 27) u91 91),(R (R Z1598 u23 23) u27 27),(R (R Z1598 u23 23) u27 27)⟩,⟨(R u49 Z2524 49),(R (R Z6880 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3359⟩,⟨⟨(R Z827 u78 78),(R Z4833 u90 90),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u104 Z1876 104),(R (R (R Z5595 u27 27) u90 90) u91 91),(R u104 Z1876 104),(R u104 Z1876 104)⟩,⟨(R u49 Z2682 49),(R Z7218 u30 30),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3868,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1127,(R (R (R Z5133 u27 27) u78 78) u91 91),Z1127,Z1127⟩,⟨(R u106 (R Z2203 u105 105) 106),Z5722,(R u106 (R Z2203 u105 105) 106),(R u106 (R Z2203 u105 105) 106)⟩,⟨(R u113 Z2934 113),Z7526,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z323 u23 23),Z4299,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1426,(R Z5238 u90 90),Z1426,Z1426⟩,⟨(R u45 Z2333 45),(R (R (R Z6599 u30 30) u64 64) u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u109 Z3151 109),(R (R Z7847 u64 64) u128 128),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u12 Z589 12),Z4666,(R u12 Z589 12),(R u12 Z589 12)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5381,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2557 113),Z6932,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3432⟩,⟨⟨Z922,Z4854,Z922,Z922⟩,⟨(R Z1964 u40 40),(R Z5623 u90 90),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨(R Z2757 u22 22),(R (R Z7289 u64 64) u128 128),(R Z2757 u22 22),(R Z2757 u22 22)⟩,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3735,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z996,(R Z5057 u78 78),Z996,Z996⟩,⟨(R Z2017 u40 40),(R (R Z5656 u27 27) u91 91),(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z2785,(R (R (R (R Z7342 u16 16) u64 64) u88 88) u128 128),Z2785,Z2785⟩⟩,⟨⟨(R Z192 u76 76),(R (R Z4002 u27 27) u91 91),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u87 Z1191 87),(R Z5155 u78 78),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u107 Z2235 107),Z5769,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u43 Z3007 43),(R (R Z7653 u30 30) u88 88),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z365,(R (R Z4470 u27 27) u91 91),Z365,Z365⟩,⟨Z1493,Z5265,Z1493,Z1493⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z6748 u16 16),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,Z3211⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z4764 u78 78),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R Z1756 u42 42),(R Z5455 u22 22),(R Z1756 u42 42),(R Z1756 u42 42)⟩,⟨Z2646,(R (R Z7056 u16 16) u88 88),Z2646,Z2646⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3795,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1019,(R Z5079 u78 78),Z1019,Z1019⟩,⟨(R u104 Z2083 104),(R (R Z5675 u27 27) u91 91),(R u104 Z2083 104),(R u104 Z2083 104)⟩,⟨(R u87 Z2823 87),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4142 u27 27) u78 78) u91 91),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1224 u22 22) u23 23),(R Z5177 u78 78),(R (R Z1224 u22 22) u23 23),(R (R Z1224 u22 22) u23 23)⟩,⟨(R u107 (R u106 Z2271 106) 107),Z5850,(R u107 (R u106 Z2271 106) 107),(R u107 (R u106 Z2271 106) 107)⟩,⟨(R Z3078 u64 64),(R (R Z7711 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4499 u27 27) u91 91),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1554,Z5297,Z1554,Z1554⟩,⟨(R u113 Z2512 113),Z6801,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3321⟩,⟨⟨Z772,Z4794,Z772,Z772⟩,⟨Z1837,(R Z5502 u22 22),Z1837,Z1837⟩,⟨Z2670,(R (R Z7166 u64 64) u128 128),Z2670,Z2670⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3831,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1065 u22 22) u23 23),(R (R Z5117 u78 78) u90 90),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨(R u104 Z2099 104),(R (R Z5699 u27 27) u91 91),(R u104 Z2099 104),(R u104 Z2099 104)⟩,⟨(R (R Z2865 u40 40) u64 64),(R (R (R Z7460 u30 30) u64 64) u128 128),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨Z289,Z4212,Z289,Z289⟩,⟨Z1316,(R (R Z5209 u22 22) u90 90),Z1316,Z1316⟩,⟨(R u109 Z2315 109),(R (R Z6232 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 Z3111 45),(R (R (R Z7781 u30 30) u64 64) u128 128),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z512,Z4572,Z512,Z512⟩,⟨(R u87 Z1606 87),(R (R Z5360 u27 27) u91 91),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u49 Z2528 49),Z6887,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3378⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4837 u90 90),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u104 Z1882 104),(R Z5600 u90 90),(R u104 Z1882 104),(R u104 Z1882 104)⟩,⟨(R u113 Z2712 113),(R (R (R Z7237 u64 64) u88 88) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3876,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨Z1131,(R (R (R Z5137 u27 27) u78 78) u91 91),Z1131,Z1131⟩,⟨(R u43 Z2210 43),Z5730,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2947,(R (R Z7551 u64 64) u128 128),Z2947,Z2947⟩⟩,⟨⟨(R u87 Z329 87),(R (R (R Z4324 u22 22) u27 27) u91 91),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u12 Z1430 12),(R Z5244 u90 90),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R (R Z6688 u64 64) u128 128),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u45 Z622 45),Z4704,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1654,(R (R (R (R Z5431 u22 22) u27 27) u90 90) u91 91),Z1654,Z1654⟩,⟨(R u49 Z2588 49),(R (R Z6945 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3437⟩,⟨⟨(R Z933 u90 90),Z4859,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u104 Z1972 104),(R Z5630 u90 90),(R u104 Z1972 104),(R u104 Z1972 104)⟩,⟨Z2768,(R Z7294 u16 16),Z2768,Z2768⟩,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3759,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1000,(R Z5062 u78 78),Z1000,Z1000⟩,⟨Z2022,(R (R Z5661 u27 27) u91 91),Z2022,Z2022⟩,⟨Z2792,(R Z7357 u16 16),Z2792,Z2792⟩⟩,⟨⟨(R u1 Z200 1),Z4010,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R u87 Z1195 87) u88 88),(R Z5161 u78 78),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R u107 Z2239 107),Z5781,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3031 107),(R Z7663 u88 88),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R (R Z4475 u27 27) u91 91),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1499,Z5270,Z1499,Z1499⟩,⟨(R u104 Z2479 104),(R (R Z6770 u16 16) u30 30),(R u104 Z2479 104),(R u104 Z2479 104)⟩,(R Z3236 u64 64)⟩,⟨⟨Z724,Z4768,Z724,Z724⟩,⟨(R u106 Z1774 106),(R Z5461 u22 22),(R u106 Z1774 106),(R u106 Z1774 106)⟩,⟨Z2651,Z7079,Z2651,Z2651⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3811,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1029,(R Z5086 u78 78),Z1029,Z1029⟩,⟨(R u104 Z2087 104),(R (R Z5679 u27 27) u91 91),(R u104 Z2087 104),(R u104 Z2087 104)⟩,⟨Z2830,(R (R Z7410 u64 64) u128 128),Z2830,Z2830⟩⟩,⟨⟨Z256,(R Z4148 u78 78),Z256,Z256⟩,⟨Z1254,(R Z5186 u78 78),Z1254,Z1254⟩,⟨(R u45 Z2298 45),Z5866,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3092,(R Z7733 u30 30),Z3092,Z3092⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4503 u27 27) u91 91),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1570 u78 78) u90 90),Z5312,(R (R Z1570 u78 78) u90 90),(R (R Z1570 u78 78) u90 90)⟩,⟨(R u113 Z2516 113),(R (R (R Z6828 u64 64) u88 88) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3327⟩,⟨⟨Z776,(R Z4809 u22 22),Z776,Z776⟩,⟨(R Z1859 u40 40),(R Z5507 u22 22),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨Z2674,(R Z7175 u16 16),Z2674,Z2674⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3858,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z1071 87),(R (R Z5123 u78 78) u90 90),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z5703 u27 27) u91 91),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u104 Z2878 104),(R (R Z7482 u64 64) u128 128),(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨Z296,Z4242,Z296,Z296⟩,⟨Z1323,(R Z5214 u22 22),Z1323,Z1323⟩,⟨(R u109 Z2320 109),(R (R Z6348 u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 Z3134 109),(R (R (R Z7796 u30 30) u64 64) u128 128),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u107 Z551 107),Z4592,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u87 Z1613 87),Z5368,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u113 Z2549 113),(R (R Z6900 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3386⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4841 u27 27) u91 91),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u45 Z1898 45),(R Z5606 u90 90),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2719 113),(R Z7248 u30 30),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3880,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1141,(R Z5141 u78 78),Z1141,Z1141⟩,⟨(R u43 Z2216 43),Z5737,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2964,(R (R Z7587 u64 64) u128 128),Z2964,Z2964⟩⟩,⟨⟨Z335,(R (R (R Z4423 u27 27) u90 90) u91 91),Z335,Z335⟩,⟨Z1457,(R (R Z5248 u27 27) u91 91),Z1457,Z1457⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6716,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,Z3189⟩,⟨⟨(R u45 Z631 45),Z4728,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R (R Z1673 u88 88) u128 128),(R (R Z5440 u22 22) u90 90),(R (R Z1673 u88 88) u128 128),(R (R Z1673 u88 88) u128 128)⟩,⟨(R u113 Z2605 113),(R Z6975 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3454⟩,⟨⟨(R Z959 u23 23),Z4874,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u104 Z1980 104),(R Z5637 u90 90),(R u104 Z1980 104),(R u104 Z1980 104)⟩,⟨Z2773,(R Z7300 u16 16),Z2773,Z2773⟩,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3684,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z989,Z4894,Z989,Z989⟩,⟨(R u104 Z1985 104),(R Z5649 u90 90),(R u104 Z1985 104),(R u104 Z1985 104)⟩,⟨Z2778,(R Z7325 u16 16),Z2778,Z2778⟩⟩,⟨⟨Z179,Z3885,Z179,Z179⟩,⟨(R Z1147 u88 88),(R Z5147 u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u43 Z2223 43),Z5750,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2983,(R (R Z7629 u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨(R u87 Z345 87),(R Z4452 u90 90),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R (R Z1464 u76 76) u91 91),(R (R Z5254 u27 27) u91 91),(R (R Z1464 u76 76) u91 91),(R (R Z1464 u76 76) u91 91)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6730 u64 64) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3204⟩,⟨⟨(R u109 Z659 109),(R (R Z4755 u78 78) u90 90),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R (R Z5446 u22 22) u27 27) u91 91),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2617 113),(R Z7002 u30 30),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3764,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1005,(R Z5068 u78 78),Z1005,Z1005⟩,⟨Z2048,(R (R Z5667 u27 27) u91 91),Z2048,Z2048⟩,⟨(R Z2810 u23 23),(R (R (R Z7382 u16 16) u64 64) u128 128),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u65 Z225 65),Z4045,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1200 87),(R Z5169 u78 78),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u43 Z2248 43),Z5800,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3052,(R (R (R Z7684 u64 64) u88 88) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u104 Z386 104),(R (R Z4483 u27 27) u91 91),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1514,Z5282,Z1514,Z1514⟩,⟨(R u49 Z2505 49),Z6783,(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R Z3260 u128 128)⟩,⟨⟨Z750,Z4777,Z750,Z750⟩,⟨(R u43 Z1801 43),(R Z5480 u22 22),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2662,(R (R Z7109 u30 30) u88 88),Z2662,Z2662⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3823,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1037 u88 88),(R (R Z5094 u22 22) u78 78),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u104 Z2092 104),(R (R Z5686 u27 27) u91 91),(R u104 Z2092 104),(R u104 Z2092 104)⟩,⟨Z2840,(R (R (R Z7433 u64 64) u88 88) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R Z270 u22 22),(R Z4174 u78 78),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R (R Z1304 u90 90) u91 91),(R Z5191 u78 78),(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,⟨(R u45 Z2307 45),Z6000,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3100 u128 128),(R (R Z7747 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u12 Z460 12),Z4524,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1582,(R Z5347 u90 90),Z1582,Z1582⟩,⟨(R u113 Z2521 113),(R (R Z6847 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3352⟩,⟨⟨(R (R Z824 u76 76) u78 78),(R Z4829 u90 90),(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨Z1873,(R (R (R Z5591 u27 27) u90 90) u91 91),Z1873,Z1873⟩,⟨Z2679,(R Z7193 u30 30),Z2679,Z2679⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3863,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z1083 87),(R (R (R Z5129 u27 27) u78 78) u91 91),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u106 Z2200 106),Z5715,(R u106 Z2200 106),(R u106 Z2200 106)⟩,⟨(R u113 Z2921 113),(R Z7502 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z304,(R (R Z4268 u27 27) u91 91),Z304,Z304⟩,⟨Z1413,(R (R (R Z5235 u27 27) u90 90) u91 91),Z1413,Z1413⟩,⟨(R u109 (R Z2328 u105 105) 109),(R (R Z6565 u64 64) u128 128),(R u109 (R Z2328 u105 105) 109),(R u109 (R Z2328 u105 105) 109)⟩,⟨(R u109 Z3145 109),(R (R Z7829 u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4640,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1630,Z5377,Z1630,Z1630⟩,⟨(R u113 Z2554 113),(R (R Z6920 u16 16) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3395⟩,⟨⟨(R Z906 u22 22),(R (R Z4847 u27 27) u91 91),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1939,(R Z5617 u90 90),Z1939,Z1939⟩,⟨Z2748,(R (R Z7271 u64 64) u128 128),Z2748,Z2748⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3719,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z993,Z4900,Z993,Z993⟩,⟨Z1996,(R (R Z5653 u27 27) u91 91),Z1996,Z1996⟩,⟨Z2782,(R (R Z7338 u16 16) u88 88),Z2782,Z2782⟩⟩,⟨⟨(R Z189 u76 76),Z3962,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u87 Z1188 87),(R Z5152 u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u107 Z2228 107),Z5754,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z2994 u90 90),(R (R Z7643 u30 30) u88 88),(R Z2994 u90 90),(R Z2994 u90 90)⟩⟩,⟨⟨Z354,(R Z4465 u90 90),Z354,Z354⟩,⟨(R Z1489 u30 30),Z5259,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6739 u30 30),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R Z3208 u128 128)⟩,⟨⟨(R Z665 u78 78),(R Z4759 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1731,(R (R (R Z5451 u22 22) u27 27) u91 91),Z1731,Z1731⟩,⟨Z2636,(R (R Z7033 u64 64) u128 128),Z2636,Z2636⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3774,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1009,(R Z5072 u78 78),Z1009,Z1009⟩,⟨(R u104 Z2079 104),(R (R Z5671 u27 27) u91 91),(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R u87 Z2820 87),(R Z7392 u16 16),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4126 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1221,(R Z5174 u78 78),Z1221,Z1221⟩,⟨(R u43 (R u12 Z2252 12) 43),Z5830,(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨(R Z3074 u64 64),(R (R Z7696 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u104 Z394 104),(R (R Z4496 u27 27) u91 91),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1518,Z5290,Z1518,Z1518⟩,⟨(R u113 Z2509 113),(R (R Z6792 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3317⟩,⟨⟨Z756,(R Z4786 u90 90),Z756,Z756⟩,⟨(R u107 Z1819 107),(R Z5493 u22 22),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2667,(R (R (R Z7144 u30 30) u64 64) u128 128),Z2667,Z2667⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3828,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1042,(R (R Z5099 u22 22) u78 78),Z1042,Z1042⟩,⟨(R u104 Z2096 104),(R (R Z5691 u27 27) u91 91),(R u104 Z2096 104),(R u104 Z2096 104)⟩,⟨Z2853,Z7448,Z2853,Z2853⟩⟩,⟨⟨Z276,(R Z4184 u78 78),Z276,Z276⟩,⟨Z1310,Z5199,Z1310,Z1310⟩,⟨(R u45 Z2311 45),Z6085,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3104 u128 128),(R (R Z7767 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z476,Z4546,Z476,Z476⟩,⟨(R u87 Z1600 87),(R (R Z5354 u27 27) u91 91),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u49 Z2525 49),(R (R Z6882 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3372⟩,⟨⟨(R Z828 u76 76),(R Z4834 u90 90),(R Z828 u76 76),(R Z828 u76 76)⟩,⟨Z1877,(R (R (R Z5596 u27 27) u90 90) u91 91),Z1877,Z1877⟩,⟨(R u49 Z2688 49),Z7225,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3613⟩⟩,⟨⟨⟨Z139,Z3873,Z139,Z139⟩,⟨Z1128,(R (R (R Z5134 u27 27) u78 78) u91 91),Z1128,Z1128⟩,⟨(R u106 (R Z2204 u105 105) 106),Z5723,(R u106 (R Z2204 u105 105) 106),(R u106 (R Z2204 u105 105) 106)⟩,⟨(R u113 Z2937 113),(R (R Z7530 u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z324 u23 23),Z4308,(R Z324 u23 23),(R Z324 u23 23)⟩,⟨(R u12 Z1427 12),(R Z5239 u90 90),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u45 Z2337 45),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3158,(R (R Z7848 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4696,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5408,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2558 113),Z6939,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3433⟩,⟨⟨(R Z930 u90 90),Z4856,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R Z1965 u40 40),(R Z5624 u90 90),(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨(R Z2759 u22 22),(R (R Z7291 u64 64) u128 128),(R Z2759 u22 22),(R Z2759 u22 22)⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3739,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z997,(R (R Z5058 u22 22) u78 78),Z997,Z997⟩,⟨(R Z2018 u40 40),(R (R Z5658 u27 27) u91 91),(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z2786,(R Z7343 u16 16),Z2786,Z2786⟩⟩,⟨⟨(R Z193 u76 76),(R (R Z4003 u27 27) u91 91),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u87 Z1192 87),(R Z5156 u78 78),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u107 Z2236 107),Z5772,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u43 Z3011 43),(R (R Z7655 u30 30) u88 88),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R (R Z4472 u27 27) u91 91),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1495,Z5266,Z1495,Z1495⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6763 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R Z3232 u64 64)⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z4765 u78 78),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u106 Z1768 106),(R Z5456 u22 22),(R u106 Z1768 106),(R u106 Z1768 106)⟩,⟨Z2647,(R Z7065 u16 16),Z2647,Z2647⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3799,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1023,(R Z5083 u78 78),Z1023,Z1023⟩,⟨(R u104 Z2084 104),(R (R Z5676 u27 27) u91 91),(R u104 Z2084 104),(R u104 Z2084 104)⟩,⟨Z2827,(R Z7399 u88 88),Z2827,Z2827⟩⟩,⟨⟨Z244,(R (R (R Z4143 u27 27) u78 78) u91 91),Z244,Z244⟩,⟨(R (R Z1225 u22 22) u23 23),(R Z5183 u78 78),(R (R Z1225 u22 22) u23 23),(R (R Z1225 u22 22) u23 23)⟩,⟨(R u107 Z2273 107),Z5852,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3080,(R (R Z7726 u64 64) u128 128),Z3080,Z3080⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4500 u27 27) u91 91),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1560,Z5307,Z1560,Z1560⟩,⟨(R u113 Z2513 113),(R Z6819 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3322⟩,⟨⟨Z773,Z4795,Z773,Z773⟩,⟨Z1847,(R Z5503 u22 22),Z1847,Z1847⟩,⟨Z2671,(R (R Z7169 u64 64) u128 128),Z2671,Z2671⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3842,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1067 u22 22),(R (R Z5118 u78 78) u90 90),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R u104 Z2100 104),(R (R Z5700 u27 27) u91 91),(R u104 Z2100 104),(R u104 Z2100 104)⟩,⟨Z2867,(R (R Z7467 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨Z292,Z4214,Z292,Z292⟩,⟨Z1317,(R (R (R Z5210 u22 22) u27 27) u91 91),Z1317,Z1317⟩,⟨(R u109 Z2316 109),(R (R Z6257 u16 16) u30 30),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 Z3113 45),(R (R (R Z7790 u30 30) u64 64) u128 128),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u43 (R u12 Z516 12) 43),Z4574,(R u43 (R u12 Z516 12) 43),(R u43 (R u12 Z516 12) 43)⟩,⟨(R u87 Z1607 87),(R (R Z5361 u27 27) u91 91),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u49 Z2529 49),(R Z6889 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3380⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4838 u27 27) u91 91),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1887,(R Z5601 u90 90),Z1887,Z1887⟩,⟨(R u113 Z2713 113),(R Z7239 u30 30),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3877,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1138,(R Z5138 u78 78),Z1138,Z1138⟩,⟨(R u43 Z2212 43),Z5731,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2953,(R (R Z7560 u64 64) u128 128),Z2953,Z2953⟩⟩,⟨⟨Z331,(R Z4360 u22 22),Z331,Z331⟩,⟨Z1431,(R Z5245 u90 90),Z1431,Z1431⟩,⟨(R u109 Z2357 109),(R (R Z6708 u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R u45 Z625 45),Z4708,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1657,(R (R Z5432 u22 22) u90 90),Z1657,Z1657⟩,⟨(R u113 Z2602 113),(R Z6950 u30 30),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3439⟩,⟨⟨(R Z934 u90 90),Z4863,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u104 Z1973 104),(R Z5631 u90 90),(R u104 Z1973 104),(R u104 Z1973 104)⟩,⟨Z2769,(R (R Z7295 u16 16) u88 88),Z2769,Z2769⟩,Z3660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3760,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1001,(R Z5063 u78 78),Z1001,Z1001⟩,⟨(R u104 Z2025 104),(R (R Z5662 u27 27) u91 91),(R u104 Z2025 104),(R u104 Z2025 104)⟩,⟨Z2795,(R Z7360 u16 16),Z2795,Z2795⟩⟩,⟨⟨(R u1 Z206 1),Z4012,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R u87 Z1196 87) u88 88),(R Z5163 u78 78),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R u107 Z2240 107),Z5784,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3033 107),(R Z7664 u88 88),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z380,(R (R Z4476 u27 27) u91 91),Z380,Z380⟩,⟨Z1504,Z5272,Z1504,Z1504⟩,⟨(R Z2484 u128 128),(R Z6774 u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3237⟩,⟨⟨(R Z746 u16 16),(R Z4771 u90 90),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u106 Z1775 106),(R Z5463 u22 22),(R u106 Z1775 106),(R u106 Z1775 106)⟩,⟨Z2652,(R (R Z7081 u64 64) u128 128),Z2652,Z2652⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3813,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1030,(R Z5087 u78 78),Z1030,Z1030⟩,⟨(R u104 Z2088 104),(R (R Z5682 u27 27) u91 91),(R u104 Z2088 104),(R u104 Z2088 104)⟩,⟨(R u87 Z2831 87),(R (R Z7422 u64 64) u128 128),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z258,(R Z4156 u78 78),Z258,Z258⟩,⟨Z1260,(R Z5187 u78 78),Z1260,Z1260⟩,⟨(R u45 Z2299 45),Z5868,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3093,(R Z7734 u30 30),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4504 u27 27) u91 91),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1571 u78 78) u90 90),(R (R (R Z5315 u22 22) u27 27) u91 91),(R (R Z1571 u78 78) u90 90),(R (R Z1571 u78 78) u90 90)⟩,⟨(R u113 Z2517 113),(R (R Z6838 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3328⟩,⟨⟨Z811,(R Z4810 u22 22),Z811,Z811⟩,⟨(R Z1862 u40 40),(R (R (R Z5587 u27 27) u90 90) u91 91),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨Z2675,(R Z7177 u16 16),Z2675,Z2675⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3859,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z1072 87),(R (R Z5124 u78 78) u90 90),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u106 Z2195 106),(R (R Z5704 u27 27) u91 91),(R u106 Z2195 106),(R u106 Z2195 106)⟩,⟨(R (R Z2888 u88 88) u128 128),(R (R Z7485 u64 64) u128 128),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R Z297 u78 78),Z4244,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1327,(R Z5215 u22 22),Z1327,Z1327⟩,⟨(R u109 Z2321 109),Z6372,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 Z3137 109),(R (R Z7811 u64 64) u128 128),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u107 Z556 107),Z4604,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1614,Z5369,Z1614,Z1614⟩,⟨(R u113 Z2550 113),Z6902,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3388⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4842 u27 27) u91 91),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u45 Z1899 45),(R Z5607 u90 90),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2720 113),(R (R Z7256 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3632⟩⟩,⟨⟨⟨Z160,Z3881,Z160,Z160⟩,⟨(R Z1142 u88 88),(R Z5143 u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u43 Z2217 43),Z5743,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R Z2970 u42 42),(R (R Z7596 u64 64) u128 128),(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨(R u87 Z336 87),(R (R (R Z4424 u27 27) u90 90) u91 91),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R (R (R Z1460 u76 76) u90 90) u91 91),(R (R Z5249 u27 27) u91 91),(R (R (R Z1460 u76 76) u90 90) u91 91),(R (R (R Z1460 u76 76) u90 90) u91 91)⟩,⟨(R u109 Z2363 109),(R Z6719 u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3191⟩,⟨⟨(R u45 Z633 45),Z4732,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R (R Z1675 u88 88) u128 128),(R (R Z5442 u22 22) u90 90),(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,⟨(R u113 Z2612 113),(R (R (R Z6981 u64 64) u88 88) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3455⟩,⟨⟨(R Z960 u27 27),Z4875,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u104 Z1981 104),(R Z5643 u90 90),(R u104 Z1981 104),(R u104 Z1981 104)⟩,⟨Z2774,(R Z7302 u16 16),Z2774,Z2774⟩,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3686,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z990,Z4895,Z990,Z990⟩,⟨Z1986,(R Z5650 u90 90),Z1986,Z1986⟩,⟨Z2779,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2779,Z2779⟩⟩,⟨⟨Z180,Z3886,Z180,Z180⟩,⟨(R u87 Z1185 87),(R Z5148 u78 78),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u43 Z2224 43),Z5751,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u106 Z2984 106),(R (R Z7631 u64 64) u128 128),(R u106 Z2984 106),(R u106 Z2984 106)⟩⟩,⟨⟨(R u87 Z346 87),(R Z4456 u90 90),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R (R Z1465 u76 76) u90 90),(R (R Z5255 u27 27) u91 91),(R (R Z1465 u76 76) u90 90),(R (R Z1465 u76 76) u90 90)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6732 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u109 Z660 109),(R (R (R Z4756 u27 27) u78 78) u91 91),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R Z5447 u22 22) u27 27) u91 91),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2626,(R Z7006 u30 30),Z2626,Z2626⟩,Z3463⟩⟩,⟨⟨⟨Z35,Z3765,Z35,Z35⟩,⟨Z1006,(R Z5069 u78 78),Z1006,Z1006⟩,⟨(R u104 Z2076 104),(R (R Z5668 u27 27) u91 91),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2815,(R Z7388 u16 16),Z2815,Z2815⟩⟩,⟨⟨(R u65 Z226 65),Z4047,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1218,(R Z5170 u78 78),Z1218,Z1218⟩,⟨(R u43 (R u12 Z2249 12) 43),Z5814,(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨Z3061,(R (R (R Z7686 u64 64) u88 88) u128 128),Z3061,Z3061⟩⟩,⟨⟨(R u104 Z388 104),(R (R Z4484 u27 27) u91 91),(R u104 Z388 104),(R u104 Z388 104)⟩,⟨Z1515,Z5284,Z1515,Z1515⟩,⟨(R u113 Z2506 113),Z6786,(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z3261 u128 128)⟩,⟨⟨Z752,Z4780,Z752,Z752⟩,⟨Z1807,(R Z5484 u22 22),Z1807,Z1807⟩,⟨Z2663,(R (R (R Z7117 u64 64) u88 88) u128 128),Z2663,Z2663⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3825,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1038 u88 88),(R (R Z5095 u22 22) u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u104 Z2093 104),(R (R Z5688 u27 27) u91 91),(R u104 Z2093 104),(R u104 Z2093 104)⟩,⟨Z2841,(R Z7435 u30 30),Z2841,Z2841⟩⟩,⟨⟨(R Z271 u22 22),(R Z4175 u78 78),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R Z1305 u90 90),(R Z5192 u78 78),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u45 Z2308 45),(R (R Z6025 u64 64) u128 128),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3101 u128 128),(R (R Z7753 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z465,Z4526,Z465,Z465⟩,⟨Z1588,(R Z5348 u90 90),Z1588,Z1588⟩,⟨Z2522,(R (R (R Z6855 u30 30) u64 64) u128 128),Z2522,Z2522⟩,Z3353⟩,⟨⟨(R (R Z825 u76 76) u78 78),(R Z4830 u90 90),(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨(R u104 Z1874 104),(R (R (R Z5593 u27 27) u90 90) u91 91),(R u104 Z1874 104),(R u104 Z1874 104)⟩,⟨Z2680,Z7195,Z2680,Z2680⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3864,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1093,(R (R (R Z5130 u27 27) u78 78) u91 91),Z1093,Z1093⟩,⟨(R u106 Z2201 106),Z5717,(R u106 Z2201 106),(R u106 Z2201 106)⟩,⟨(R u113 Z2924 113),(R Z7507 u88 88),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z309,Z4276,Z309,Z309⟩,⟨Z1424,(R Z5236 u90 90),Z1424,Z1424⟩,⟨(R u45 Z2331 45),(R (R Z6568 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 Z3147 109),(R (R Z7831 u64 64) u128 128),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4644,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R (R Z1646 u16 16) u30 30),Z5378,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u113 Z2555 113),(R Z6925 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3399⟩,⟨⟨(R Z908 u22 22),(R (R Z4848 u27 27) u91 91),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1943,(R Z5621 u90 90),Z1943,Z1943⟩,⟨Z2751,(R (R Z7277 u64 64) u128 128),Z2751,Z2751⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3722,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z994,Z4901,Z994,Z994⟩,⟨Z2008,(R (R Z5654 u27 27) u91 91),Z2008,Z2008⟩,⟨Z2783,(R (R Z7339 u16 16) u88 88),Z2783,Z2783⟩⟩,⟨⟨Z190,(R Z3978 u78 78),Z190,Z190⟩,⟨(R u87 Z1189 87),(R Z5153 u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u107 Z2229 107),Z5758,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2999,(R Z7647 u88 88),Z2999,Z2999⟩⟩,⟨⟨Z356,(R Z4467 u90 90),Z356,Z356⟩,⟨(R Z1490 u30 30),Z5261,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨Z2435,Z6745,Z2435,Z2435⟩,Z3209⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z4760 u78 78),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1754,(R (R (R Z5452 u22 22) u27 27) u91 91),Z1754,Z1754⟩,⟨Z2640,(R (R Z7035 u64 64) u128 128),Z2640,Z2640⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3793,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1017,(R (R (R Z5076 u27 27) u78 78) u91 91),Z1017,Z1017⟩,⟨(R u104 Z2080 104),(R (R Z5672 u27 27) u91 91),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z2821,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2821,Z2821⟩⟩,⟨⟨(R u65 Z233 65),(R Z4128 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1222 u22 22) u23 23),(R Z5175 u78 78),(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,⟨(R u107 (R u106 Z2269 106) 107),Z5837,(R u107 (R u106 Z2269 106) 107),(R u107 (R u106 Z2269 106) 107)⟩,⟨(R Z3075 u64 64),(R Z7703 u30 30),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u104 Z397 104),(R (R Z4497 u27 27) u91 91),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1547,Z5294,Z1547,Z1547⟩,⟨(R u113 Z2510 113),(R Z6794 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3318⟩,⟨⟨Z758,Z4789,Z758,Z758⟩,⟨(R u107 Z1827 107),(R Z5499 u22 22),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2668,Z7155,Z2668,Z2668⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3829,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1063 u22 22) u23 23),(R (R Z5101 u22 22) u78 78),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨(R u104 Z2097 104),(R (R Z5692 u27 27) u91 91),(R u104 Z2097 104),(R u104 Z2097 104)⟩,⟨(R (R Z2861 u40 40) u64 64),(R (R Z7452 u64 64) u128 128),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨Z277,(R (R Z4206 u27 27) u91 91),Z277,Z277⟩,⟨Z1311,Z5203,Z1311,Z1311⟩,⟨(R u45 Z2312 45),(R (R Z6097 u64 64) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3105,(R (R Z7768 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨(R Z484 u42 42),Z4548,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1601,(R (R Z5358 u27 27) u91 91),Z1601,Z1601⟩,⟨(R u49 Z2526 49),(R Z6885 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3373⟩,⟨⟨(R (R Z829 u76 76) u78 78),(R Z4835 u90 90),(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨Z1879,(R (R (R Z5597 u27 27) u90 90) u91 91),Z1879,Z1879⟩,⟨(R u49 Z2694 49),(R (R Z7226 u64 64) u128 128),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3614⟩⟩,⟨⟨⟨Z141,Z3874,Z141,Z141⟩,⟨Z1129,(R (R (R Z5135 u27 27) u78 78) u91 91),Z1129,Z1129⟩,⟨(R u106 (R Z2205 u105 105) 106),Z5724,(R u106 (R Z2205 u105 105) 106),(R u106 (R Z2205 u105 105) 106)⟩,⟨(R Z2942 u105 105),(R Z7532 u30 30),(R Z2942 u105 105),(R Z2942 u105 105)⟩⟩,⟨⟨(R Z325 u23 23),(R (R Z4318 u22 22) u90 90),(R Z325 u23 23),(R Z325 u23 23)⟩,⟨Z1428,(R Z5240 u90 90),Z1428,Z1428⟩,⟨(R u45 Z2338 45),Z6612,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3163,(R (R Z7850 u64 64) u128 128),Z3163,Z3163⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4698,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5409,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2576 49),Z6941,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3434⟩,⟨⟨(R Z931 u90 90),Z4857,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R Z1967 u40 40),(R Z5628 u90 90),(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨Z2762,(R (R Z7292 u64 64) u128 128),Z2762,Z2762⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3756,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z998,(R (R Z5060 u78 78) u90 90),Z998,Z998⟩,⟨(R Z2020 u40 40),(R (R Z5659 u27 27) u91 91),(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨Z2787,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨Z194,(R (R Z4004 u27 27) u91 91),Z194,Z194⟩,⟨(R u87 Z1193 87),(R Z5157 u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u107 Z2237 107),Z5779,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u43 Z3016 43),(R (R (R (R Z7659 u30 30) u64 64) u88 88) u128 128),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R (R Z4473 u27 27) u91 91),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1497,Z5267,Z1497,Z1497⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z6764 u16 16),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z696 u30 30),(R Z4766 u78 78),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u106 Z1771 106),(R Z5459 u22 22),(R u106 Z1771 106),(R u106 Z1771 106)⟩,⟨Z2648,Z7068,Z2648,Z2648⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3800,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1024,(R Z5084 u78 78),Z1024,Z1024⟩,⟨(R u104 Z2085 104),(R (R Z5677 u27 27) u91 91),(R u104 Z2085 104),(R u104 Z2085 104)⟩,⟨(R u87 Z2828 87),Z7401,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z247,(R (R (R Z4144 u27 27) u78 78) u91 91),Z247,Z247⟩,⟨(R Z1226 u23 23),(R Z5184 u78 78),(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨(R u107 Z2274 107),Z5863,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3082,(R (R Z7731 u64 64) u128 128),Z3082,Z3082⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4501 u27 27) u91 91),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1566 u78 78) u90 90),Z5310,(R (R Z1566 u78 78) u90 90),(R (R Z1566 u78 78) u90 90)⟩,⟨(R u113 Z2514 113),(R (R Z6820 u30 30) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3325⟩,⟨⟨Z774,(R (R (R Z4801 u22 22) u27 27) u91 91),Z774,Z774⟩,⟨Z1853,(R Z5504 u22 22),Z1853,Z1853⟩,⟨Z2672,(R Z7173 u16 16),Z2672,Z2672⟩,Z3557⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3847,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1068 u23 23),(R (R Z5120 u78 78) u90 90),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u104 Z2101 104),(R (R Z5701 u27 27) u91 91),(R u104 Z2101 104),(R u104 Z2101 104)⟩,⟨(R u104 Z2869 104),Z7471,(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨(R Z294 u78 78),Z4220,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1321,(R Z5211 u22 22),Z1321,Z1321⟩,⟨(R u109 Z2317 109),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u45 Z3115 45),(R (R (R Z7793 u30 30) u64 64) u128 128),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u43 (R u12 Z519 12) 43),Z4576,(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨Z1608,Z5363,Z1608,Z1608⟩,⟨(R u49 Z2531 49),(R Z6892 u30 30),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3382⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4839 u27 27) u91 91),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1890,(R Z5603 u90 90),Z1890,Z1890⟩,⟨(R u113 Z2714 113),Z7246,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3878,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1139,(R Z5139 u78 78),Z1139,Z1139⟩,⟨(R u43 Z2213 43),Z5735,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2957,(R (R Z7563 u64 64) u128 128),Z2957,Z2957⟩⟩,⟨⟨(R u87 Z332 87),(R (R (R Z4421 u27 27) u90 90) u91 91),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u12 Z1432 12),(R Z5246 u90 90),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u109 Z2358 109),Z6713,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u45 Z627 45),Z4722,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1663,(R (R Z5438 u22 22) u90 90),Z1663,Z1663⟩,⟨(R u113 Z2603 113),(R (R Z6958 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3451⟩,⟨⟨(R (R Z957 u23 23) u27 27),Z4864,(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1975,(R Z5635 u90 90),Z1975,Z1975⟩,⟨Z2770,(R Z7296 u16 16),Z2770,Z2770⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3761,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1002,(R Z5064 u78 78),Z1002,Z1002⟩,⟨(R u104 Z2028 104),(R (R Z5663 u27 27) u91 91),(R u104 Z2028 104),(R u104 Z2028 104)⟩,⟨Z2801,(R (R (R Z7361 u16 16) u64 64) u128 128),Z2801,Z2801⟩⟩,⟨⟨(R u1 Z211 1),Z4032,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z5164 u78 78),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u107 (R Z2241 u105 105) 107),Z5792,(R u107 (R Z2241 u105 105) 107),(R u107 (R Z2241 u105 105) 107)⟩,⟨(R u107 Z3037 107),(R (R (R Z7666 u64 64) u88 88) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z381,(R (R Z4480 u27 27) u91 91),Z381,Z381⟩,⟨Z1506,Z5274,Z1506,Z1506⟩,⟨(R u49 Z2490 49),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3248⟩,⟨⟨(R Z747 u16 16),(R (R Z4772 u27 27) u91 91),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1780,(R Z5476 u22 22),Z1780,Z1780⟩,⟨Z2659,(R Z7086 u30 30),Z2659,Z2659⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3816,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1031,(R (R (R Z5089 u22 22) u78 78) u90 90),Z1031,Z1031⟩,⟨(R u104 Z2089 104),(R (R Z5683 u27 27) u91 91),(R u104 Z2089 104),(R u104 Z2089 104)⟩,⟨(R u87 Z2832 87),(R Z7424 u88 88),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z262,(R Z4160 u78 78),Z262,Z262⟩,⟨(R Z1278 u27 27),(R Z5188 u78 78),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u45 Z2300 45),Z5871,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3094,(R Z7736 u30 30),Z3094,Z3094⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4506 u27 27) u91 91),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1572,(R (R (R Z5340 u27 27) u90 90) u91 91),Z1572,Z1572⟩,⟨(R u113 Z2518 113),(R Z6839 u30 30),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3337⟩,⟨⟨Z812,(R Z4812 u22 22),Z812,Z812⟩,⟨(R Z1863 u40 40),(R (R (R Z5588 u27 27) u90 90) u91 91),(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨Z2676,(R Z7178 u16 16),Z2676,Z2676⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3860,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1076,(R (R Z5126 u78 78) u90 90),Z1076,Z1076⟩,⟨(R u106 Z2197 106),(R (R Z5705 u27 27) u91 91),(R u106 Z2197 106),(R u106 Z2197 106)⟩,⟨Z2893,(R (R Z7487 u64 64) u128 128),Z2893,Z2893⟩⟩,⟨⟨(R Z298 u78 78),Z4248,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1328 u30 30),(R Z5217 u22 22),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u109 Z2325 109),(R Z6465 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 Z3139 109),(R (R Z7814 u64 64) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R (R Z559 u76 76) u91 91),Z4612,(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨(R u87 Z1618 87),Z5371,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2551 113),Z6910,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3392⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4844 u27 27) u91 91),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u109 Z1918 109),(R Z5609 u90 90),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2726 113),(R Z7263 u30 30),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3882,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R Z1143 u88 88),(R Z5144 u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u43 Z2218 43),Z5744,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2973,(R (R (R Z7604 u30 30) u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨(R u87 Z340 87),(R Z4428 u90 90),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R Z1461 u90 90) u91 91),(R (R Z5250 u27 27) u91 91),(R (R Z1461 u90 90) u91 91),(R (R Z1461 u90 90) u91 91)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6721,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3201⟩,⟨⟨(R u45 Z634 45),(R Z4751 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R Z1676 u88 88) u128 128),(R (R (R Z5443 u22 22) u27 27) u91 91),(R (R Z1676 u88 88) u128 128),(R (R Z1676 u88 88) u128 128)⟩,⟨(R u113 Z2613 113),(R (R Z6991 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3456⟩,⟨⟨(R u87 Z968 87),Z4881,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u104 Z1982 104),(R Z5645 u90 90),(R u104 Z1982 104),(R u104 Z1982 104)⟩,⟨Z2775,(R Z7304 u16 16),Z2775,Z2775⟩,Z3680⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36535 ok36535)
