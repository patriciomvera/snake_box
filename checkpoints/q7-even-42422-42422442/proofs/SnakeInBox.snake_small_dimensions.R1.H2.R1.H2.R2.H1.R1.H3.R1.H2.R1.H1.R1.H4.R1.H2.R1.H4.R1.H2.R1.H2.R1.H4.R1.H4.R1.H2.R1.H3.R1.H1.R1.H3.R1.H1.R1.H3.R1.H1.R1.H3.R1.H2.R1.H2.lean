import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s30780 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506557) (lf 57349) (lf 57349)) (node (lf 128105521160359) (lf 7600959383852160712768) (lf 128105521160359) (lf 128105521160359)) (node (lf 1712209) (lf 7674638249566820237332) (lf 1712209) (lf 1712209)) (lf 17114718415)) (node (node (lf 13490004103) (lf 810734797835190288) (lf 13490004103) (lf 13490004103)) (node (lf 16174686377) (lf 1098994316951322636) (lf 16174686377) (lf 16174686377)) (node (lf 6510288981) (lf 792723698531827748) (lf 6510288981) (lf 6510288981)) (lf 9298262528114529304756)) (node (node (lf 10182981059645553156100) (lf 1008898681950502940) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 102816283967642) (lf 140753059438696) (lf 102816283967642) (lf 102816283967642)) (node (lf 9445746397716005191888) (lf 97868346441776) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 1157564759124345056)) (node (node (lf 999887088878043286) (lf 138549069316126) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 57729259970569) (lf 936836692819181580) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807456308923179341512744) (lf 134156257230956) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3244351))) (node (node (node (lf 1597579) (lf 1597456) (lf 1597579) (lf 1597579)) (node (lf 8560118009301034107016) (lf 9371954901322555981888) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 16174948559) (lf 792723705108496420) (lf 16174948559) (lf 16174948559)) (lf 132507192107241)) (node (node (lf 11476885643) (lf 1144006672784883728) (lf 11476885643) (lf 11476885643)) (node (lf 31339638579237) (lf 1004399484933111844) (lf 31339638579237) (lf 31339638579237)) (node (lf 614427) (lf 129753378816036) (lf 614427) (lf 614427)) (lf 17114816747)) (node (node (lf 10805764245) (lf 900825483422728220) (lf 10805764245) (lf 10805764245)) (node (lf 11732696719620923932702) (lf 6125057697579801018376) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 1892547) (lf 1044931877553029168) (lf 1892547) (lf 1892547)) (lf 3326217)) (node (node (lf 1466531) (lf 109962437656616) (lf 1466531) (lf 1466531)) (node (lf 8560262142083443769540) (lf 6567833600744187363340) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1080992018976014504) (lf 3359055))) (node (node (node (lf 10000343173) (lf 1080966176089964602) (lf 10000343173) (lf 10000343173)) (node (lf 7315169293) (lf 131955220676686) (lf 7315169293) (lf 7315169293)) (node (lf 102762974726248130400632852) (lf 1044931881311469616) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 132506789224625)) (node (node (lf 13892837519) (lf 1008911876090232848) (lf 13892837519) (lf 13892837519)) (node (lf 134702322573461) (lf 1004403883784994864) (lf 134702322573461) (lf 134702322573461)) (node (lf 9224371956932425629850) (lf 8707655927592038826022) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 141304224653533)) (node (node (lf 828750302433935496) (lf 15033171996) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1153027619828400288) (lf 7231916385199915925512) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 7315693605) (lf 1153022671622438962) (lf 7315693605) (lf 7315693605)) (lf 3440925)) (node (node (lf 127004935774343) (lf 8265006135112823734324) (lf 127004935774343) (lf 127004935774343)) (node (lf 15906463885) (lf 107761535320076) (lf 15906463885) (lf 15906463885)) (lf 13429788193594314408036) (lf 3473761))) (node (node (node (lf 13355786375) (lf 16912769148) (lf 13355786375) (lf 13355786375)) (node (lf 130853696258190) (lf 9372081028500401651824) (lf 130853696258190) (lf 130853696258190)) (node (lf 1777875) (lf 2097312) (lf 1777875) (lf 1777875)) (lf 64329148440629)) (node (node (lf 10035389090457605734408) (lf 16107044880) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1515577) (lf 1728574) (lf 1515577) (lf 1515577)) (node (lf 1040479) (lf 8707655929791062081578) (lf 1040479) (lf 1040479)) (lf 140204578889967)) (node (node (lf 12550627467) (lf 102265185058846) (lf 12550627467) (lf 12550627467)) (node (lf 14295801989) (lf 1153049057083326472) (lf 14295801989) (lf 14295801989)) (node (lf 7047274535) (lf 15838576702) (lf 7047274535) (lf 7047274535)) (lf 3227943)) (node (node (lf 57727649128485) (lf 139650057355316) (lf 57727649128485) (lf 57727649128485)) (node (lf 1695823) (lf 114358739402766) (lf 1695823) (lf 1695823)) (lf 13503584177088541540430) (lf 3285391)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408255) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128104984289445) (lf 109964048269376) (lf 128104984289445) (lf 128104984289445)) (node (lf 62128917192783) (lf 97866467393556) (lf 62128917192783) (lf 62128917192783)) (lf 62129856946257)) (node (node (lf 110512261111941) (lf 1080950779503951888) (lf 110512261111941) (lf 110512261111941)) (node (lf 1466419) (lf 14161182740) (lf 1466419) (lf 1466419)) (node (lf 14564368585) (lf 8781442902787499622436) (lf 14564368585) (lf 14564368585)) (lf 17114783987)) (node (node (lf 12147925125) (lf 1144006672784883740) (lf 12147925125) (lf 12147925125)) (node (lf 1126002723126591642) (lf 76974940848136) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 843877) (lf 828759092620623920) (lf 843877) (lf 843877)) (lf 1157563658807279808)) (node (node (lf 12953329823) (lf 7084360464600666636328) (lf 12953329823) (lf 12953329823)) (node (lf 128106595147973) (lf 6272631652368769122316) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789404873) (lf 936856480001851454) (lf 132506789404873) (lf 132506789404873)) (lf 3440961))) (node (node (node (lf 1089541) (lf 1597468) (lf 1089541) (lf 1089541)) (node (lf 15772115115) (lf 8855365006862502707272) (lf 15772115115) (lf 15772115115)) (node (lf 16174948553) (lf 1062939682751217700) (lf 16174948553) (lf 16174948553)) (lf 141303419363561)) (node (node (lf 9887580933094851559428) (lf 1080962874132037648) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 64324987412517) (lf 1044957720103157796) (lf 64324987412517) (lf 64324987412517)) (node (lf 1810635) (lf 1044925280483262500) (lf 1810635) (lf 1810635)) (lf 9372081034555501134010)) (node (node (lf 12416458903) (lf 13422362652) (lf 12416458903) (lf 12416458903)) (node (lf 175926223028280) (lf 8560027915313891016712) (lf 175926223028280) (lf 175926223028280)) (node (lf 1925283) (lf 8560172052492199690288) (lf 1925283) (lf 1925283)) (lf 3162383)) (node (node (lf 99517145063557) (lf 123156577386536) (lf 99517145063557) (lf 99517145063557)) (node (lf 8560262142083443769480) (lf 7674638245168773726220) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16040960235) (lf 3244369))) (node (node (node (lf 11074117765) (lf 13087801408) (lf 11074117765) (lf 11074117765)) (node (lf 11879669903) (lf 9372081009808703979598) (lf 11879669903) (lf 11879669903)) (node (lf 8117540287063797563540) (lf 97867272798258) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 9445818464107209818288)) (node (node (lf 44531361898509) (lf 1144019866924613648) (lf 44531361898509) (lf 44531361898509)) (node (lf 134702322458773) (lf 1004410480854859824) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510321693) (lf 8560118003799113007142) (lf 6510321693) (lf 6510321693)) (lf 1153060609606910172)) (node (node (lf 972878685320429704) (lf 17046683676) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1630403) (lf 101164197019656) (lf 1630403) (lf 1630403)) (node (lf 15906709733) (lf 17181327410) (lf 15906709733) (lf 15906709733)) (lf 3359007)) (node (node (lf 26940786663461) (lf 109963242962996) (lf 26940786663461) (lf 26940786663461)) (node (lf 14832771213) (lf 130851279847436) (lf 14832771213) (lf 14832771213)) (lf 139104396091621) (lf 3162467))) (node (node (node (lf 11208417415) (lf 86863432089616) (lf 11208417415) (lf 11208417415)) (node (lf 4362477609) (lf 1004393985495842824) (lf 4362477609) (lf 4362477609)) (node (lf 1777815) (lf 140753058922600) (lf 1777815) (lf 1777815)) (lf 13724936101521842143284)) (node (node (lf 12013707411) (lf 17046683664) (lf 12013707411) (lf 12013707411)) (node (lf 35737953542185) (lf 14966980688) (lf 35737953542185) (lf 35737953542185)) (node (lf 2089183) (lf 101166478721066) (lf 2089183) (lf 2089183)) (lf 1153061708850118878)) (node (node (lf 1279072873654468628) (lf 8855301933377975222302) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 5302198343) (lf 6051198665889813790732) (lf 5302198343) (lf 5302198343)) (node (lf 15638257863) (lf 127556503011396) (lf 15638257863) (lf 15638257863)) (lf 3457325)) (node (node (lf 31339370061833) (lf 9298059835337991585850) (lf 31339370061833) (lf 31339370061833)) (node (lf 100949364644900102929465358) (lf 936836693356052500) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 140203907735783) (lf 3482023)))) (node (node (node (node (lf 1335429) (lf 3539327) (lf 1335429) (lf 1335429)) (node (lf 101716705222793) (lf 8855365002464456196160) (lf 101716705222793) (lf 101716705222793)) (node (lf 53331750363153) (lf 9932619796) (lf 53331750363153) (lf 53331750363153)) (lf 62129856716849)) (node (node (lf 2885787659) (lf 837761893560287248) (lf 2885787659) (lf 2885787659)) (node (lf 133602810945683) (lf 122606956314666) (lf 133602810945683) (lf 133602810945683)) (node (lf 1777865) (lf 1153019372147982372) (lf 1777865) (lf 1777865)) (lf 8523849851)) (node (node (lf 954862087049461892) (lf 12080021532) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 69823350956091) (lf 81372987424776) (lf 69823350956091) (lf 69823350956091)) (node (lf 106994141370981130044981282) (lf 11811668016) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3252619)) (node (node (lf 123158188531870) (lf 9371756729744811786280) (lf 123158188531870) (lf 123158188531870)) (node (lf 128106595147913) (lf 8707601870102859120652) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789388457) (lf 1062977062656868414) (lf 132506789388457) (lf 132506789388457)) (lf 3547567))) (node (node (node (lf 4630585349) (lf 10603749406) (lf 4630585349) (lf 4630585349)) (node (lf 3288686605) (lf 131954818023496) (lf 3288686605) (lf 3288686605)) (node (lf 696403) (lf 11141382182) (lf 696403) (lf 696403)) (lf 141303419347177)) (node (node (lf 9961593089371192508422) (lf 864793387331960848) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 64325255864341) (lf 1004403883113906214) (lf 64325255864341) (lf 64325255864341)) (node (lf 2056415) (lf 1153052357497307172) (lf 2056415) (lf 2056415)) (lf 1711436586065690716)) (node (node (lf 14563942549) (lf 1008919572671741980) (lf 14563942549) (lf 14563942549)) (node (lf 106115288670369) (lf 6789149491433807593480) (lf 106115288670369) (lf 106115288670369)) (node (lf 8929278100447367282850) (lf 8781587024572645507120) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3375377)) (node (node (lf 1026919682362613922) (lf 9372026945722454507560) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1925323) (lf 1153018271025725452) (lf 1925323) (lf 1925323)) (lf 16846282987) (lf 3424597))) (node (node (node (lf 13221798021) (lf 13826023502) (lf 13221798021) (lf 13221798021)) (node (lf 16040468623) (lf 139652204838996) (lf 16040468623) (lf 16040468623)) (node (lf 729159) (lf 1044936279357980728) (lf 729159) (lf 729159)) (lf 16577896691)) (node (node (lf 26939175837705) (lf 1008919572671741968) (lf 26939175837705) (lf 26939175837705)) (node (lf 1098977826827436180) (lf 1044957720908464176) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15101305045) (lf 114360350015526) (lf 15101305045) (lf 15101305045)) (lf 14093884496544902529118)) (node (node (lf 1946378259) (lf 92369580261406) (lf 1946378259) (lf 1946378259)) (node (lf 97926681115941660810297348) (lf 114358336749576) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443613413) (lf 127555697705016) (lf 16443613413) (lf 16443613413)) (lf 3490079)) (node (node (lf 31339370061863) (lf 9371873829932193398836) (lf 31339370061863) (lf 31339370061863)) (node (lf 15906414733) (lf 10738581518) (lf 15906414733) (lf 15906414733)) (lf 1135039063399416036) (lf 3178857))) (node (node (node (lf 40134926016521) (lf 105557411463184) (lf 40134926016521) (lf 40134926016521)) (node (lf 7583834161) (lf 14161084424) (lf 7583834161) (lf 7583834161)) (node (lf 1827015) (lf 8560036937906308562980) (lf 1827015) (lf 1827015)) (lf 139104664461525)) (node (node (lf 7748434236364146507923) (lf 900806791724777500) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953526441) (lf 15839518828) (lf 12953526441) (lf 12953526441)) (node (lf 12986944728738600517712) (lf 107763548586026) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 141304359002305)) (node (node (lf 10551960965571011592206) (lf 8265069173412979130398) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 13490512007) (lf 81373255860236) (lf 13490512007) (lf 13490512007)) (node (lf 16040911015) (lf 129756331606096) (lf 16040911015) (lf 16040911015)) (lf 3424565)) (node (node (lf 97318121824421) (lf 123157785346106) (lf 97318121824421) (lf 97318121824421)) (node (lf 131405666967695) (lf 1153011674492731412) (lf 131405666967695) (lf 131405666967695)) (lf 17114734831) (lf 3449251)))) (node (node (node (node (lf 1335431) (lf 113260637044752) (lf 1335431) (lf 1335431)) (node (lf 8560118009301034123428) (lf 8265096213702441074752) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12396716465226540187664) (lf 1153029266679037972) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 62129454063665)) (node (node (lf 11476770955) (lf 1008898681950502928) (lf 11476770955) (lf 11476770955)) (node (lf 1089970077883973778) (lf 1826976) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 680011) (lf 11006361636) (lf 680011) (lf 680011)) (lf 16980599027)) (node (node (lf 1302679) (lf 954865381221548060) (lf 1302679) (lf 1302679)) (node (lf 4228341791) (lf 10738532360) (lf 4228341791) (lf 4228341791)) (node (lf 1876163) (lf 129754184122416) (lf 1876163) (lf 1876163)) (lf 3178761)) (node (node (lf 417827) (lf 105564391079976) (lf 417827) (lf 417827)) (node (lf 128106595131529) (lf 6494019602851450667020) (lf 128106595131529) (lf 128106595131529)) (node (lf 1080992019110461608) (lf 8781695128555888640080) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3260741))) (node (node (node (lf 2483200005) (lf 12080930868) (lf 2483200005) (lf 2483200005)) (node (lf 7315218445) (lf 8855392031758801862734) (lf 7315218445) (lf 7315218445)) (node (lf 1728659) (lf 792727003643379754) (lf 1728659) (lf 1728659)) (lf 141303419347121)) (node (node (lf 10671480971) (lf 12482723856) (lf 10671480971) (lf 10671480971)) (node (lf 101716973740181) (lf 14966669354) (lf 101716973740181) (lf 101716973740181)) (node (lf 1728667) (lf 96768163708966) (lf 1728667) (lf 1728667)) (lf 141304224768237)) (node (node (lf 12416458889) (lf 1144027563506122780) (lf 12416458889) (lf 12416458889)) (node (lf 106115221553312) (lf 93467615510536) (lf 106115221553312) (lf 106115221553312)) (node (lf 7047258181) (lf 8781713125362212110384) (lf 7047258181) (lf 7047258181)) (lf 3195157)) (node (node (lf 1368103) (lf 7600896326860307644468) (lf 1368103) (lf 1368103)) (node (lf 15906513099) (lf 101164465455116) (lf 15906513099) (lf 15906513099)) (lf 15772246187) (lf 3318163))) (node (node (node (lf 2617368583) (lf 15033983072) (lf 2617368583) (lf 2617368583)) (node (lf 16040386703) (lf 139653010145376) (lf 16040386703) (lf 16040386703)) (node (lf 974919) (lf 15570567272) (lf 974919) (lf 974919)) (lf 16846315699)) (node (node (lf 10035244958226898321416) (lf 1080987063388209168) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 4228325415) (lf 14161428530) (lf 4228325415) (lf 4228325415)) (node (lf 16980353237) (lf 134151559610406) (lf 16980353237) (lf 16980353237)) (lf 115457101795695841518534718)) (node (node (lf 10671579283) (lf 98966650126366) (lf 10671579283) (lf 10671579283)) (node (lf 13490495621) (lf 882780298319216648) (lf 13490495621) (lf 13490495621)) (node (lf 16443547813) (lf 1153049060304551992) (lf 16443547813) (lf 16443547813)) (lf 3309861)) (node (node (lf 57728185999399) (lf 9298167918430513791028) (lf 57728185999399) (lf 57728185999399)) (node (lf 1062963874826322060) (lf 93468018163726) (lf 1062963874826322060) (lf 1062963874826322060)) (lf 69826438291535) (lf 3342697))) (node (node (node (lf 9740205152082650513412) (lf 131948911755280) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 62125695639569) (lf 950356287794053132) (lf 62125695639569) (lf 62125695639569)) (node (lf 1630359) (lf 8560054952304818077732) (lf 1630359) (lf 1630359)) (lf 1135041812513980628)) (node (node (lf 46732801187861) (lf 10603446300) (lf 46732801187861) (lf 46732801187861)) (node (lf 11585104751532957909018) (lf 16376389748) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 141302345474209) (lf 130853293113386) (lf 141302345474209) (lf 141302345474209)) (lf 141304224686305)) (node (node (lf 86441664369572064459407374) (lf 9298167906335885885470) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1646665) (lf 765699906978791436) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 129757942218856) (lf 1908841) (lf 1908841)) (lf 3506487)) (node (node (lf 101716705222823) (lf 9298239979323086733370) (lf 101716705222823) (lf 101716705222823)) (node (lf 8191291231262545068174) (lf 9002776801278559600660) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16040943823) (lf 3391869))))) (node (node (node (node (node (lf 90117) (lf 3539325) (lf 90117) (lf 90117)) (node (lf 128104447402121) (lf 7822320312737077985344) (lf 128104447402121) (lf 128104447402121)) (node (lf 53331750412361) (lf 8707655917696434176020) (lf 53331750412361) (lf 53331750412361)) (lf 9372026984762366017742)) (node (node (lf 110512261111943) (lf 837756396002066448) (lf 110512261111943) (lf 110512261111943)) (node (lf 16174817457) (lf 122606285078542) (lf 16174817457) (lf 16174817457)) (node (lf 5973385289) (lf 7231916400593078714404) (lf 5973385289) (lf 5973385289)) (lf 1135041811574325428)) (node (node (lf 12147925139) (lf 1080956277062172700) (lf 12147925139) (lf 12147925139)) (node (lf 137451504287914) (lf 5239505895649074839560) (lf 137451504287914) (lf 137451504287914)) (node (lf 8302034753247350751392) (lf 8781451916583824146480) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 1157564759124345024)) (node (node (lf 999887088878043278) (lf 139648580960286) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 57729796874249) (lf 1062937482385784844) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282128667113555558440) (lf 17181802604) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3350935))) (node (node (node (lf 1335443) (lf 139648916504592) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 131954281152576) (lf 1400875) (lf 1400875)) (node (lf 132505178595529) (lf 828752502127525924) (lf 132505178595529) (lf 132505178595529)) (lf 141303419363565)) (node (node (lf 13624500363) (lf 837768490630152208) (lf 13624500363) (lf 13624500363)) (node (lf 31339638579221) (lf 1004403882979688484) (lf 31339638579221) (lf 31339638579221)) (node (lf 1007643) (lf 130852890460196) (lf 1007643) (lf 1007643)) (lf 17114816699)) (node (node (lf 10134659209) (lf 12885426204) (lf 10134659209) (lf 10134659209)) (node (lf 1581121) (lf 6493992579054663139336) (lf 1581121) (lf 1581121)) (node (lf 1892515) (lf 1062946276330946608) (lf 1892515) (lf 1892515)) (lf 3178765)) (node (node (lf 1351717) (lf 8265069178910537269288) (lf 1351717) (lf 1351717)) (node (lf 7969930299079227113608) (lf 96766418878476) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 7449976939) (lf 3457359))) (node (node (node (lf 11074084997) (lf 12483584058) (lf 11074084997) (lf 11074084997)) (node (lf 1351139265060618252) (lf 9372026966613175435342) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 134705007206549) (lf 1062946279820984368) (lf 134705007206549) (lf 134705007206549)) (lf 141303419117745)) (node (node (lf 927828394254614662) (lf 1080969471201902608) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 101716973625493) (lf 14161412144) (lf 101716973625493) (lf 101716973625493)) (node (lf 1810525) (lf 8781442903887011250214) (lf 1810525) (lf 1810525)) (lf 9445872513900345131228)) (node (node (lf 972865490509791368) (lf 1144037459110920220) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1153027619828400288) (lf 8560081958509419560968) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 7852564549) (lf 11945885746) (lf 7852564549) (lf 7852564549)) (lf 3473693)) (node (node (lf 15503515783) (lf 105565196386356) (lf 15503515783) (lf 15503515783)) (node (lf 15906513093) (lf 114358605185036) (lf 15906513093) (lf 15906513093)) (lf 139104396091627) (lf 3490145))) (node (node (node (lf 10134610055) (lf 16913031292) (lf 10134610055) (lf 10134610055)) (node (lf 130853696225422) (lf 139654889193596) (lf 130853696225422) (lf 130853696225422)) (node (lf 1827033) (lf 114359947362366) (lf 1827033) (lf 1827033)) (lf 68727329300565)) (node (node (lf 1204243) (lf 1135039055815114768) (lf 1204243) (lf 1204243)) (node (lf 4362543157) (lf 1826878) (lf 4362543157) (lf 4362543157)) (node (lf 778271) (lf 6789203553321033809962) (lf 778271) (lf 778271)) (lf 9445881521099734106334)) (node (node (lf 837756402512576650) (lf 9297996769550045495326) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 15369543813) (lf 6493893502061884063756) (lf 15369543813) (lf 15369543813)) (node (lf 7449927719) (lf 16375513150) (lf 7449927719) (lf 7449927719)) (lf 3309863)) (node (node (lf 31338833158153) (lf 105565599039546) (lf 31338833158153) (lf 31338833158153)) (node (lf 61028331806735) (lf 129751902421006) (lf 61028331806735) (lf 61028331806735)) (lf 140203907735787) (lf 3342703)))) (node (node (node (node (lf 1106053) (lf 3441023) (lf 1106053) (lf 1106053)) (node (lf 101716168319113) (lf 9298059838636526469184) (lf 101716168319113) (lf 101716168319113)) (node (lf 53331750412305) (lf 1153019371074240532) (lf 53331750412305) (lf 53331750412305)) (lf 62129856946225)) (node (node (lf 13490266249) (lf 10603446288) (lf 13490266249) (lf 13490266249)) (node (lf 3959857203) (lf 14966489108) (lf 3959857203) (lf 3959857203)) (node (lf 1777877) (lf 6789203550022498926628) (lf 1777877) (lf 1777877)) (lf 17114783975)) (node (node (lf 14295408773) (lf 837768490630152220) (lf 14295408773) (lf 14295408773)) (node (lf 1126002723126591642) (lf 8559919828922833928200) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 876645) (lf 8560118009296671146032) (lf 876645) (lf 876645)) (lf 3162371)) (node (node (lf 15100813471) (lf 8855247895680004816936) (lf 15100813471) (lf 15100813471)) (node (lf 110514274869385) (lf 6493992581253686394892) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789404841) (lf 1044942872669356094) (lf 132506789404841) (lf 132506789404841)) (lf 3473729))) (node (node (node (lf 872488965) (lf 1008913529518686238) (lf 872488965) (lf 872488965)) (node (lf 15771984011) (lf 113263120072776) (lf 15771984011) (lf 15771984011)) (node (lf 16175079633) (lf 140748495519780) (lf 16175079633) (lf 16175079633)) (lf 132507192074449)) (node (node (lf 9463480452) (lf 12080021520) (lf 9463480452) (lf 9463480452)) (node (lf 64324987412501) (lf 140752454975524) (lf 64324987412501) (lf 64324987412501)) (node (lf 2056413) (lf 1153029267752779812) (lf 2056413) (lf 2056413)) (lf 2072701)) (node (node (lf 12416376969) (lf 1135017065582231580) (lf 12416376969) (lf 12416376969)) (node (lf 175926223028272) (lf 8781388844198808289288) (lf 175926223028272) (lf 175926223028272)) (node (lf 1990851) (lf 8707746005082144538672) (lf 1990851) (lf 1990851)) (lf 3211535)) (node (node (lf 125906229469349) (lf 9298167911833444024360) (lf 125906229469349) (lf 125906229469349)) (node (lf 8560262142083443753096) (lf 8560081960708442816524) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16846266603) (lf 3293521))) (node (node (node (lf 13221601413) (lf 1144019869408149568) (lf 13221601413) (lf 13221601413)) (node (lf 16040468651) (lf 123159530176596) (lf 16040468651) (lf 16040468651)) (node (lf 9003002018649834406036) (lf 936846589766008882) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 9445818464106941382832)) (node (node (lf 26939175854089) (lf 1008916274136809488) (lf 26939175854089) (lf 26939175854089)) (node (lf 828761849185206420) (lf 950373882396278832) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 8389369941) (lf 1153022670817132582) (lf 8389369941) (lf 8389369941)) (lf 1139548161054703836)) (node (node (lf 972878685320413320) (lf 6641584558137745408030) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 1663171) (lf 8560117987306438590472) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 936846584397152306) (lf 16443580645) (lf 16443580645)) (lf 3408159)) (node (node (lf 31338833174565) (lf 8265069185507607035956) (lf 31338833174565) (lf 31338833174565)) (node (lf 15906513037) (lf 134149814779916) (lf 15906513037) (lf 15906513037)) (lf 16175177957) (lf 3195235))) (node (node (node (lf 13356032135) (lf 92361661317136) (lf 13356032135) (lf 13356032135)) (node (lf 3288670225) (lf 950356287525617672) (lf 3288670225) (lf 3288670225)) (node (lf 1728711) (lf 6494001601647080685604) (lf 1728711) (lf 1728711)) (lf 139104664576213)) (node (node (lf 10403111059) (lf 810734797835190300) (lf 10403111059) (lf 10403111059)) (node (lf 106115288703145) (lf 15570985064) (lf 106115288703145) (lf 106115288703145)) (node (lf 1826975) (lf 8560118005998136262698) (lf 1826975) (lf 1826975)) (lf 1148555360443678942)) (node (node (lf 1279072873654468620) (lf 105563719991326) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 5302181895) (lf 6493920523659648335884) (lf 5302181895) (lf 5302181895)) (node (lf 15638257831) (lf 129755526299716) (lf 15638257831) (lf 15638257831)) (lf 3178801)) (node (node (lf 57728186064937) (lf 113262180548666) (lf 57728186064937) (lf 57728186064937)) (node (lf 100949364644900102929432590) (lf 1098966279941685268) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 132507192058063) (lf 3506545)))) (node (node (node (node (lf 1597573) (lf 98966985670672) (lf 1597573) (lf 1597573)) (node (lf 128105521225897) (lf 113262583201856) (lf 128105521225897) (lf 128105521225897)) (node (lf 62127843385361) (lf 129752305074196) (lf 62127843385361) (lf 62127843385361)) (lf 62129722695761)) (node (node (lf 2885804043) (lf 864783491727163408) (lf 2885804043) (lf 2885804043)) (node (lf 133603213598867) (lf 122607358967856) (lf 133603213598867) (lf 133603213598867)) (node (lf 761931) (lf 101166076067876) (lf 761931) (lf 761931)) (lf 8389615675)) (node (node (lf 253975) (lf 1135006070465789980) (lf 253975) (lf 253975)) (node (lf 4362592287) (lf 1153002877594271752) (lf 4362592287) (lf 4362592287)) (node (lf 1892581) (lf 107763951239216) (lf 1892581) (lf 1892581)) (lf 3285391)) (node (node (lf 303139) (lf 102265856147496) (lf 303139) (lf 303139)) (node (lf 128107132035269) (lf 6494001588452941152268) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108474212521) (lf 1071984262045827134) (lf 128108474212521) (lf 128108474212521)) (lf 3178821))) (node (node (node (lf 1409392645) (lf 13087522846) (lf 1409392645) (lf 1409392645)) (node (lf 7315267627) (lf 9372026963314640552008) (lf 7315267627) (lf 7315267627)) (node (lf 1745107) (lf 936839992696242214) (lf 1745107) (lf 1745107)) (lf 132507057856721)) (node (node (lf 9961593097067841052682) (lf 927843783054671888) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 64324987297813) (lf 14161330214) (lf 64324987297813) (lf 64324987297813)) (node (lf 1826971) (lf 1153055656032239652) (lf 1826971) (lf 1826971)) (lf 14020088513050675347548)) (node (node (lf 12416360585) (lf 1080977167783411740) (lf 12416360585) (lf 12416360585)) (node (lf 141300197695665) (lf 91268592222216) (lf 141300197695665) (lf 141300197695665)) (node (lf 1876069) (lf 9002947953457562779696) (lf 1876069) (lf 1876069)) (lf 3408145)) (node (node (lf 1026913085091496068) (lf 138549740404776) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1663115) (lf 6789203536828359393292) (lf 1663115) (lf 1663115)) (lf 16040943819) (lf 3490133))) (node (node (node (lf 7231862348606289805445) (lf 14228414548) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11476983951) (lf 9372081013107238862932) (lf 11476983951) (lf 11476983951)) (node (lf 974937) (lf 1310782) (lf 974937) (lf 974937)) (lf 16846332147)) (node (node (lf 44531361882121) (lf 1080977167783411728) (lf 44531361882121) (lf 44531361882121)) (node (lf 1098979476296204436) (lf 1098994319367241776) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1843421) (lf 127554489745446) (lf 1843421) (lf 1843421)) (lf 14093884496544902398014)) (node (node (lf 1946378251) (lf 7600869293167915466782) (lf 1946378251) (lf 1946378251)) (node (lf 11953940565910645915652) (lf 127552476479496) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906676933) (lf 129754720993336) (lf 15906676933) (lf 15906676933)) (lf 3522847)) (node (node (lf 26940786663433) (lf 116560312827956) (lf 26940786663433) (lf 26940786663433)) (node (lf 15906611341) (lf 87970460188686) (lf 15906611341) (lf 15906611341)) (lf 1957999) (lf 3211625))) (node (node (node (lf 9740061023700435124228) (lf 109955994845200) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7583703057) (lf 1044957718224109576) (lf 7583703057) (lf 7583703057)) (node (lf 2023647) (lf 1153012775078117412) (lf 2023647) (lf 2023647)) (lf 139104664461493)) (node (node (lf 1220629) (lf 954849988058529820) (lf 1220629) (lf 1220629)) (node (lf 105565532881064) (lf 15973638254) (lf 105565532881064) (lf 105565532881064)) (node (lf 1585320401457348696) (lf 114360618450986) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 141304358904033)) (node (node (lf 10551960982613777399830) (lf 113260301500446) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 15503843527) (lf 7231790286609372577804) (lf 15503843527) (lf 15503843527)) (node (lf 16577781927) (lf 130855843250256) (lf 16577781927) (lf 16577781927)) (lf 3522869)) (node (node (lf 101716168335525) (lf 9298167921729048674362) (lf 101716168335525) (lf 101716168335525)) (node (lf 131405532717255) (lf 6567806583544469602324) (lf 131405532717255) (lf 131405532717255)) (lf 16175194319) (lf 3187075)))) (node (node (node (node (lf 1597575) (lf 123158389325840) (lf 1597575) (lf 1597575)) (node (lf 8560081976655523119240) (lf 116561118134336) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 12396716473473078722576) (lf 1153055654958497812) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 13577312605488510795824)) (node (node (lf 13624254603) (lf 1080956277062172688) (lf 13624254603) (lf 13624254603)) (node (lf 8929061900174174208146) (lf 127558315409512) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1007699) (lf 107763145932836) (lf 1007699) (lf 1007699)) (lf 16980599019)) (node (node (lf 1237127) (lf 1008908577555300380) (lf 1237127) (lf 1237127)) (node (lf 8523341883) (lf 936836692550746120) (lf 8523341883) (lf 8523341883)) (node (lf 1876131) (lf 130853695766576) (lf 1876131) (lf 1876131)) (lf 3211529)) (node (node (lf 1351843) (lf 7600959370658021179432) (lf 1351843) (lf 1351843)) (node (lf 128107668971721) (lf 6789167508031340363788) (lf 128107668971721) (lf 128107668971721)) (node (lf 8855486620552901755048) (lf 8781713142954398154832) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3293509))) (node (node (node (lf 4630683653) (lf 13087703092) (lf 4630683653) (lf 4630683653)) (node (lf 3288637453) (lf 116562057658446) (lf 3288637453) (lf 3288637453)) (node (lf 1744981) (lf 11409817642) (lf 1744981) (lf 1744981)) (lf 132507057660081)) (node (node (lf 13892706443) (lf 1144016568389681168) (lf 13892706443) (lf 13892706443)) (node (lf 134702591025331) (lf 140752455024682) (lf 134702591025331) (lf 134702591025331)) (node (lf 2056395) (lf 7231916401692590342182) (lf 2056395) (lf 2056395)) (lf 139105067245805)) (node (node (lf 14563942537) (lf 1080980466318344220) (lf 14563942537) (lf 14563942537)) (node (lf 140750441873584) (lf 6789194527430081380360) (lf 140750441873584) (lf 140750441873584)) (node (lf 7047258149) (lf 9003074054247129382960) (lf 7047258149) (lf 7047258149)) (lf 3277077)) (node (node (lf 10847144904496058220550) (lf 102266661453876) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14027415693) (lf 8560117989505461846028) (lf 14027415693) (lf 14027415693)) (lf 9224444023324234301610) (lf 3375457))) (node (node (node (lf 9597689991) (lf 16107462768) (lf 9597689991) (lf 9597689991)) (node (lf 96768433111182) (lf 9372081019704308629600) (lf 96768433111182) (lf 96768433111182)) (node (lf 581655) (lf 15839002732) (lf 581655) (lf 581655)) (lf 9224480056519836713138)) (node (node (lf 10035389073414974177288) (lf 15033171984) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 4228276263) (lf 14161477688) (lf 4228276263) (lf 4228276263)) (node (lf 2072797) (lf 17181229094) (lf 2072797) (lf 2072797)) (lf 141304358985975)) (node (node (lf 10671579275) (lf 7084387480700872769566) (lf 10671579275) (lf 10671579275)) (node (lf 125908377215173) (lf 936823494652968968) (lf 125908377215173) (lf 125908377215173)) (node (lf 15369543845) (lf 1153055657374416952) (lf 15369543845) (lf 15369543845)) (lf 3326245)) (node (node (lf 57727112241161) (lf 9371954894725486215220) (lf 57727112241161) (lf 57727112241161)) (node (lf 1062970472298791052) (lf 96766553096206) (lf 1062970472298791052) (lf 1062970472298791052)) (lf 13503584177088541573222) (lf 3195245))) (node (node (node (lf 9740205152083120300038) (lf 229392) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 62126769446929) (lf 14161117196) (lf 62126769446929) (lf 62126769446929)) (node (lf 2023575) (lf 8707628904894762926116) (lf 2023575) (lf 2023575)) (lf 1135041812513980596)) (node (node (lf 10182836931262867980292) (lf 810740295393411100) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11585104751532957843482) (lf 2097363) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 141302345441489) (lf 134151828045866) (lf 141302345441489) (lf 141302345441489)) (lf 141304224686273)) (node (node (lf 88521357615247) (lf 9371954882630858309662) (lf 88521357615247) (lf 88521357615247)) (node (lf 57729796874309) (lf 792721504743063564) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129453998121) (lf 130857453863016) (lf 62129453998121) (lf 62129453998121)) (lf 3359035)) (node (node (lf 97318121824393) (lf 138550948364346) (lf 97318121824393) (lf 97318121824393)) (node (lf 8781650092566125297806) (lf 6567833605142233874452) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 140203773452495) (lf 3416479))))) (node (node (node (node (node (lf 90119) (lf 3359103) (lf 90119) (lf 90119)) (node (lf 101716705222821) (lf 8265042170506912530496) (lf 101716705222821) (lf 101716705222821)) (node (lf 62127843434569) (lf 9002803822876323872788) (lf 62127843434569) (lf 62127843434569)) (lf 1974385)) (node (node (lf 11342520453) (lf 864777994168942608) (lf 11342520453) (lf 11342520453)) (node (lf 132504104607913) (lf 14161133582) (lf 132504104607913) (lf 132504104607913)) (node (lf 6510288969) (lf 8560081973902582349860) (lf 6510288969) (lf 6510288969)) (lf 2023543)) (node (node (lf 14295408787) (lf 11274616860) (lf 14295408787) (lf 14295408787)) (node (lf 137451504287898) (lf 6124949611188743929864) (lf 137451504287898) (lf 137451504287898)) (node (lf 9445746397716005191840) (lf 9002812845468741419056) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 1157564759124213952)) (node (node (lf 999887088878010510) (lf 9372080983420424912926) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 99135164195684672269221896) (lf 1098966279404814348) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 13282160193960348811304) (lf 17181818990) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3375425))) (node (node (node (lf 1597587) (lf 123158389325852) (lf 1597587) (lf 1597587)) (node (lf 10994736881380117200906) (lf 138551351017536) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 132506252353743) (lf 11007164452) (lf 132506252353743) (lf 132506252353743)) (lf 132507192107217)) (node (node (lf 1155085) (lf 864790088797028368) (lf 1155085) (lf 1155085)) (node (lf 64325255864371) (lf 14161313828) (lf 64325255864371) (lf 64325255864371)) (node (lf 1827037) (lf 134151425392676) (lf 1827037) (lf 1827037)) (lf 16846315707)) (node (node (lf 12416376981) (lf 1144019866924613660) (lf 12416376981) (lf 12416376981)) (node (lf 35738356228145) (lf 90169080578056) (lf 35738356228145) (lf 35738356228145)) (node (lf 1990891) (lf 1071953475719905328) (lf 1990891) (lf 1990891)) (lf 3195149)) (node (node (lf 3557105701) (lf 8855364989270316662824) (lf 3557105701) (lf 3557105701)) (node (lf 8560226109437932765320) (lf 792710504392294412) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 7315742763) (lf 3539279))) (node (node (node (lf 13221568645) (lf 13087752250) (lf 13221568645) (lf 13221568645)) (node (lf 1351139265060569100) (lf 138552290541646) (lf 1351139265060569100) (lf 1351139265060569100)) (node (lf 134704470204565) (lf 140749300826160) (lf 134704470204565) (lf 134704470204565)) (lf 9445818464107210014896)) (node (node (lf 9346855575561) (lf 12885426192) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702591025317) (lf 14966718512) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510321749) (lf 1153018272770555942) (lf 6510321749) (lf 6510321749)) (lf 1153060609606975724)) (node (node (lf 972878685320429716) (lf 16107044892) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 565315) (lf 8781442887394336833544) (lf 565315) (lf 565315)) (node (lf 7852564517) (lf 129754318340146) (lf 7852564517) (lf 7852564517)) (lf 3490077)) (node (node (lf 1035920284480454790) (lf 7600959377255090946100) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14027366541) (lf 127552744914956) (lf 14027366541) (lf 14027366541)) (lf 16175177963) (lf 3514795))) (node (node (node (lf 11208351879) (lf 17046986878) (lf 11208351879) (lf 11208351879)) (node (lf 130853293572238) (lf 122606285029384) (lf 130853293572238) (lf 130853293572238)) (node (lf 1777863) (lf 1044949473497514064) (lf 1777863) (lf 1777863)) (lf 68727329169461)) (node (node (lf 3422724115) (lf 1144046255204073488) (lf 3422724115) (lf 3422724115)) (node (lf 3825639465) (lf 14161576004) (lf 3825639465) (lf 3825639465)) (node (lf 1843423) (lf 97867943788586) (lf 1843423) (lf 1843423)) (lf 1153061709118619870)) (node (node (lf 1279038238836817932) (lf 9371783745845017919518) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125908377182341) (lf 78074720927756) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040927463) (lf 2097214) (lf 16040927463) (lf 16040927463)) (lf 3326247)) (node (node (lf 57728185999397) (lf 9371810782835944980538) (lf 57728185999397) (lf 57728185999397)) (node (lf 100949364644900102929465414) (lf 17181032462) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 132507192090831) (lf 3375473)))) (node (node (node (node (lf 1138821) (lf 3473791) (lf 1138821) (lf 1138821)) (node (lf 128105521160357) (lf 7822347334334842257472) (lf 128105521160357) (lf 128105521160357)) (node (lf 62127843434513) (lf 101165002326036) (lf 62127843434513) (lf 62127843434513)) (lf 62129856913489)) (node (node (lf 900812293645844612) (lf 1144001175226662928) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 102816485367955) (lf 122606553661476) (lf 102816485367955) (lf 102816485367955)) (node (lf 15101272265) (lf 97867541135396) (lf 15101272265) (lf 15101272265)) (lf 139654554599654)) (node (node (lf 14295670933) (lf 864790088797028380) (lf 14295670933) (lf 14295670933)) (node (lf 4362592315) (lf 6493893499862860808200) (lf 4362592315) (lf 4362592315)) (node (lf 876647) (lf 8781478938181588418608) (lf 876647) (lf 876647)) (lf 3195139)) (node (node (lf 123708011454623) (lf 98967321215016) (lf 123708011454623) (lf 123708011454623)) (node (lf 128107132035271) (lf 90169349013516) (lf 128107132035271) (lf 128107132035271)) (node (lf 128108608430249) (lf 1044949469739221054) (lf 128108608430249) (lf 128108608430249)) (lf 3506497))) (node (node (node (lf 1409359877) (lf 10603487262) (lf 1409359877) (lf 1409359877)) (node (lf 1053944578863022218) (lf 116561655005256) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 132506252353737) (lf 792724804620124198) (lf 132506252353737) (lf 132506252353737)) (lf 141303419363537)) (node (node (lf 1171471) (lf 1135006070465789968) (lf 1171471) (lf 1171471)) (node (lf 31339638464533) (lf 950356289538883622) (lf 31339638464533) (lf 31339638464533)) (node (lf 1810587) (lf 1153035864822644772) (lf 1810587) (lf 1810587)) (lf 1711436586065756268)) (node (node (lf 10805747849) (lf 1144024264971190300) (lf 10805747849) (lf 10805747849)) (node (lf 1441187619047669808) (lf 1153011673687425032) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1990819) (lf 8560226095687728234544) (lf 1990819) (lf 1990819)) (lf 3293455)) (node (node (lf 125906229436549) (lf 9371954888128416448552) (lf 125906229436549) (lf 125906229436549)) (node (lf 1663051) (lf 8707655913298387664908) (lf 1663051) (lf 1663051)) (lf 15906726091) (lf 3342673))) (node (node (node (lf 11074183301) (lf 13423370312) (lf 11074183301) (lf 11074183301)) (node (lf 11879637135) (lf 131955623329876) (lf 11879637135) (lf 11879637135)) (node (lf 9002984002601856041108) (lf 12349341752) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1990771)) (node (node (lf 44531361898505) (lf 1080973869248479248) (lf 44531361898505) (lf 44531361898505)) (node (lf 1098979476296319140) (lf 1004417077924724784) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6241820701) (lf 11140579366) (lf 6241820701) (lf 6241820701)) (lf 1153060609204256988)) (node (node (lf 1269787) (lf 8264898036627138740254) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 1153022668803866632) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 1153055656971763762) (lf 15638241477) (lf 15638241477)) (lf 3440927)) (node (node (lf 22542605918217) (lf 113261777895476) (lf 22542605918217) (lf 22542605918217)) (node (lf 15906611397) (lf 17181016076) (lf 15906611397) (lf 15906611397)) (lf 16980517101) (lf 3309923))) (node (node (node (lf 7305658333200028598407) (lf 98959536390160) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7583703081) (lf 1004399483054063624) (lf 7583703081) (lf 7583703081)) (node (lf 2023635) (lf 6789149506826970382372) (lf 2023635) (lf 2023635)) (lf 139104664576181)) (node (node (lf 12013723795) (lf 837756396002066460) (lf 12013723795) (lf 12013723795)) (node (lf 12953526453) (lf 15571083368) (lf 12953526453) (lf 12953526453)) (node (lf 1843297) (lf 9002839863767970807850) (lf 1843297) (lf 1843297)) (lf 141304359002353)) (node (node (lf 1279072873654419468) (lf 9371810767442782191646) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 13893181639) (lf 6567707499954620760076) (lf 13893181639) (lf 13893181639)) (node (lf 16577847527) (lf 17181474884) (lf 16577847527) (lf 16577847527)) (lf 3244337)) (node (node (lf 57727649128457) (lf 9298086856935755857978) (lf 57727649128457) (lf 57727649128457)) (node (lf 100949364644899552838074382) (lf 90169885884436) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 16175194343) (lf 3277173)))) (node (node (node (node (lf 1138823) (lf 102265520603152) (lf 1138823) (lf 1138823)) (node (lf 128104984289417) (lf 9298086860234290741312) (lf 128104984289417) (lf 128104984289417)) (node (lf 62128917192721) (lf 134150351650836) (lf 62128917192721) (lf 62128917192721)) (lf 62129722695729)) (node (node (lf 9597722763) (lf 900812289282998288) (lf 9597722763) (lf 9597722763)) (node (lf 837768498751226002) (lf 122607895838776) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1007709) (lf 8560118002699601379364) (lf 1007709) (lf 1007709)) (lf 8523833403)) (node (node (lf 188423) (lf 1144013269854748700) (lf 188423) (lf 188423)) (node (lf 8523358271) (lf 738678308946083848) (lf 8523358271) (lf 8523358271)) (node (lf 1925349) (lf 114361021104176) (lf 1925349) (lf 1925349)) (lf 3293443)) (node (node (lf 319523) (lf 8265006128515753967656) (lf 319523) (lf 319523)) (node (lf 114912455598217) (lf 91268860657676) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506789159081) (lf 1071986461069115454) (lf 132506789159081) (lf 132506789159081)) (lf 3195205))) (node (node (node (lf 2483134469) (lf 837761900606865448) (lf 2483134469) (lf 2483134469)) (node (lf 2885984269) (lf 138551887888456) (lf 2885984269) (lf 2885984269)) (node (lf 1728707) (lf 1044926383753330726) (lf 1728707) (lf 1728707)) (lf 132507057856689)) (node (node (lf 9961593097067841052678) (lf 1008908577555300368) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 11363716797751741530132) (lf 140752454991910) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1728715) (lf 93469628776486) (lf 1728715) (lf 1728715)) (lf 1711436585663037532)) (node (node (lf 14563844233) (lf 13825064988) (lf 14563844233) (lf 14563844233)) (node (lf 141300197695649) (lf 8560036922513145774088) (lf 141300197695649) (lf 141300197695649)) (node (lf 7315726437) (lf 8707908134668730171440) (lf 7315726437) (lf 7315726437)) (lf 3457297)) (node (node (lf 8412526037914533249156) (lf 139649252048936) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15772278987) (lf 97865930522636) (lf 15772278987) (lf 15772278987)) (lf 16040943787) (lf 3539285))) (node (node (node (lf 1006706695) (lf 14228676692) (lf 1006706695) (lf 1006706695)) (node (lf 16040419495) (lf 131956428636256) (lf 16040419495) (lf 16040419495)) (node (lf 729111) (lf 13154648132) (lf 729111) (lf 729111)) (lf 16443662515)) (node (node (lf 44533509398541) (lf 13825064976) (lf 44533509398541) (lf 44533509398541)) (node (lf 4228325427) (lf 140751649767472) (lf 4228325427) (lf 4228325427)) (node (lf 16980386013) (lf 129753513033766) (lf 16980386013) (lf 16980386013)) (lf 14093884496544365527102)) (node (node (lf 3959660571) (lf 8264952079822667284510) (lf 3959660571) (lf 3959660571)) (node (lf 14295834821) (lf 129751499767816) (lf 14295834821) (lf 14295834821)) (node (lf 15906676901) (lf 134152767569976) (lf 15906676901) (lf 15906676901)) (lf 3178789)) (node (node (lf 57727649128487) (lf 9298113875234985246772) (lf 57727649128487) (lf 57727649128487)) (node (lf 1062970472298791108) (lf 1071944681774759950) (lf 1062970472298791108) (lf 1062970472298791108)) (lf 69826572574799) (lf 3228009))) (node (node (node (lf 9740205138888510980100) (lf 113254932381712) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 35737416572945) (lf 140752454746120) (lf 35737416572945) (lf 35737416572945)) (node (lf 1826967) (lf 6494019616045590200356) (lf 1826967) (lf 1826967)) (lf 139104664330421)) (node (node (lf 46732801122323) (lf 1008893184392282140) (lf 46732801122323) (lf 46732801122323)) (node (lf 1531963) (lf 15973736558) (lf 1531963) (lf 1531963)) (node (lf 1585320401457348688) (lf 127554758180906) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 141304358904001)) (node (node (lf 10551960982613777399822) (lf 116558836432926) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 13893165191) (lf 9002677717688710758412) (lf 13893165191) (lf 13893165191)) (node (lf 15503777959) (lf 134154378182736) (lf 15503777959) (lf 15503777959)) (lf 3359031)) (node (node (lf 92919941079177) (lf 9371954898024021098554) (lf 92919941079177) (lf 92919941079177)) (node (lf 113813078204559) (lf 6789167512429386874900) (lf 113813078204559) (lf 113813078204559)) (lf 140203773485263) (lf 3219847)))) (node (node (node (node (lf 1204363) (lf 131952334995472) (lf 1204363) (lf 1204363)) (node (lf 8560118005452542083208) (lf 8855446067257749012544) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14027448521) (lf 747687708834709540) (lf 14027448521) (lf 14027448521)) (lf 13577312605488242360368)) (node (node (lf 10403045515) (lf 11274616848) (lf 10403045515) (lf 10403045515)) (node (lf 1089973376418857106) (lf 17181696160) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 679963) (lf 114360215797796) (lf 679963) (lf 679963)) (lf 16980598971)) (node (node (lf 10671546515) (lf 12482723868) (lf 10671546515) (lf 10671546515)) (node (lf 69823216705567) (lf 1044923083607834632) (lf 69823216705567) (lf 69823216705567)) (node (lf 1925351) (lf 134152230699056) (lf 1925351) (lf 1925351)) (lf 3227913)) (node (node (lf 1368227) (lf 8265042157312772997160) (lf 1368227) (lf 1368227)) (node (lf 119311039013001) (lf 93467883945996) (lf 119311039013001) (lf 119311039013001)) (node (lf 1049465172316979368) (lf 8781713156148537688168) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3342661))) (node (node (node (lf 4630814725) (lf 1144013272338382900) (lf 4630814725) (lf 4630814725)) (node (lf 7315267621) (lf 123159127523406) (lf 7315267621) (lf 7315267621)) (node (lf 64327135043605) (lf 11812470832) (lf 64327135043605) (lf 64327135043605)) (lf 141303419314385)) (node (node (lf 10671480967) (lf 900825483422728208) (lf 10671480967) (lf 10671480967)) (node (lf 99517816152213) (lf 950357389721616432) (lf 99517816152213) (lf 99517816152213)) (node (lf 1663131) (lf 7674638259462424887334) (lf 1663131) (lf 1663131)) (lf 141304224719085)) (node (node (lf 14564139169) (lf 14227767324) (lf 14564139169) (lf 14564139169)) (node (lf 140750441873568) (lf 96766150443016) (lf 140750441873568) (lf 140750441873568)) (node (lf 7852630117) (lf 101167015591986) (lf 7852630117) (lf 7852630117)) (lf 3375389)) (node (node (lf 11342766215) (lf 9297996781644673400884) (lf 11342766215) (lf 11342766215)) (node (lf 15906463941) (lf 9002839847275296391180) (lf 15906463941) (lf 15906463941)) (lf 1941613) (lf 3408225))) (node (node (node (lf 10134560903) (lf 16107724912) (lf 10134560903) (lf 10134560903)) (node (lf 130853696258214) (lf 138554572243056) (lf 130853696258214) (lf 130853696258214)) (node (lf 974871) (lf 15973220462) (lf 974871) (lf 974871)) (lf 2007157)) (node (node (lf 10035389090457605750796) (lf 1135030259721961488) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 11437512784544570687510) (lf 1044957721445335096) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 794719) (lf 1153049059096592422) (lf 794719) (lf 794719)) (lf 141304358985967)) (node (node (lf 12550660251) (lf 7822257243650597011486) (lf 12550660251) (lf 12550660251)) (node (lf 117111478853765) (lf 1044909887320473608) (lf 117111478853765) (lf 117111478853765)) (node (lf 9003074085041038983332) (lf 13959299134) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3162407)) (node (node (lf 31339370061861) (lf 131953475846196) (lf 31339370061861) (lf 31339370061861)) (node (lf 1062970471896088716) (lf 7674638246268285353998) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 13503521126143666995278) (lf 3162479))) (node (node (node (lf 9740205152083120300036) (lf 139646432673808) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 11216124835161333628944) (lf 14966423564) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 9076798002143725928598) (lf 6789194542823244169252) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 1135041812513849524)) (node (node (lf 10182981059645083369476) (lf 864783491727163420) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 102816351084699) (lf 2097375) (lf 102816351084699) (lf 102816351084699)) (node (lf 141302345441441) (lf 17181261866) (lf 141302345441441) (lf 141302345441441)) (lf 141304224555201)) (node (node (lf 88521357582479) (lf 131951999451166) (lf 88521357582479) (lf 88521357582479)) (node (lf 44535120437257) (lf 10738565132) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282160193960349040712) (lf 17181769832) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3391803)) (node (node (lf 128104984289447) (lf 139650460008506) (lf 128104984289447) (lf 128104984289447)) (node (lf 8781650092566125265038) (lf 6789194534027151147028) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 17114718439) (lf 3441021))))) (node (node (node (node (node (lf 155659) (lf 3383707) (lf 155659) (lf 155659)) (node (lf 97318121808009) (lf 8855337980866691924032) (lf 97318121808009) (lf 97318121808009)) (node (lf 44535523123217) (lf 1153018271562596372) (lf 44535523123217) (lf 44535523123217)) (lf 62129856946281)) (node (node (lf 13490004101) (lf 1008893184392282128) (lf 13490004101) (lf 13490004101)) (node (lf 131954281685160) (lf 950356288330924052) (lf 131954281685160) (lf 131954281685160)) (node (lf 15101272277) (lf 8707655926492527198244) (lf 15101272277) (lf 15101272277)) (lf 1040503)) (node (node (lf 117110136283283) (lf 1134999473395925020) (lf 117110136283283) (lf 117110136283283)) (node (lf 137451504222362) (lf 6493884492663606050824) (lf 137451504222362) (lf 137451504222362)) (node (lf 9445746397716005126304) (lf 101166881374256) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 1157564758318907584)) (node (node (lf 999886538786652302) (lf 6862999535715749363752) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 99135754527527676485877768) (lf 140748226920460) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 13282160193960214593576) (lf 17181868148) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3408193))) (node (node (node (lf 7158066364012550996100) (lf 1335324) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550758539) (lf 139650862661696) (lf 12550758539) (lf 12550758539)) (node (lf 15101206729) (lf 1044925284241702948) (lf 15101206729) (lf 15101206729)) (lf 132507192107185)) (node (node (lf 1946296333) (lf 927840484519739408) (lf 1946296333) (lf 1946296333)) (node (lf 29140480991253) (lf 14966620196) (lf 29140480991253) (lf 29140480991253)) (node (lf 1810643) (lf 17181212708) (lf 1810643) (lf 1810643)) (lf 16846250171)) (node (node (lf 10805764233) (lf 954873077803057180) (lf 10805764233) (lf 10805764233)) (node (lf 1441187619047669808) (lf 738665109840494600) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1925315) (lf 7674728336952530599984) (lf 1925315) (lf 1925315)) (lf 3244301)) (node (node (lf 88255274414891845003001860) (lf 116559507521576) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8560262138234951729288) (lf 7231916387398939181068) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 7449960491) (lf 3211601))) (node (node (node (lf 10000375941) (lf 12886237248) (lf 10000375941) (lf 10000375941)) (node (lf 11879669927) (lf 139651802185806) (lf 11879669927) (lf 11879669927)) (node (lf 9003002018649834406084) (lf 11946688562) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 8892402629997261095088)) (node (node (lf 26939175854093) (lf 1135012667535654928) (lf 26939175854093) (lf 26939175854093)) (node (lf 134702591025301) (lf 950367285326413872) (lf 134702591025301) (lf 134702591025301)) (node (lf 8389402717) (lf 101166210285606) (lf 8389402717) (lf 8389402717)) (lf 1153060609606975708)) (node (node (lf 972878684649324680) (lf 16912449564) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1614019) (lf 97865662087176) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 134152364916786) (lf 6778560549) (lf 6778560549)) (lf 3522845)) (node (node (lf 1384489) (lf 8265042163909842763828) (lf 1384489) (lf 1384489)) (node (lf 15906611409) (lf 129751768203276) (lf 15906611409) (lf 15906611409)) (lf 16980484331) (lf 3539297))) (node (node (node (lf 13355835527) (lf 17047249022) (lf 13355835527) (lf 13355835527)) (node (lf 1450033) (lf 1004392885984198664) (lf 1450033) (lf 1450033)) (node (lf 2023641) (lf 1071971071261786192) (lf 2023641) (lf 2023641)) (lf 13724904574675183108148)) (node (node (lf 10403094675) (lf 16912449552) (lf 10403094675) (lf 10403094675)) (node (lf 4362543145) (lf 14966882372) (lf 4362543145) (lf 4362543145)) (node (lf 1827023) (lf 9002812842170206535722) (lf 1827023) (lf 1827023)) (lf 1153061709118554334)) (node (node (lf 10478164980977407000588) (lf 7379562407478526738462) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8412670170696942895236) (lf 7674485122781442850828) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577798375) (lf 114362363281476) (lf 16577798375) (lf 16577798375)) (lf 3195179)) (node (node (lf 57727112224777) (lf 109963645616186) (lf 57727112224777) (lf 57727112224777)) (node (lf 100948774286038799349235726) (lf 10738630676) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 16175194347) (lf 3457393)))) (node (node (node (node (lf 1204357) (lf 3506559) (lf 1204357) (lf 1204357)) (node (lf 128104447385737) (lf 8265069192104676802624) (lf 128104447385737) (lf 128104447385737)) (node (lf 62128917192777) (lf 1153022669609173012) (lf 62128917192777) (lf 62128917192777)) (lf 62129856913457)) (node (node (lf 1006739467) (lf 810740295393411088) (lf 1006739467) (lf 1006739467)) (node (lf 133603213615283) (lf 122606687879206) (lf 133603213615283) (lf 133603213615283)) (node (lf 1843417) (lf 8560090981101837107236) (lf 1843417) (lf 1843417)) (lf 2056315)) (node (node (lf 117110136283269) (lf 1008905279020367900) (lf 117110136283269) (lf 117110136283269)) (node (lf 35738356244511) (lf 78074452492296) (lf 35738356244511) (lf 35738356244511)) (node (lf 942183) (lf 9002839867066505691184) (lf 942183) (lf 942183)) (lf 3227907)) (node (node (lf 15101075617) (lf 9297969753449839362088) (lf 15101075617) (lf 15101075617)) (node (lf 114912455614601) (lf 7231862344203410636812) (lf 114912455614601) (lf 114912455614601)) (node (lf 132506789388489) (lf 140751447654462) (lf 132506789388489) (lf 132506789388489)) (lf 3522881))) (node (node (node (lf 2483101701) (lf 10940039198) (lf 2483101701) (lf 2483101701)) (node (lf 3288686629) (lf 123158724870216) (lf 3288686629) (lf 3288686629)) (node (lf 1080987069898670280) (lf 828753601639153702) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 141303419363505)) (node (node (lf 43432789811215) (lf 1144013269854748688) (lf 43432789811215) (lf 43432789811215)) (node (lf 64325255864357) (lf 1004399485067329574) (lf 64325255864357) (lf 64325255864357)) (node (lf 1827019) (lf 1153049058962374692) (lf 1827019) (lf 1827019)) (lf 1711436586065756252)) (node (node (lf 12416458901) (lf 954876376337989660) (lf 12416458901) (lf 12416458901)) (node (lf 175926222979120) (lf 6494001586253917896712) (lf 175926222979120) (lf 175926222979120)) (node (lf 1597603) (lf 8707800048277673082928) (lf 1597603) (lf 1597603)) (lf 3326223)) (node (node (lf 810740302977712260) (lf 131952670539816) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1695947) (lf 9002803818478277361676) (lf 1695947) (lf 1695947)) (lf 15906726059) (lf 3391829))) (node (node (node (lf 13221666949) (lf 1008919579315667022) (lf 13221666949) (lf 13221666949)) (node (lf 16040468647) (lf 138552693194836) (lf 16040468647) (lf 16040468647)) (node (lf 9003002017000365523092) (lf 101165807681592) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 7852679219)) (node (node (lf 44533509398543) (lf 13422362640) (lf 44533509398543) (lf 44533509398543)) (node (lf 1098979476296319124) (lf 1044951123838697520) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 8389369885) (lf 107763280150566) (lf 8389369885) (lf 8389369885)) (lf 2089087)) (node (node (lf 2080612379) (lf 8855193846986918133790) (lf 2080612379) (lf 2080612379)) (node (lf 11953940559313576148996) (lf 107761266884616) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638241445) (lf 12348538936) (lf 15638241445) (lf 15638241445)) (lf 3473695)) (node (node (lf 57727112241189) (lf 9298086853637220974644) (lf 57727112241189) (lf 57727112241189)) (node (lf 14832672909) (lf 9002947933666353479692) (lf 14832672909) (lf 14832672909)) (lf 16980484325) (lf 3342691))) (node (node (node (lf 1122313) (lf 102258473926672) (lf 1122313) (lf 1122313)) (node (lf 4362477585) (lf 1004403881100640264) (lf 4362477585) (lf 4362477585)) (node (lf 1728663) (lf 91270471270436) (lf 1728663) (lf 1728663)) (lf 134706483601589)) (node (node (lf 12013756563) (lf 864777994168942620) (lf 12013756563) (lf 12013756563)) (node (lf 12416622761) (lf 15839420524) (lf 12416622761) (lf 12416622761)) (node (lf 12986944728738600517712) (lf 11409014826) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 141304359002337)) (node (node (lf 1302559) (lf 109961766567966) (lf 1302559) (lf 1302559)) (node (lf 15503794375) (lf 6789068428839538032652) (lf 15503794375) (lf 15503794375)) (node (lf 16040911047) (lf 127557308317776) (lf 16040911047) (lf 16040911047)) (lf 3309873)) (node (node (lf 57728185999369) (lf 116560715481146) (lf 57728185999369) (lf 57728185999369)) (node (lf 131405666967751) (lf 7231862348601457147924) (lf 131405666967751) (lf 131405666967751)) (lf 140203907735759) (lf 3252619)))) (node (node (node (node (lf 1204359) (lf 105564055535632) (lf 1204359) (lf 1204359)) (node (lf 6789194545579406164104) (lf 9371873836529263165504) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12396716473473078771784) (lf 17181081620) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 62129722499121)) (node (node (lf 10403029131) (lf 927833887449874448) (lf 10403029131) (lf 10403029131)) (node (lf 1089973376486105250) (lf 1728672) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 761883) (lf 1153022670682914852) (lf 761883) (lf 761883)) (lf 17114833147)) (node (node (lf 1237139) (lf 864793387331960860) (lf 1237139) (lf 1237139)) (node (lf 69823350956063) (lf 792721504474628104) (lf 69823350956063) (lf 69823350956063)) (node (lf 1990885) (lf 127555160834096) (lf 1990885) (lf 1990885)) (lf 3350935)) (node (node (lf 352291) (lf 8855301938875533361192) (lf 352291) (lf 352291)) (node (lf 128107668906181) (lf 8560036924712169029644) (lf 128107668906181) (lf 128107668906181)) (node (lf 1080992019110461640) (lf 8707908152260916215888) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3227973))) (node (node (node (lf 4630618117) (lf 1080962877555081268) (lf 4630618117) (lf 4630618117)) (node (lf 7315218469) (lf 139651399532616) (lf 7315218469) (lf 7315218469)) (node (lf 1990867) (lf 140748629737510) (lf 1990867) (lf 1990867)) (lf 141303419347153)) (node (node (lf 9961593097067773902854) (lf 1080966172666970128) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 101716973740197) (lf 14161362986) (lf 101716973740197) (lf 101716973740197)) (node (lf 2056403) (lf 6789194543922755797030) (lf 2056403) (lf 2056403)) (lf 141304224768245)) (node (node (lf 14564139157) (lf 1135020364117164060) (lf 14564139157) (lf 14564139157)) (node (lf 141300197630113) (lf 1153012773199069192) (lf 141300197630113) (lf 141300197630113)) (node (lf 7852597349) (lf 8781695110963702595632) (lf 7852597349) (lf 7852597349)) (lf 3522833)) (node (node (lf 1026919682161262724) (lf 7379535397975390371892) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 13893197963) (lf 9002812825677532119052) (lf 13893197963) (lf 13893197963)) (lf 16846250155) (lf 3424599))) (node (node (node (lf 2617319431) (lf 15033720928) (lf 2617319431) (lf 2617319431)) (node (lf 16040419471) (lf 138553498501216) (lf 16040419471) (lf 16040419471)) (node (lf 778263) (lf 13959954512) (lf 778263) (lf 778263)) (lf 16577880243)) (node (node (lf 44533509398537) (lf 14227767312) (lf 44533509398537) (lf 44533509398537)) (node (lf 3825623079) (lf 140752455073840) (lf 3825623079) (lf 3825623079)) (node (lf 1810645) (lf 130853024677926) (lf 1810645) (lf 1810645)) (lf 14093884494345342271550)) (node (node (lf 3959676955) (lf 8855247890182446678046) (lf 3959676955) (lf 3959676955)) (node (lf 15369576645) (lf 17180983304) (lf 15369576645) (lf 15369576645)) (node (lf 16443547845) (lf 17181376568) (lf 16443547845) (lf 16443547845)) (lf 3195173)) (node (node (lf 31338833174537) (lf 123157382692916) (lf 31338833174537) (lf 31338833174537)) (node (lf 990906280788394124) (lf 90169483231246) (lf 990906280788394124) (lf 990906280788394124)) (lf 69826438324303) (lf 3309929))) (node (node (node (lf 79791760605864921497911300) (lf 123151744991248) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 62126769446953) (lf 950340894631034892) (lf 62126769446953) (lf 62126769446953)) (node (lf 2023623) (lf 93469494558756) (lf 2023623) (lf 2023623)) (lf 134705544077493)) (node (node (lf 46731190509573) (lf 1080950779503951900) (lf 46731190509573) (lf 46731190509573)) (node (lf 34638576115755) (lf 16376291444) (lf 34638576115755) (lf 34638576115755)) (node (lf 1585320401457315920) (lf 129753781469226) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 141304358772929)) (node (node (lf 10551960982613777367054) (lf 123155906297886) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8486430125394151096454) (lf 738678309214519308) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870068535266164902) (lf 17181573200) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3424567)) (node (node (lf 128104447402149) (lf 131953878499386) (lf 128104447402149) (lf 128104447402149)) (node (lf 8781650092566125297862) (lf 93468420816916) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 17114718443) (lf 3375485)))) (node (node (node (node (lf 1335435) (lf 1335312) (lf 1335435) (lf 1335435)) (node (lf 8560118009301034123400) (lf 123158187999296) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 15101206735) (lf 765702107344224292) (lf 15101206735) (lf 15101206735)) (lf 13577312604388730732592)) (node (node (lf 11476787339) (lf 1134999473395925008) (lf 11476787339) (lf 11476787339)) (node (lf 1482805) (lf 1004393987374891044) (lf 1482805) (lf 1482805)) (node (lf 1007691) (lf 127554355527716) (lf 1007691) (lf 1007691)) (lf 17114816755)) (node (node (lf 10671546503) (lf 1144016568389681180) (lf 10671546503) (lf 10671546503)) (node (lf 8523341855) (lf 140748226887688) (lf 8523341855) (lf 8523341855)) (node (lf 1990887) (lf 17181311024) (lf 1990887) (lf 1990887)) (lf 3293449)) (node (node (lf 1400995) (lf 8855337967672552390696) (lf 1400995) (lf 1400995)) (node (lf 128107132035209) (lf 8707628891700623392780) (lf 128107132035209) (lf 128107132035209)) (lf 1080992019110232232) (lf 3424585))) (node (node (node (lf 9463472261) (lf 864793393975787578) (lf 9463472261) (lf 9463472261)) (node (lf 7315267597) (lf 9371954909019137376334) (lf 7315267597) (lf 7315267597)) (node (lf 102762089264516544363790356) (lf 936845490254381104) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 141303419314353)) (node (node (lf 13892706439) (lf 927847081589604368) (lf 13892706439) (lf 13892706439)) (node (lf 134702322573477) (lf 950360688256548912) (lf 134702322573477) (lf 134702322573477)) (node (lf 2056347) (lf 8560081975002093977638) (lf 2056347) (lf 2056347)) (lf 141304224719069)) (node (node (lf 14564139145) (lf 1080987063388209180) (lf 14564139145) (lf 14564139145)) (node (lf 140750441808032) (lf 792708305369038856) (lf 140750441808032) (lf 140750441808032)) (node (lf 7315693637) (lf 8707691962986127622194) (lf 7315693637) (lf 7315693637)) (lf 3391773)) (node (node (lf 15503532199) (lf 7600923348458071916596) (lf 15503532199) (lf 15503532199)) (node (lf 13624713357) (lf 9395748876) (lf 13624713357) (lf 13624713357)) (lf 8389533805) (lf 3440993))) (node (node (node (lf 11208302727) (lf 1135039058432458864) (lf 11208302727) (lf 11208302727)) (node (lf 1071953479747289230) (lf 139654083887216) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 103367511432038938879508502) (lf 16375873652) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 68727329415253)) (node (node (lf 10035389090457605750792) (lf 1144037459110920208) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 11437512784544167936022) (lf 140752455139384) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 778319) (lf 96768432144426) (lf 778319) (lf 778319)) (lf 141304358953199)) (node (node (lf 12550627475) (lf 8264979101420431556638) (lf 12550627475) (lf 12550627475)) (node (lf 15369674949) (lf 9002947931467330224136) (lf 15369674949) (lf 15369674949)) (node (lf 7449944167) (lf 15570108478) (lf 7449944167) (lf 7449944167)) (lf 3211559)) (node (node (lf 26940786647049) (lf 138550545711156) (lf 26940786647049) (lf 26940786647049)) (node (lf 1062970472298741900) (lf 8707655914397899292686) (lf 1062970472298741900) (lf 1062970472298741900)) (lf 13503584177088541573198) (lf 3244399))) (node (node (node (lf 11342520455) (lf 756691601501437968) (lf 11342520455) (lf 11342520455)) (node (lf 12953460905) (lf 950367282910494732) (lf 12953460905) (lf 12953460905)) (node (lf 1777753) (lf 96768029491236) (lf 1777753) (lf 1777753)) (lf 1103514964915290292)) (node (node (lf 83418980840616371454885892) (lf 900812289282998300) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 138001260109995) (lf 140751650029648) (lf 138001260109995) (lf 138001260109995)) (node (lf 141302345375905) (lf 6789203556619568693296) (lf 141302345375905) (lf 141302345375905)) (lf 141303419248833)) (node (node (lf 8191075032088930599054) (lf 9298239963929923944478) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 48933166948361) (lf 87970325970956) (lf 48933166948361) (lf 48933166948361)) (node (lf 13282160193960349040680) (lf 130857722298476) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3506491)) (node (node (lf 101716168335497) (lf 9372080998813587701818) (lf 101716168335497) (lf 101716168335497)) (node (lf 8781650092016033906830) (lf 96766955749396) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16040911055) (lf 3473789))))))
set_option maxRecDepth 524288 in
private def p30780 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f9e3f487e6888f136c361435b86b6111a76cc43309b23b626e0ccbf03de3702788c4db0d911f0e3e187c50f1a0cba787c5cd1e1b136c3654f0b88663b62736c31d1b7f13846df410f89c239b2083c10f020e009a784c4d90d953c1e37d8f0585060cea781c3af09813c062de86ca9dff17c43844ee389ba131c3488ee29dfb1cf40b54efb8e8a1f144004dbf9b7e05ca77cc48b02893ba627486f11dd13bde25584ad06093bd6726832a8efb1fec3be4775900e1dd2779c5f71de31a2434585309ddf128c737444b8916112a216c4e5085a1234280478f8f221e3a776c80d0f471fa43d14eeb894205aa774c6970dc93b9e33a84d90d8d3b9613d832e9d8b138c18f8ec49dc71b4c73d84f29dc30c346294edf861a0ca276dc6fd1db53b763778edb89aa141276cc10d089513be242840f09dd3b5e21b84c09dab15ac2cd4ed38136009a768c6990d8d3b3e269842b0a013b362a781b09d8b1a447628da09d97121420884f09b5f11cc23d8dae900b201c4028e709d2b1e143c688070f8a1d243e18e9502e538be2198e2e8ea71e443a94ec9989a317c1578c249d8f12fc36347778fe21dda762cdbd1cdd1fe63fd87f90d613b0e26a8ec18d3a1b1a75fc7850f1a201c3e287490f8605cc24b84f29cd70c547358e709c9b39344024ebd89d636ba75dc4eb1c893ae62748181097e1b92741ce830e913ade350869f0a613ad621b869f0cb53ace27486a30dd53ac621984d708953abe219844a9d5b0d542234eab898e13743c287bb0fee0cac27a86170d613aa62a485d09d4f10cc2234ea58f8a1f0a751c0e905293a860aa81689d3f13a42f886e89d3b13543634e9b8e92201c74cc7850655388e2b285491c453a5e2e9861c9d2b11542794e93825e355a748c5f70bfa14c2747c5f10dc5394e2188e529d1b152c3404e8b8d261aba744c28b1a853a1e1458c468bd3178c2f485309d0b13746d187bb100e1d246d04e5589c23952741c8070f75395627987bb100e1d244028e549cb3133c72c4e818516052a73fcda31cfb0ca43e187c50f1939ee3dd8e79900e201273bc69d1ceb136c2e686c89ce71a44738c4e10d0e0c543694e6f89c21a1c18f86d29cdb1b4c735c805100e1e141944e6982ae1a4c271811305160c6417c877d0ff61d2c0b94e598d0e0c5472c4e678ff61fe2732c4e3061e055c0b94e638ffa1ec42204e618f7a368a72fc6af1cbb37546d147b18fe21ec272dc431090211043d78da29cb313843488e4b0da6395e3fc87fb101139560b9845d0da5394e22087b10fe21d040b44dd59baa1fe23a8c7c50ea139463fd873e9c9f0c4c6d883290e92393640387849c971a443574e49829e36c40b48e478e92201c39e4e45823236ba6fec4e51bf9390e0ad81809c83135c1aa84488ebb01dc3ae87f30e3115d62ba857308f938fe7168655004a14c2710c19d0aea388271ec56b1c4938ee2a585989c7316bc04c822c9c6f02842604e358c6a15242b581fd0b3138c60d08e309c67155c33d4e3181d20b047014e2f89a2112a1a9c34506a50efe1df84c09c5b068415d865505311e6e3dc879a8eab1f3c3aa4e2b87820f4c2604e2986de0ea2713c371004d0d461a2843d06a1367e0d08d9e9c4b15242cc4e238c42166a710c06b0389387e3b687d58fde1f5270ec5a90ba1386e0b0815f004d1c963fa87249c33136c363470b8e16002270bc15f06091c3638680089c2b15542e84e138c1e15fa707ce0f04f938461a28543087a0d4a366c3cd077a1302362c6c509561b323f6c06708f91c4e3cc87e10fd9199e3cc87130fda199a700c19b1c0137fe0cd8dfe8f9f1fcc3ae47618aca1662388c7110ec11c5e28887170f9d16b62d585ad0981383e3ae87f30ed5383632a867a9c17066c32a8559036e003c14c47678fea1d9a704c6390ba10f7e1a380510ab60d9a1ecc3df09520f62703c4910751381639387978fde1e5a701c655053516e60cd80510ab606ca051c5b9014608b2700c5590caa0a6c00781b69bff0a5414b800f0a2e06da6fec4d1090e140a6fdc19700b206ea6fcc7311bef201c3a44df58aca165a6f9c54d0b2d37c62a986c29bdf25f447080af148137b632a82bf0cfd37ae45588d70cca239a6f4c0570ac206ea6f3c21f042e153c2cb45a18caa152c33c459f8b42144c2cf4de583aa07245944de389ca107c1d783f89b9b139c6e64397813202aa1c4c397071211f26f0cac9158e11f26efc5b10c05377635386a50a6116ce6dc81870757056c01343a5875611941d245b18b6616c42604ddb8922051a6ecc49102911ebe3de85878ff61eba2c2c5870a1216126ebc73f1bab1fec3de4dd389d211f436d84c09ba30bbc086814688af117422b86d29b9f139c1b683af083a0fe26e6c36d07f9372e35186e69b93139421384d30a01371e34e86ca9b8b0ebc1ea4dc384ae0c1a6e0cb2f167607645a14dbf8da636f63a887c5101d052e0aa82f88283052c23481408f4f0df41a7841b06071e543fa87a686030c0c25f83009b77157c2d385dc9b7304740ac81869b6f152c2cb4db58b8e36ce2e785309b63138c0a78da69b5f05740c042dd85c60c3414582dc9b5b0a2c15a4dab868a103c1a74da9907620e42984da7862636826d2c60d0c1235e26d1c4dd090213142794d4b861a0a2c6a54da1822605ca04dc097013613026cfc0e90531) (ReplayFast.packedGroup 6 0x8a41834feb815e05c27f4c27f06753f9e0d9856b1fcb002c0e245fb8f3a1d6a2fac5fb0bea14c27f1cfa7015a06127f0c14f02e53f7e1bb847c9fbb044c7364faf9f5e05c27edc375017e378a7ecc51f0cf53f5e08981709fab375c2794fd39d4a13ca7e8c6530cf53f3e04a80aa9f9b11dc1d44fcb86da0fda765ce511cce3b2a7e4cea509e93f1e233847b02853f1623d81449f8712f41ed4fc186ce154c1ed4fbf830e3ef605c80bd004d3eee21083af1ef137162108dc49f7306f40364fb788ca11e40a34f718d0e3dc274bc0ad01963a5c1ff4fb5859616841694fb38f461f027d8c11902913ebe22d83e69f5b095411382170352009a7d5c31902ae3db27d4c4a102e13e9e73c87a10d221754368845907d53e4e24484d90b9a10a472083551f253e9623b83fe9f4711ec0c043858f3e0e127d0c4bb07b93e7e3d1874e9f3b1a6c2604f9b808a00fc1ec4f9989760f6c1ea804b06cd3e5e1ea8f95812a3c5a7c9c3d507b20ecc7c8c04701553e3e1d885309f1b127c3684f8b89461b4a7c4c227060d3e1e044835d07453bbe6fb8e791b433bbc6d04807890e201a7c2c3b50bca0fda7c1c15d030d3e0628f86789ef70c7c7bd8e6e9e8f19747a34f7f87660f5a7bec5510ba13dee407875102ed3de62f983fa9eef1324279814f1eeb1eec6fb81709cf739ec2794f73823a009a7b8c6910da53dbe25e83fe9d973c6c3574ebf875e0fda341c5d3015a0da41f5467d8d06145c33e4e9589420f9a3d7c4f10f5e110272fc11d01e11c5638a87b69cb7133c7454e538b6a08b271fc0510ab606da6f4c6970dc91b8e34b86e29bcb0ee42604dd181e63ac26d6c041008a1122565c06108f9201e26885008feb2b3456547a7868a1e9a3f9c4cd1ca51fc62638e5e8fdf137475f47e989ba3a522d9c4eb0b651f8e2628e5a8fc3068471f47dd85c636b23edc4dd1d951f66378833e8f9b14fc1a947c583a637923c8c1db1bd113de2458dd082eb138c0ba44df89ba13da0ddc195037508960cb8224869f0d141a743e789be0f9a220c431088113d626e84f48da71384369417989c605e20b8c4e302e105de27181768dab138436a46d189c21b4236cc4e10db10fb626f83ec87d7137c1f543e589be0f921f4c4df07d1069e0c981a68ee71e443b947458f8a1d12004c7ef00111c763f7871c8e1f1fd4387470d8fea1c323cac7f50f291ce63fa87388eaf1fd43ab47cb8fea1f6a3b4c7e90ed11cd63f4873488bf1fc422f47718fe21dc23bdc8070ef51e0e3c187e28f731e0c3ec47ad8f061eb23cec7830f391eae3dc87aa8e5b1ee4396471f8f721c7a39dc7e10e7514463f985108e171fcc38547c98fe61f72394c7f30e5114463e485108f6f1f34288470f8f96144222fc7b708bd002638780089cdb1a540ab8e6c89df13742774f6d822605ce271817289e313742784f6b803a0a6a7b4c48909ae3ab27b3c11903011b5e27086d69b4f138c6d3435b89b20d6a721c4eb1c853a8e0d08ea29dbb13a476e4edb89ca3b6a708c03b1c2137b62ac8dec9c0706847014e01857e3802705c2bf1c15372e2748dca836f066c0db41b5833606d21b3c34706cd196e21b865a81e310e407841b1833606c20d9c19b036506be0cd81ae838b06740e2450789ca141a282c4e50a09140e27285028a031394280444f8866113a224c43308911136219844c87f3139c1fc437786920dda116c19f04590fee27383fa87ef139c1fb43fd89ce0ff21ffc4e707fd1bae27486ea8dc713a437146e789d21b9a14dc1a105350a760d0829c8533068414c429583420a5214bc1a1052d0616275818482ff13ac0bf418189d606020c1c4eb03051b9627486e48dd313a43744f5f891a3d7a75ac6891d6938e60cf8e388147067c0514dc9891a37226dcc4eb1b713d9608b8142830f13ac0c34f63875e0f6a7b0c51f0b310d6e219867106b53bf615882b319252b4e21e8ad29cc7199473147498e92201c77e4f5f89ca134c21385029ebb133c7504f4d8cca3d327adc14f1d89398e21884cf1cc53d663d988009d9f13947674f57829e05a27aac54f0b353d4e34884cf0d5d398e35780f91cc53d4627486a30dc93d3e1d283a30a9615a42cc4f4d899e394a279c4dd09e53d2e1d78f4989a6107c1ea4ecd83363b327a3c0f31d5d1a6e34d86990a613d1625684bf0d951e7e3f8879e8b8717242e14f438f8e3a843a3c7910e8d3c7626a8f1c8b87170c2984f41829e368265ec6ed0d2e32f278ac6971e293c4e27284d50df21412747c4e91e2532f62748e8e95972b2c65e8e2108f93cf634a84e106363cf279fc4c90d2a055418e8e559caa11542298dbe9e7b1a1c3694f3b8d2a0c6c7404ed989163b6279cc4eb095a060221fc431087d3cde27584d5091e062c2824f3580e20382799ce510f0d3cc62d48ef09e5f04e45a1438786d20e1a796c19b05993cae07c81689e470b3479182ce9ca703e4729471580121ee438a4f2985ce0cb2793c69d1e293b6633a8ed8889710cc26c844a9e4b05841d984c09b43138c18f8da08ff707bc596473f8f7a1fec39f816a9e4701340d94f219ca21cca3d9c7c50f651cde3c887368f43201c3d04f1f807e02aa78ec6f908593916272818b1c893c562748f149e37128c24a81689e330aac0b44ead88663ab2720c4331c813c5e02580aa9e2b1bb4789c5f10dcd)) (q (ReplayFast.packedGroup 6 0x121484d484f890a137a406c4090baa2034368845308b213c47d983e4901b203440787a31d4a0f9422884f09057132473e84f2904b2e8c63f82411a31006626d801890371f8464a8c7103ae2ca23f0c7e10396078c59a47e19696073466440198d2e1bc42748ccd165e0d2c774846d0982146400c86e70fc2434417e8d488fc31a5c3788ccd165e1b1c00985190fc206dc0d982c51fd11f866668b2f0026008405586970de213a46668b2f06963ba423684c10d8e0d1c29380250a320064345868908f6119c37383d70802430c82687e105320a741338ee705823fdc0ae814700de206c41088551052131424080a72195206e2e9882b104a206c08980a701c21cc46fb87a11f52180442750b98022007c0554ccd833e066c008801f0342006405590c2965f1bc434b90e119992c8659781e103aa07b45904b2fa172079c0e78b2ea1cf439c68f50b9a1722c8a873cca704762f32872c559058a19fa871cc9f178a08ec68b50e189b6173c36450cf825a0872861cc8d19ca08d45da5009a186329a779cc9d046a2f0a6d9c2d301d20a72666cee90de21a5c77947d9999a1f645ce823717191f6611c87d8999b2f1c650823519ed1d262aa86c4803300643a486f10d2e1b9c12582ed0675006637886970dce3ba434590e100320a243448301108621146d940198de21a5c37390e10b52433c3a48ee90d160bd4871801921a2333480481c4a1c743843a482890ce6155417682cca1c31bc434b8f10a0130bac8044ccd999a32d286fc2eb1fd1433e16d90cea1bb188471250d1833e16d4868822ca1b735846778239177d006600c801b1de143662aa90a90365435e6888c99047a358286ac04321a715540d94b73807200f401a8b72999b0bdc66650d180423bc23d7c4810f5d433e3788d64a19b0bdc67e50cb89e20384864c7370f8d431e0c481809cc3120473050c5883e1402861cbcd218308d467e50b385b631ba7fbc18f1db53fd62ac81b09a7f32745e1823b1a291f661208c768e930a243ec87490516210c42284db1a7d3cc602481ae9a7f3ba423386f10d2e1b9c7fa86c91be23cc23eccee908ce1bc434b86e706023bdc0cf8ff51fee0d1c12584490fb204bc19d474985121bc441d88390e923bdc7fb474992221bc434b86e713761d2412588ab014e34fc5ce82f7177d34fe774846d08ce1a5c37884e909b642bc7fa4749867e26ec0aa8189031e419c45590b31f56029c26487489917029c4454bb3845e08cc1188c8b1a7e3ff45d950bf81363e426f8c4d90ce237c475347f382aa1fca85ec085217701fc01350b983b631aa85bc9110516247285ac207035d3d5e26490071ead419e8338958a167275c14589f0a163007408850af8136420c05550ad8aaa06c2855c047022142a600880131de105b626884870a0905960b2849702d9429e2b3868ca14b13642e486710d85428e37386e90d163ada850c04d089d427e02680510891427680f84f2a137131c27844998e9e1e8c3a684e3015e0da422f849907cd426624f83e4a12f061425e847907fd425632a90938aa219ea848c2970cb2195c372508f895612b41834dbd863e36f47a0508d837e15da845ce41085d047e6dc811f030e16cc25e837507f1047e23c811f07f242261db8026a10f0ff41fd8479097a061a720c4891c81421628e8596a107011c0258448a103152410d43ab823a06140c1811f075541fe77886e8a0fb3adc83dc6e51de73bcc373500d8226053c18f900d02e541e625d83d4a0ef0574182507582ba060a839c46908f20e9a838c00f053141be6238be7054e3092836c6fb1ce941ae12b81869dc71a1c771411d82b204740c050698cca1f8a833c28b12c117ee2fd834e9cbf056472f5065845e34026d9c5a91b65418e26d8ec0a0c3160403b905f8e3e1f5a82ec69d0609416e25d86e6a0b3175436b505782be0a627facee90d2e1a243638ff50d91415632c82989ee7047c7b94f3b9e761df44048f3c9d731bdc82a850508ce11a475c5055895a12ac7d186e4a0a717c4322503989a640e2810c0c1030505e68108178a09b413482a905319bd4156117823b1739414e11a8ba2a09b31fc8268c76a0a308bc11e8cf6a09f08dc68c504d84622e32825c04d209315640db5047892a13ca822c39b071a11f2821c5690ace11f2820c5ff07f540fe6c38d490552329a81ec555036d40ee531831f13013d667ac8e4aa07310ac283503782aa133c0b55035882a13d2819c4c91ead40c633986c49f333c7426a842b0b9a3e6473a502f8b9a3712730ce8320211dce7288e60856b11043da87730569408e26690231b453fde34b8ff71d81401e803873ca05b0124055502b813e009a814c0c107fd409e3488e628a2314443c950258b5e3852811c7bd1ca23d5a810cf9f07d5407e77787baa03b10841fd501b8696130280cc5590cf1405e175821ea02b1bd4809c5f11b95404626284f0a01f17bc1fb500d9d06368a6decdbd0dad402e3328e8a8c3b15e430e5009849e0cea803cdf71f55401623d8186a007368c3bcc31902ae1eec6fb8f6c8eef1de43bb87512003202c6d04fff82ae0c7434a8e549ffb15547fdc049036d02260418089004d164e2c685930a613fe60de82169fef1b242a88ee91e621b9a7fac5510cfd3fce3db879b069d3fc62c9835707413fbe35183049f5302bc7d483e89fdb) (ReplayFast.packedGroup 6 0x1b27dcc3711f71444e3188ffd0441442e85681b10ab21b0a880c62d04c143ce6898d1d21e310f45ff50eb80b600fc046407d9ea23bfc759407b80f6000403e50dd8be63f2a863c2d30596195414e4df18d2e1b9483d84671be143163448298a16b119428150998a4606740cf85290c060972844c4c921393e6637c8f989ef7044c7bd47f18cca1fc20e1c19d03851d862a587608f5f13143d75065856243aa827c22f209d3e1e2448f8694eb155c53a504b8aca4372811c4d32189407e08c90c69fef010c85a47cd806e1f3257cc11915f12a2e2438a8a9faf123c7fb4eb9831a3ae27a4c2c920950d6e244835a9de71a747734e83851e3ad2730c5d521321b5272ac0f9204536ae34883171ca9366674d81749b2f0ff41fd837521110a1614286f506752c860c7816c95f3062475e45e98d161a2475b85e90dcd2bd6201836907c90e2e030838b06ed2bb67a684a31cc52ba60ae84eb0d3a136c2604ae79aa636041578ca095bf0d1c1a58f4895af121c2688ea695a3134c2824acd868e14ac28c848b08923a9c086867a9593365c696860b1b312aee10381b2953312fc36447c596422a643e28c7103be2cd255acef319e52abe18e86d308ba05ca555c013004202aa553c69d0d912a868328c8c953f12441d14a9d868e0d2c26d85cd07b92a6e1a58349201d2a665908b43190a073465f473f898a1cfc8084a9584123c8a549c20922592a467308172951f03e42668e48951b02641164a8b89a2112253ac44506cd1ad61398a748d5b1ab424a86b494eb16fc30d4a6f891e3b72533c7bb1bee3f5a532c4f51d0605d24d8d01f09e9253e16985510596195433c47598eb2004c4b69127072e29a23acc96d14d2449c04c91310eb2299c88a911304aa06f471c84b109660c14147828d0b5e067c5488a8a8eb325b48798ae314ce0cec532829f136229bc4a78aa12262449c27384e507960f445748ac90a8e00f40d387590f3636ac1a78405134529be4b690f314ca44c48938a67067626c423884630c6218dc5668ad107a20e8453a8ac89363449c8988ae3136218c431b8ae907a22bb42388463074229d457349b1a262449c4a78a6f15ea44045768619136129d61bd89a094df44c4893894f0c2226c61e58ae8929f13a4275894f063e26c2534cac5154e2ae2533cafd21e60cd454c4a65a1e625b45328a9f14de29a2532ca7512da2a3c8798a67066a299215cc2b9060929d64b68a8f14e929965468a65152529d65558a7503be2b5a547d0f3151e25b4537ca9b066a29bc56b4a9192da12cc258803f2216098404c8027045a0a341824a8f92da080c56e4a8b8442085c2b581bd0a62009c2a5804705a517b60df82168bcf17b42f3853095072a2c57c843d15cd25b6571913309d22a3c2738a91142e13ac4b68aaf119243c45414a91951e0c7c275913312d52a3e5578a8f048e2a4419b8aba95072a0c1248a90951f2a7455a8337152a0b645474ab595be0b6455a4a9d86660cc454e4aafa23612cc2588223060e2aba89ac2bd060944ce54c832321e1443e0d0819f06110b7e34382de8f2306543c84a6583be299254dca9b152529ce539910e954f08bc553513195e22b1411e8aa6a25f0124869512d8a9e44ae02481b2a253152c2ce51238a9e448a893ca7d224b2a9c11d8ac4a247083c890c0430365080e1019120a23b1d64888c71f00e52c0610a8641050d2aa631a828694e72c0453981df15512c060f0911c94db15ac5364ac184b615c43014aa38ae2071254dc1c7151a07240f08a8f22422a6a537c1c7155607240f08ab522422c02536c6311c49299e5378a671542078c5364a6783d207745334a6f95822a8c0ef8a6e930b0e7c046496389d213ac4c289ff063e258a4c2c4e909d60c6c18c8984838714840e18026a21f2a8453681e715a12ac62b581c4911b223418788ba950702bc5414aaf89d213ac88889e5a21e27944b64a9f953e2b0455081cb155d2a7e8918a9f03ba2ac2891c1d103922a8a890c56b223f017c0e2511d83da299a88dcafd066e2a62534ca69155e29b40e68aa094d329a40e481d314cd29a653481df153d36ee1f18dbaa23301040464acd959a18dc56b5115813e445288bc0c500aa01ca7eec6871fb912962528463057a0afc757511589ce13ac1298ca9042d444e10c910104c51d563aa9104940712145015111862a13a4275830d06262592887c31f0636256a886c05721fd279618c89e4a217139c27580951951442630791078abe1602882c05921fd440e02c81baa203159427384e90b52188430150ff8ac606ea87ec095018543ee02c8561037543e60a784c902cd26962058415134943de27a84df092611441f350118902404287ac73f09e943ce54c90f189ca13ac0c850ef83761604876c7b90ec932a602d80c295bb32a456e8ac103c22a8a3bbc48f0a090b7e089831f0eee0b7a875c2ad194932a66548ad103ca2a82654c1dd03d62aa2593cb2703ca078c5ae4b27995207bc5934e05806e0d3c70280a880d701ac03283f8a1d301dc868c79d0e413db63498319099e053c7b6874b1ca21df4733816b05f608e435950cb86d2100c1f350c3891e063c0a2509b890a28c27d9c655053117ae2f5837307ed3e7626b83af0842172c1af83d49dd3136c7ce4e7d873215340228366999b121420184f0965f039c04e80269653))) (q (q (ReplayFast.packedGroup 6 0x489c50284131439498618a8ef51ce5497e1898113029e3a6a92ec27b0f8640d280cd019059d496e26484f2a2c702fc8b1432785c60c9a7d4c7a11bee3ea23d2c4f509be124c3d24e95898e13d2228c40b1d2a1eec22852598f7a399c92bc4c7243d3ee60418fb892cb0c4c4b247618c521d8274bc0cd1d2d42be21990ae9b57131c6d54499880e12623d3c0310f4d28a620a84111451479e8f383d6a4ab3a3c2f882831d3e1a8432485cb1de1494e7d286e8a4a3192c1e18644a4930ec42dd515b898e456c8da516f857e19543404aaf82ae39e46fb8695155d3e7e33289ee9b7f044c6df4451815e102c92484df092e124c22881751f3e45ba3d2c4550f49493e24b84f48f4b02bc3d283e8a49b1804759524b85c60ca28e8d1d10f8d213e208884ea493102c27a8e950f75411e31e863107b10dbe1b783a09d5739e475547ef8ab21a0222bc3170f0a1e343f78e791d4a411c22b52478d2249161718e6a971b08fc5c64dad8cca36b2921c04d036d49060df821ea47f16bc2e851efa3de28ea91ed23b1a3d475682491d5036d2f7634886b096cf2d9c0688bdca0db1a74836523b847a329a91cce41146d48de21c84370531398636b84591cc148ce6e78251201d458e1d791629d1f1bd47474dbf8d0e36fa407cfc9101d155e2ab83d49d2b1e846fb80af02ee05d422d8e94a4330bbc90c458f8b1e48ca839c49120e6051a91acfb5044148ce2c48530a03710d480d45ef8bde407280cd019059548c620a84dea45f22f4916c40b1401489e91388bd082a281a915cd8119f608cc68e52298822100c45f52278822103c4615225898e392a911c5cd08520f5233fc4370cfd45360d0914c8f3302046ed43fb875e0fea39dc73b0f31488621c8437053947161d791c507fd487e349921d8b7e1ac290dc1bd00d948660458ddaa42f01bc0a3501d875e40727c2c43309ce0ebc21085eb1f093c0e2738f0286c30d842244423875e108a90ac4e7075e10842f58dc50b96171476b428585e20a12909c337044148461e583c107ed457605d915ca41f16041a791a78f2a1f4a7d4c0af1f52116c1f550f98b7e09cc30f500f875e10747e54f9d89ce17ac76b4f859f3a469a1abc421075e17ac273836d1f0a3b5c2e583571b893b5e2988ddd1dad3ebe0578fae999b0ebc210900e870b100c1c28ccc9fab13247ea90f8a3bb0bbc8ee4ed388de046c769520d8372174c12f50a5a08616627c4ce1b1f12009a2f4c6970dda42942f486e4a41708dc61d410f821e3c6c194520981d201340884a75809e29d2903c2710655310e1208c42a40b103c26f51fd89b647f2901c7830ec93f4e7e9878ca4030c3c18b891ea3ff01340d751fd8b9a371a8fdcdb50d9530ae58f8c2b039a30da5d7c103175d47e6089831302ed0d76248810b06b93c6e3c38e511e3547de3f48328a3eb197471751f383a644328f8c325187947be0568dcea3db06840cf83009e1319d478451eb80ca07127b2cf65004d47a62a985511d4d1e963d2875302e1479e2a985d0a3cb14742e851e38a3617428f0c5290ba1477e1958f3302d52ebe0af8bae9f833f041eb51dd810a04240a051db85120be26fccdf902e9476628c8026a3af19dc8eac35f089d474e337865aa3a31e3c19551cf89a610ac28151cd84d209bc138889aa39709bc19551c9814e05aa89ec27b015e44f28e3c271065d36b62df86ac86bb0d746d69083213e014a74dce9b02e5471623584c0a16b134c20f90b51d7d470e13d80af1b31470620f8502a37f123c28151bd86be2b5a1c2c3850f7d46ee1d882290b7546de33e84bb09563f441af91b6a37312ec2558f6906aa3f448dbc55107a946d626384f2a367084c2cf4e33889238cc75751b18fce1ffa622cc45163e077c615427784ee0cba8d7c7e70e8546b63118eb29f5b1a8c759830704963eb28d5c6730cda14c28d4c7110e4d469e6ee84c0a34b1bcc8094e2f890e38ba713c3491c4d468e39880dca3431c9438d519f8de63a7a6fccdf901b946762ca8646a33708bc65351998cba0b8416751978a92165a8cac79100ae1d723fcc78709461fe28c9c6730cda3a42338c6711d5d19ee28d852d0cf53f662898fd8a323324c69e82a71819463e2ba81c4a31b14642908598a3171484295868d223546268218596a30f081c8b5518583520b4a8c1c39f0b3d4606026903c9b6736cc166517f8a2a145c354517d81d20a6a8bdc6570d1945562d7822c93eb0c6418f89f48a0b1bdc8aa8504a2f30bc48bbc27f067145d62aa81b4a2e7194c35451718a2a149433d516f815e0f9a8b6c5150a4a19e28b5c5592255118e23184c0a29f19548a751698aa2154c227437186e20ea28b3cfd3100145962ac81b4a0031d34800516386ea0ffa8b0c6970d91457e04f8262a2bb02fc013515b9baa3a2a8acc5e91d3d455e1418338a1bb0a0c19f4423884643728aac4671ea1454e0fd915180be02328a7c5590cf545360cd82ca9d5b1224756514b8ab21b2a8a4cdad0285259618a830d12c9451e62984ff1ab94516137832ea28744fc62d51419a3e13fc68a513f9b0613fc6b8513d861e36626f4c6ef1bd116462c585911d6d44ee6b08cf705ee351289cc22d226f14540db511b869210d423e4f65891604147b25115849e1baa5d7c28d01e12dae5d7843d16d503c608b80f09f8b119c7e2406d8236) (ReplayFast.packedGroup 6 0x30c4333c3810062499a1a8c5bd2416309497d8049035e44b48b58c59261e0d445f3450f8c860a1a1a8cc5f053e4c2c01d853f06a219a4333879b0b7e143c3eb857ca61f01240d782c3057a31349878c46a6170de41c0930b16314c3e16a8c5286a300ec1a8530d89ae4282985d28701550406708803b087a0402877c1cf0ac2016487752d78ac2016496b4ed583fa3b52984c79d0e4201e297dd2fb16f94c1e9058c5aa60b158496b4abb80862aea981cc3b046a3092340c5250d014c06162820521594bfe3e78790a5fb158495852fb98b608e461d4c1fa5f630f25bccc1f16f208bc5bb4c1f847608c460f52fb96fa08c461d473ba34e1612080c73b02013ca613a8f28a5f3451c6b252f79f7a16ca97ad1dd004d4bce2dc844ca5e3043471750f58992055405390f4a5df1d4c408874f0f4602bc2ea83e8a143014485052eda5c20642797cd0b1e5e310274cc317155e3a621f5c369080e0faa7c5cf8b202126e679e89b89f1b0eb48654abf898a131c4ea4abd957e2af416b8aac95eb3e3457a52eb8992029c137906aa4a70574260505ba0b6494a8bbc2eb22ed4ba6335869d1b3e0c12973c4d3083e0f5a972c6fd0a0d3c8679081649db7063476d52e389b213026d5c14f1b551b4e39e8e511cf21ef4369845309e54b8608c8f829e6b09ac79a52df810a051a835d06b09e9485e19780df05c2485a79cc11903163ce296ec55906020afc706516582324592852c54f21494b6e15e8ea2872311f41c88148a44f14e491352d982ba1a8c183447188e2119423c846b208608541c8859aa5af06ec876857ea5ab135c1aa83d4a5a7030437584bb097e0ffc23c81869be31bbc6f852d1a46e1302967c08b1bb14b3605185af1c6e08b2965c221043e06a40de8f88a59319f462f52c793763e7e7cf89faa39b4734963899704e6224a963c26b04da230a962c06504b94b0e4ac8d23930219944ba4d219a4234943038d2280eb1e743908074a58315ec46752bf839e1d5261ccc39184131d611c8c74a3cb144c8f24c39987208d45bd52bda2da3df21c7ca25143619944e14061871e01841bb505194ba27743328a4c9da7045c7694d7b9a0e345409c80d3167935ce6b98da51ade181c6b84d739ae635ec3098d7ea09f4af4828904f19bd4af663f8ca1046631da95dcd57194e072c66d52b982b605fa818c4db01353556007829c981b35546064efd9dfa0a941578c8c9dfb324c1548d3c9aab3bf46aa45c98b9240c20bcc369080e02bc0bc52b785c6393a795c4cd1e554ad62648e48a567080455852b1a34e160a957c13d025211f20c1c18d03054ab61418d1ea46b021491a52ab80fe06f403682630ade379a91ac109035248d28e0c4d323814876267921ca5530cd461e52a79cce487a81cc6ff2071052e349814a9fa73f4c19552a58f7639e47394f399e721dda951c0c12543107c1fd51658316123c8b29262821f1a1c18a810ea2cb2cbc0c04f8ba2ca1eea7b8ceab1ee1115e3c284570fd239e42298f8aa53f360c94ecca7253708dc67e52999de21b8a802d0050dd53e662378439096a061c1ea83db00963ef22abc42b0b9a1be426a86c90d8a3e6425d8556a52f026481652958b9614c21c2c48506d20e127f9c3451fe547c662991f118994a4e1e8844e8cd3150c334529186fa0d3a389c2fd1c5519a621e83510e2619a2333c43d0cce0d42947c60907c61062946cc5305ee30ea034ce21038a01a423e47558eaa069a945c0ab2513025c0bf4a05940a101c5075287802a00340465285984a30f40e48c30a5074a0c5f68ca505563232941d28318120aa460a528385660a9c6a34c19807603f201cc039007a3062940c6510cae0b4293fc03f072d49f61cd859e8a8b15141598039034d49ee00681b2a4f314ec0d352778396069a8d1c601210f030484340818922389c013808107453ea60578fa9234549d60c78776981f18d42cf40fd81fa1cec1a94c0b98160ab41538d409817303c1508c0a81f7039407d527196ae0e046b648cd8c320e0c46640ed852a3a8c0768142a4df039c0b14f75829e3dd427a4a67829e299c27a50c993d627347348a4494cb053c532506ba192037275cc15d1ea2372c23d906a9baf375c7ae483b823224440c48181095a20ec75c89d7097e053474789dd1156274c20a873f814e1cfa597c149028a016c0208b2ea3b3066c8ec81b4907720e441d8119031245249398e4324e249ba939c11903120612938c0171f794526245810b229149be2458af9004e056408280f11d5e49b632a8296a4d7015401580c500ed49a629a85610706184c2c052678a721e44932c34f24ab1e543af47a588163a5236cc7a50db1457e8af822c9b8705743518dc31d650ae689a82b904313c2e2458f0aa49f16dc11651f59a8e32941508d549453102c51451658f4239e41f44bef899e39447338f5d17de3a2a7d7c73d0fee3d7472d8bef81e647d25c7c48b09ae38ca5c6c5af0b560c1a5b9c2c522c92da65b98b8d16d200ec5c74b8d806600dc5f7482598fa32540ea8c6c8f4b1e94412823b178d1e96120823d17451b666508b8d1049117634b84d50dde1b1a22cc7a11bee3eba1f4c3eb07d211647c6445b846205aa1f6c6f524a905de2058fa90f76493c3d2417582ee05d422d845d0942128c1f68eed0db1498e08c818b0309489e1c0834e943b)) (q (ReplayFast.packedGroup 6 0x1da5d3c059174d1ea6805837d0f2e1ea49474ba7811e4c425b5cb6b174d2de65bc8c389fdf05747f751c384e6470a22bc31708ad2a6e351907a919b035c46643ed95360fb27bac4c91ee9445e01591168b771a842dd51c58df64372889c07f2435402e29f929096ef151c5bb4edb831a3b6a776c5a9262d2dce0218b7295372a6c00d4adf95be006a756c4d91d59370631c91129993135c8ea4cb789ce4712638c4db244531b6265900a98d712149024b77807a0d4a1f5c6d11dda0faa5a5c2190272086a5a1c14f23912cee02682c3035d2cd611e823f16ed0d8626b836095a32b442174b3196762cc46e081eb03d22cd2598cb3b166232dc0f68cc896772d0c59d81d303aa2d2a59dcb431676076c6854b4383a207640eb8b42904b31ac998882503a207646424c6b98d64c940ee81e5197d31ae6368c6b03d631c2998c1c9039e4cc29a9cb4d039a325a340c5150d012dd60cf800d0042027c1d54b6f836206bc28a800d04592db65b78b75054a2db29a5c40b21e94d1e248808702853d8628b8f6094cb132453252ef9d7a11ec75952d38c024b4a802c6010182416c96986db20094a963008f6f82320304969818708ee3dba92cc48f2681470e05380dc9e3b062478e519f9d4e0b24224518d857a0afc2274f7b89b2406a5eac40b25d505d6206817497a710349774b2383d6079459140db8f8e1cdc06d4af58d223dea555d2ed20e9299e20584c7254a13d2428c6870baa2bd2278c5d10db10e1e2bd8386880710f4609418382ba060a00dc85109e2006c20188328a4309ac835440390b220a42648821081602bc533401b90a220842788833015e006c01080c3080621142938521091e463455584d3239e2f54301850517a60c4c4244aab891e208441484d3239e21742ea8aab10ce1414424518d904213c4419818f109220a455584df10b92aae13d925e89e3100c42284f11c8a2162278c403108a2be4424811902ba2084428840b030e20a405692ea8807214420184f11556217400c8867231a216420488290992203a8c6c4f11fae100a555c4f1153b2aac54e44f190a220a4278885d231a137c42c518da31a43d4410518d88162082278d34f10a220a420184f110b2134c27282f50a4e14ac24792750dee1aa49a9931c89e3218c2678855090210249aa84f0a27b12441a3834907420e8c045918c9f4703cc32e884c9caf395c3584f1d8dea3e8a3eec467233d1dc637f87768e7f0c348ef44038806212442887dd10b220a40aa877110aa2084205873e96530c349a347dd90a2212420184df10ba20a40aa88211ebe062c89e88328ee31dc43ee8858909b133c7ae874710063a2a3eec2f5265a4d2c78e882110ce217413d86950622175436a477189124d3c1a388290992149c29585210a32136476c84491d4e36a4079865d1d421d043b887dc8807100c8e18b2924b2136442e8859109a12141a3848b1052112426480f31e86481292cc40323862ca442883470696216442e88550812131480887bd1ca220a40aa816b014a136c21783d69653470c201885d10a221644268863081249645945355a54e1ef28e1c4031092214442e882902aa0c344109355238620ca9aac18b18a54d4e08c918a8807137c2015349899e395c5ee44df868e004c1a580212691100e426885110b2100c242882902aa132426f87bd1ca205ac0538820a6a333f468f82331b054d3e26b8acca69b2a2c7a48ad6a69713a426a86970dde3cdc98e534989a610ac05583d6a3eb071412d4efd9dfa47d2407c80f1e794d1e0ab8e84a0371a7480d53458916112280dc4eb02ba406a996c4d115994c1e0538b7c9533122c99645e1a60e3092258c4b7096211f22efc4ad153114362ef850d0bc14d0e26c8ea68a03134c280534189aa1402988c5a3262145be2ac916e96e7082c5b9533f821a390299ec41521e94cee1768ef9821a3be23a4c2c50e9206ca791cf2d1e454ce626d8f029f1710242ea8f8a9db73b6c2348ebc9deb3bd479e533787520e941ac8e26a66b03047dd53338df23b3a998c1cb1a154cbe25e83d4a65b0434226532b9b863e0a732c4f308aa3992730ce790f4217542068e60a653197478553239dca0b848b241758baa4bbc05781748dab3bd436a509f86220caa817c4d324e9391e84f904882e7053c8198e4702e530d626d902e983b132c9914775986a079460e434185060d0216ec77505b92a5654a82cca64f1a6470c52278d120a5a2f1c031244d16ee2f185baa64b33240f08cb6a647120c2204f8589ae3e127d1ce8f1d3e12fc7d14125826e049423e53218ea23eaa98fc48b09d60464939914923163ef298ec021004a058c80d531ba15a3fd43624e89861a3a2298bc5490c421742905c055070201dc82f85848afb14e41bd860d069e469c2be4351a416309498b8351187608cc2de92fb18aa30f4626855b0b722aec7fd81c7041207c458c8c591862015c1e28c57070649a43eb871f05ae311c15e8be7263300b403c531786a230ec119920b184a315461e82050b714c5609f918ea627158498952ff8abe160497f87d0a62716048768dfaa62318242b183e3016217743c1872e80eb0154018853f06fa4a44066807481fb10f429f80e501f94c3e2458ea6a617190c38452678a2e367a334c03f1f9d0d4661d82332416309461e8351040e08240f88b1918b2) (ReplayFast.packedGroup 6 0x41fc2aa85510f5e0cfa15ac82f10660a2c37a869f0d421a5c255858f0b2225bc4a8848505ca0a0c2f88e9f20fe119c32289751a4603e415a47fda1aa13bc35984bf203e1b6c3f989591072055434f869709560c64089817301e623b44e98a9108020fb23f9c4ab0d663f844eb86b30fe612ac7f084bf203e25da3f9cd3d1cd213ba3dacc970546324236dcd3d21aa13bc35981550d2e1fcc20087fd0f6a1b6c48c840f082a235c8dc88ce92331ff425f901f1cd225f23fec7f309563f844eb89dd082a22aa3f9c7f30f6b12ac7f084bf203e1ed44eb47f382aa133c27a87bb0f7a37dc7288e6702d23a2c34b84ab0d3e03cc47684bf203e3eac96147b59cd225da0e4c1c916651b6e2408f4c8d67435469e84ef0db6270c34f8697097e1ed40c086b28f6b055426784ab0f6a23b424580f31e8e05a43de87471006396c32e8a1f236a12147b48a088f6b0e3c4e18a1b0fe6120450f47afa23a3bf2359ce6912d513be36d86a313c613bc35189f70d661a8c255920a8d671acc14186f50d421a8c2558843108a122c2f8864520fd1ace78c90d51a7a1a3c26784bb0956246433280f9090211043d787b50f6210043a387fd02ca1acc05285bd07b513be36d86a313c61a8c4dd8d3d21aa1a8c25584ef24173f844f844ef8d3e1a5c35184bf0956407c90584eea447258472a89ee89df133c34786af0cba3e7c4b0848b029e3d1c7b487bd09de279a905c8010e8a258472a903313de03cc47650d5a1aa1a8c48e50d5922243547348d3ca1ab12fc86a901f11f144760979282a0a71bd482950d58db6248a322d1e90a9a191269ec697128e12fc69e901f21a934f634b8d3d0db6289434b911d0dee295a88ec697095649d452b4fe18dee49d269ec6971a7a26022a6c54d0a963a9a69ecd3d0d2e1a8c88e873d1ca237dc3de925b08aa3f8418c89faa23b1a7c34b84ab029e40cc79580f311da293a385c68f06321c2c740511b8902293a86ac6db0d2e2892846c00f0119420626487da9a7b1a5c4ef46db8d2e1b6c4ef9081097e34f480286db21aa423445550d59a7a12fc7b3818b0db6275a846c91126962732840c6db1e331a8c4dd4e9385aa4972731c18b0eed34f636d8d3d12b21a3c0a784cf24be36c43a58e511cce05ac11f86b09a7b1b6c4884aed849633f24aec2a3182d1ede525818b12e91b6e36d87b70d2e257421d86651a7925764ae86db0f6e1a5c351869f0d1e12ac57682e31a9d34f633e8d6295db0b84097832911da1e143c389ef127a1dec7288e6702aa0be42678f191cb507260e48cd292bb1b6c629491b8ade0dda476c48b1c651b6e351869f052e3a2436d41818232062c0c046db897e246c36d87f18232061a36dc2e311da1fc448d8aed0d461a7c14b869709561b6c0dc895d025e38ca36dc2e311da1fc448d8aed02fa1a5c34f84ab09d234f436d911b1c6604bc082810b198e06747de4d3d8d2e1a7c2558e931c652bb625f8f6692bb34f416d8cc692370c4c48d47f186261fc448dc6a312c11fc625f8f670f6e1a8c347818b12321fc44f849198d4627ba476c2e30d461a7c14b84bf08d223b40c0891905b604f469e491988d212fc4768181030e1a8c3db848b08ce1a3c4ae84fd15da246c3f8891895db11fc57689ee92bb1ba412c8cda91db1a8c3db8313091611fc34788ed1cc625727a3c4cf0d1e12ac7288e6702d23d1c35747cd8aaa42023dbc6a30d3e0a5c74486a30d2e27ea3bfc77b0f091c2e990877e8393079c637419985a61af44a74033a44649dc1188ab708d611b40e480330e1614f2019c1c9033249dc1188ab708d611b429e85b915122bcc5758555264a2b94019860f036615dc021825314e22a14068920a8e17423499241c9839214f611f8aee839308c455b80a5096a129c99281c90b1618cc2dc83d683932bec1188ab7204a4c942b59123033249dc21986bd156629c45448af315ee034401591f300ae1d7c3b187950e3e384488e4199838e06640e981c90e164a440cc41c983320724552819903aa07440ca9277014a2a2456d8aef15e62bac15b82c50b46158c9988ad915ee2b94327853d087a0d143db879b0f991c2e86a8a7083332acc0cc870b0ad62a940f08aea8e1706640e381c500be2a940ef8a708333071c98b911f14e24d541188ab7262e4c9454481e903da00cc0528aef15ee2b6c57582b704a64cc456c8a8515ca0664072808f00aa0d1421e870b0f261f329aac2c514e207a456d5331896a10cc25383df07260f6a992c19f086e10d42d785550a614c5e2b5931703da2baa98bca710a26071c890531183aa43ea93bd27724454a460e48aa4a23b01dc88e8ae4a4ef49dc15b8231156e095456c8ae105b62aca93bcadb04622adc12a8ab305b22b82911c23b1549486e2d485510d7a1742709c55f0a6e07ac709520585ae2aca8ead1a70b0144761bc83dea0cb14ec0e785610b01402e02a80cb00ed118e23084629fcb073401782ad223a49da181c34f060610623d4c0cd0f512e9e0648ba699bf158c8828c7ba406177260ac05907c644143b1872d01612e7e2b5854f03ee2e767f281b297232e445cf8bc704662e725cfcb91047e08c467b4b919a322e8c11c8cde97132e2411d823f046231ea5c4cb89172208bc5cf4b89846608f45c443f589ce11ac1fa84c0981b30348328bed055e305261cc02b01a6)))) (q (q (q (ReplayFast.packedGroup 6 0x1bf497a8aaf14a539369768d6487d717541f54aaf899e487477d91c88eff1dfc525495d9aae305c4ae82b11c06361a3bfc27912790ca692e8329092e12543bf44558ef248c2229caaf0f7648c422a84531cd91dfe3bf82f89473035427a4751881613d21f6c11d1f7a061213cc3ed04f23a543a88a1b1c9a235c9528a3921e93936526830d14a2481c34a8e4d1ce1301634a89d294cb132481a47519d2a09e41f68751061a055426488d7141b029c13791de93a705542648e71101e1b4c408816b0f1e4c5a3a8d33511ae4d2c50643ed9d2a09e41f6875114361e34186832b04e229323f4c15509920c3c3f4832b13a605ac06a80c714c9274e39e8e511bee1ef473243eda6ca0fb478a8a1b12ea052c52743ed9436274c4ba42799d2a4d9c60283ed023206240c280ad1c86047400c88d7149e132442a8853149a105427a87bd0f8e394439b8f5d01e640444d3827901be01bc0388143092228b2602ce9526ce0fb400c875110021324526921f149d1d463a88c0487db235c14185f1067e0fb420090f4a6d30ad474753679d2a235c528869509920c6c3699360a6cb294479f8974a6c71054407536182aa472297ac6950d26294a976c3371a213a5674a893ca3a309ec8e890349d2b3a544f7511b8232390c97a4e95a2363a54976535f85de4d760d49358a6b709cc8354a39882a102c51c52958b8a4a52976d2ed14354d660428216a5db13b44ba8ebb25da235c05680c125d6102c51d535785c60cba92dc65d17013f262048fc90f193a5688d8a1b24b63a5446b525ba4b63c9c367811326ad274e95b89d2a4b70c4c6d88df70f76496c5288453090a36f451685d3201e28ec22888d6a3df06446304e95829e13245278b430e7a39446fb87bd24b63a544278455081628b48f78170a6430ffc00d511b95f2446c4ba811326424d5e46b8a4d14a210547ba80ad015e28ec7d2c3af0c023e94759511b95f2446c4ba519d8852467288dc4c9029e4d5c84e8ec522354d5e83684c90d0e42746de8485149a174c2ea8a2d201e28ea9aac4791f054cc68e484a324394c8680a8a50a5534aa468f4eb99d724b6276fc0a702c91cae3e387370e550b76171830d10563b7c22a845305ba1e1298bc0d506554b9613d87c29cdf13549724e578d22395c73752e3891e062c08c8142a5bf134c781525389d60a6414a92370cb2494a95ac299250545d64128b31008645d2948c19b033e413a946c1a103364a0a945c1cf198d4a065ab8ca703ce35f293bcbcd1b06356e11c8cfc9a9b329468e823b1795350668e822f19f533b66768c9c9923194434642a98552350464882af1a9932ce551825a92bb25746a442a99966325c1548d5aa4eb44bc1758ffca0c3015c2b09060a1f7383c87d520b88ca119c2bb51eb8d3a0c2270fce1f04f9466e1188cf49d4f347c55ccab919f9391e2b591ea9c2f179c12e45dd8a161772676ccf3045e3452673cc25187608bc61e4ce399fa466c68f43f786920d2c1fb801a98eb08348964c439a0e2ee411f8d5298530a3470b49f5813238e492786c892bf27d44af831b12f5302e34e828f0cda4a0432d4c059f5625d25fcc03d172f151c3aa45e78be6006c2f34b0b9a3a2f2c1188cfa960b2c140ea81d316152c1658281ed172d2eae5838b9303b62eaa5c1cd0717fe0a8c6804ab984622f3253ecac5157208c453e402388664b8a008c011004604421d5cfbd07552dee2458bf8966b2dec59a8c2904762e0a5bdcc2118862dea5fdcbfb11552e2e01f866925152e265c48b8a97fb030400d4bfb881627325fcc4d91c7e391c9a14bf589b2113a5f9c23117f630141528bfc975b2eb45fa8ced0556338a5d6cbad17f20a8c6734bad85620a945f94b999c8e3a9a5c5cbad1716090463a4b8b971608dc5cc47b598161ed45f845758aea410c41251f7803a003c05550b1801a42c27b5c5150a2e3dac1164c8183c632028dcc5591ff546660fb8ecca0ab010c0d74f8184ce035c0658b6698a3144c7c04c2f858a3fd22ccc54f0b31308e2fe868b1d651dd66118775185d308e6118c510396309a611c1cf03b2308a6a7c15d060d350e1809055060d06d6026917d0a2e06d2608cd4f1932350c15782ad1ac638c46084d439a9e32641508d428f33046c3cc50bd8d3a3e22685cd0b03c607a46424d0b9a16077c64a4f35861a3a043bf924a9c9f19747b6414b863236c43a5877d02960a2473384cf1c9203cc72791991d151cae0538f34816f02dc386872aa0230bc485e814099c313248e492eb029a02b40c340db81b640425d6cb89190e338411a8baca32b09bc134889ca23b0bbc16750d586260c344b050cd89923d0c6d1507f93e2368c4f7507d861a27da659c2a1054a32ca829c91113ae4ad44ac4fe18b9e0f72338c4d90ce13d3617792de9e8f1c246e54ecb82ae0c3c8fb4b81899e3b2a58dcc3f163603445c04f198dd618bc3724d238aaa2aec1e18d229a7b0a7c0884d2387be16e410483a8988f08d45524b3383b62462548c4db07b5246601591948ffb153c10485988fe7136c1eb470b803641f4301402d80ae1e441c1802d0eb91b6e34f86a11d2241fa359cf7d0ba2155477e4591a51a311a277cd65219a352219fc19d033e097215ad0d51a7a133c27786b3097e407c36d87f30ffa1c2c351869f052e0ad441788330dea1a8414185f120a6) (ReplayFast.packedGroup 6 0x2b40538f212385138e185822311b6368c3e3878f1e2a238424cc2e3238d0c2e0bc84cd04460bee4eb81191e2a22ac4ee9035082a1262111c2fb061605e415a85f10dd61a242718223052e3a244f887dd13f5088e27192a504464b8405686850fba2f5452246858446138c17180f914ae19945c087872289138e0bc92a5044604644eb89cd1b46102c24cc7bd1ca23382185c3230e1205e421d867d061635946c3830d258d0c2e191870902f20ad437286890dce088c08c843b0cfa13347c1815d04b2095c128830b1b3e126407c8c07183609ec828449993ae277492e827b23a20b6466244478cca295a17dc17905f6053c54783131d0a275a17dc95912ee1f744c0422382f222ac46d87dd11cd05e617d822314de062c0bc84cd0932111a24fce5126c1126634b84e909aa4c74377845b105e42f2223c2fb044629bc0c5817921aa1a5c27484d5263a123c44588b9029e36c4089874b0e9a1d3c3be87a309c6207c377934108021a5c21884471b92408c46788d509060da422f86850dc6174c51d919307ca3ad424f91da82f30bec1118a6f03161bbc0bc86ef1d8619cc24c827b24be20cc41789d48933207c4108a9a84ef120c3728685093105e680988e112fa372c0a781130626174c3008a4102f23724518422385f6123c11182458de63b3a111c2fb099a43840d190d50486053c1118854848725844c0897d04e2214a111c271141a23820d1c4e90d46068c0a78db1062621543a58df71aca451c728878502d6035483f41a3a3da2ebc419898112fa222c13780a714a616fc3a5878704ee472c9b3914505b21ac48e487430e8e1da44018243048a1ab411181a30cba0c1c16984b902123e240de908f217e2e52358c14d09460c1c35882230ffe1da412150e183163914952801b24c602f408e832318a64dac83e830d04f6210c61e911b050d111e33985cf088d42f626d869721c21b2436385c723264a62645c66d1d050bee17d8323099a06443e1848109e61eec3de87c71bee39443c78c8b01e64d9c7e28141217a43548e58db1111542f61918baf00fa3acc8f691f11e2a1804143801b23ba01fc85e536785c20bbc8ca832e991740cc64581648f8725dc46d845b8626053c50642779b6209dc4a842fb899a0bec22d848109e61f1c3c792a502321f0c9b3937123954d9e473936b1e2a41fe90388e08f87133417d845b254a006c08c86a3175e05747c1910f1f7e02b40848dc308ce3d348ca84670902133427987c70e6e1e3c19782e1028e01bc39f80a701b11cfe173889c88b7295c46d92a5147a3c5452a840d04f6215c00d8119014e1cfc4f88baf02ba3e0c7df80ad1b864d9c2338f4c85f74a943e18119099a10ec17d845b26e20cac3c3878d1ca23a949b0907ea6e313347cd848109e61ef4728830d26df27ac9b6c40b19c13e6e18689f088b7236c9b58f9a85f709bc26688db11724dac24084f302aa1a4c3dd87bd0ef6394422d82faa6d70c3445c53659aca0c946ab4f9b89023f4a3e1d36502323e0c05686a302ba443c5d786ab06464a9403e80b9017a006c233802702123d348ca87c326ce1004344847708ce006c2f88c230d464a548dd8ef106c63e6c0a383a305c20cbc3c68ea51b4628f42038a2ea6cf029c06e92eb0e6a26a43c582e7065d1f0e46d889d090246d417387c29e9b04247a653658d560c8c3848eb8a0d31bbc834534b861a481a953cdb1254e1d2a98bc4cd14194b4e05685d31df54a8e269841f1ec541a66e582511e553fc67ef811d00360eaa7efd2d3018211ec0c24be797ce315421e8c5e9df73bec7594f338dd23fc43754f2b9ea23bee23d8f829dbb05741854c2d985a31040ed8b169d230eec1e484c0949b005c08b8fde8afb157c2be4a3b8c02006c7484a2d83c631fa4f7cd07134f344416c8cb892eb3bec35648558626044c74d485386564a9c3c347dd81f241a23bfcf2b1e660c9a13bc2e704ed1b561898e8483031bcc3ee40ed949a1dfc24784ed0306286c95189750f6e39144f780ed14a21a5418888d704f61b542ea91c1147503b60c18a1b0efe4a8c4ba8e4513de13b43db848f10aa214c9528edd11ae45940c09263147609ec17084ad015a103419785030f16109c39a80ed145a037c03889a6a547286c7aecdb11bee1e14189920693ab1bbc6e591931d8503b60c5848f030212b4281840124c602b43c3878b1ca21cd406f806f25c63ec407982ef1eba03b474489d48e7f055439f4ff18d2e1c22772c49523913b6e2e992a29cdf3b943c38a539ca2399c26793308beb3d44233850086db403c1b68ff10be923ce08d81488a0b12ec25e830487d712a425d86c683074d2c98b8a530efe134c0c18edb0d3a1bf473788f30d92235c1e58e9483074d2c3bf931714a640e47af84d30a0a293c5268a5112ea28b43488ebd030611a405686870a06235c20f83eb14754d2e3bf931714a6134c9a5869d0dfa39bc36488d707962e1c053893ca69724f43bf931714a6134c28292f5149d4c5e0c7877ea5eb3d6c5284a5394a627ba8d8cd53047a324a808c60d1a2d294e529877f091e063c8e78a4c9d2b029c5c34e6d880e35da3eec7dd1d9d399690e91b10d69294e3bf893d1cca39b452988d69cdb1dfc49e8e6511ae1a540aa8c61155e1bf45274a5394a63182732c77f031a235c1398e4d063225d2529c1550dee)) (q (ReplayFast.packedGroup 6 0x238417dd08b1482102c6c7424386ca059407682431db20bec86a8dd109924744455874fa56e0b744b042fb86ca059407682431db21364952874f09920bec457c4c905ba0b8c92e88b88e9f0594076848b13e2275c46d8a3d107a1034079908b1d5e49b46a5424386ca0c8c38482430e9d21568338d488e9f19c46b2909109924dac7498d4884870d943a790d51b3e22bc121827110a9090e26482429b3f27c44bb8a57099e4a9a3a7c16501da04341b283230e12122c952801b1b3e1b6c42188611012207a36dc6db20f519c64f88a571012236a1b2cdbd06ca3ad40b280ed1d5636f41b284d909161d3c3388eaf08920d1c3358c230d4636a47388e490a6136a63358c230d4636a4724c22918351d3e6e88105021603cc8298e71099239fc3008e4910661d3a755cdbd06ca3aac75ac97d256e2772755c16501da0d9419184d700fa3aac476c68911d93aae19187091b96180407983651b7a37448298e7f84e2132495b82e312e63f241974e71a56e20ba6e8c9d7256e25da6dec6a302ba443c08c8f8309d20594076848b08661264611801b0f6236f426c867109823abc3358f8e9b7b059407684990d46057488781191f06006c3d88365064601f46d3c689171d2016242896e86cb0c8c0b280ed1db21c24402836500fa372c6d3897d147223826d3c68902ca03b4086848b1eba20bc51d8d9f8cee3ac21b2c16501da3d446e58f2b0d121a8c0ae910f02322ebc24c80bd1476006c97b867706ca2a62402c16501da2ebc0868a55100a2164351848b02320d843ff4ce18d2a3aac79e48a99152239479d88b693f33cec4fc4cc59fb6386c96f4cb78cba374251cc4c9029e36c43a58e5102d637dc3dd8a3924bd31b6085836098370c0482b830694df3a0c4deca3b1d6526de0538bcc90a7107c1d780c126aa0fe2426c315109a301418a84c9137a043c92580f30f1a390475287db13d1213618a86911dc6491c72c89d3090a19747b489b68fff05743ff483d861a3cd478d924a90130c340aa84cf14191ffe8878fbe8f6304140858fbc8f1304640ae827b206a105492e87c705c61e3c39b883d242e04140858fbe8da70c4426486950da63a8239fc05107491b0e1fc801a8d6339047d18f6888b716b42e84107820e0d820bccfdd13f505960bc8165099a09bc361417982ca116c0bc88aa88b7116c21d87b102ca1ac44708f5b0aae239a358cf5d08b71ec42478165099a116c445881f104222e408c818b0d2a3cf4735880905c21cfc7288fb1028a4774358445b8f623914445416582ca1e244c188e9099a116a3c4c16510ca219c3d884cd0f1203e4247818b11d21ffc4fe8ea11ca21d1c3c38803264631b45318f1314bd1e263d88165091e062c3c491cf14bd1e263d881650316123c08c88e90ffe27f44f0886510ce133499187870f1239443cf8ea101e64b8c0a284d323823d7c03782ef0a06291c51b89b50802120c1c347ff9c8a1ec63ff8179109a1ffc6d187bb1cf2214c3d88f3d1375203617188aa8f631ec4429880d14de12040bc8b81a1122562547c0a711cd29be3d8880d10a604646d187bd1ca212640bc88ab26da2732529d18b004d22be0a7815512c1214e3ff884d115e214c24084cd062a42247e9826f111522be42687ff1b461eec73c8481099a0c5479e8fd304de22e2429c84d0ffe368c3dd8e790902133418a8e711fa639fc34782e1175e099c0ae849925c2443c00d8fbd060e4654129935c909b236c3ff8315099a20344f881551419203646d87ff099a203452b87c30d3a0c540ae92e1060e09241378d10901b1ffc1379260900b3d744bb47ff82ca1ec44fe830d02aa4c5c47447b182ca23a452c8da30f7637dc6d8898309324b8452380ad17a91e8e2f3834b2052006a3a0c24116f91ac608c80f3020604b43a04585862a477c358832a80f7161482f807a86171a44185477fa1e2344a3b4c6871b7902de25084a302a6054440680b68e9f1a7426d91631c36009c05d8cb68e9b22bc7c588a68e8709d477a474182d23ef40a6817e8dc7107c75f46d588d6378a361c31506562834358c78509462012342c27b213d138e18a91d0893303049704441849233f2185c2e71cd509de0ce819b042d088e7ac844082f303e4087c2e3021d0596111848f048a09dc547822302f21bbc79b897d111609ec0b2896102aa09dc86a877e82f309dc07c817902ca10ec24c816504ee05e4185822289334b0c4c0884d12c10c2e21d867d0316317c629830d1f3d09de111848f048a088c266817902ca22ac185895909321bbc4dd8155091e0ad46d38113204637244e68277139112664ee89bb254e277a185c9bb03163b820b2c223234a0c2c5478499044639144458833105e1bbc26a830b01f205e415a84cd1b9225bc053848302ca1d043d884410cba1b0c2e7907a89330c2c547843b02f20c2c07c82231c8a4b0c4c0897d11162e0413d878726ad0c2e11191a502f222ac4ee827b0446391492f895884470c2c2718685044603e4266843b1b463d0c911422384463c9c34284e3061639546d1897d0f8e1e3c24c4685861605e44ac814f0daa138e185817913ae2a3c4bb430b861603e427186851b461ef47288ede8d0b138c18580f904461334342436386c60f52342c3231e2a4a9452a8a3d04f6103434289f11d4239443c38f9b06551a1678a8a551556) (ReplayFast.packedGroup 6 0x391446a8eb5062a036413d925f065620cc4178785198a39844b94179820e0b7406c86ef1de61a74268848709ca408c00d90af04de029c5d890691be239c441c410782f2041c16e80d9090e0464996818b18da0fb4421880910c105e60838e4501b1041e0d1830b01b2121c083824506be0e140bc8a62870b36c43a580d91eb62fbc4fe410781b225f452e89f7020e36c20d1c30b05ba036424381a306be09bc92f435f81b213444c0898306be4ca472c41a381b209144be8a5d256e133c0d189dc86170b7413d925f13020c2c404896086170b7413d925f115e260c1858981099e18140d180d886170b7413d925f130225641718e6e85bb0e14474830b05ba036476c88ab1e76391445c43859042207c1858df101b10d8652f89f71e7627721a6c30d062a27f2185c2dd01b24cb440f818b09a204648a483ec85bb0c2c16e888b11ce3d6c47442dd85ba0364243824486173b6451e42dd91163d7447042438a9a165a087c6391a21041e6fb8fae81b3059406c8107149627c40878ed913ae090c79d8a588487041c0b28a4b021e216442b85e90485043e08380d90ce1041e0b282790992036412182dd1172041c76c89bb021e3c544fe831524961e347208ea50fb6279a087c0d9020e3b6412180f31e2a138a083c0d905ba22e4087811913f60d344fe8315061621347718993021a4864083434d81b20b744fd88b9021e046495289eb0f4a1ef4728936e85bb114476c84d90916090c16e836108920d3478a830d180a0e121b0c45104863c541b042dd85ba22aa228c45102aa13241868a0c88a3122c26488e705ba22ac0868eb11c8219744678e8b090a459a1c2c10f0232122c26482431c8228dc242882b05c2051c0379335070a291a1b0c0d90992090c079810b0f123a843698e5110ca219c3de814b0fb628da0a5c5cd08521cd496a410f81b2043c4b08a391171043e087848b09920d84086814b111626047588e410cba25bc7458dd50fb5052e1b087e90296239a1b0c4c906c23b2c3f4880c821f036476c810f01b2435476c84d90646064412184a309d232f434b8689263a0a5c2f484511891128e76c88d51e7e0d82228c28b10710d8616e8958821f1d3c4dd4107890a279a06cc10709460d8406c8dd1062a28f422892b7021e492c079878d1d4a3904840896e88a30c544ac8b810ed2114424285d3139a403c4e444a38f0e1324083831506c2036412192e1093202b43a8878b249649143c684a31d4a13cc2428a0d1f26233a3c5c8ab17aa27323a8c4c9062a1e2c92592470f1a239c5228ea50ea11e2e4ef88ab14ce27323c3c107062a03644eb88db05c639ac25185ef892a28321afc959248e2602083c0d9020e2354191810703220d8424580d9048613a4351835f0dda13648578b87014e28f21afc5ef020e0c8c03e868908ee090c61185f101b21a8c1b08a3d147220cc417898109ae2e3c94a8ccd01e646ec4b98ef10f4a0d7c3de925b261d17be08380d91ba1041e08385ef11d11cd61d98e4106aa10a408280808bdf2964432886706c24b843d880ad1079041e0ae86a3221e0c8c555836101b2090c9528f1500fa006c3d88da681b30c8c08380d90d9e0d8476c85858e0a47ba06cc585020e03644c18a3911d103662c283611db2041c191807d08f61324086848b04860c8c0c88ef902860bbc9b3806f232a1e1c3c5878d1ca21cd475284f309ea121442d91c9014e0364205814f015a17bc4b9458586c2041c76c8a57099e1f0a1b0c16504f2292a083c10706c21e8c2648baf25c21b3c24581192266462c76c885d0b0a4984547485d823246547a68fbd04de207a3d1c7a306c1216e72088ce820f0d8408c81651f0602b40838a5111d2043441ec16514a24bac2089238820f04647c187a302ba1a8c8878baf09164a9405e801b020d1e8e0b2827886c30594525810d0916215c42c815d02322ebc1b044578a3214ac3d141078172041c7de42fb8cba3ac2154ceb70dd5090e121816501da0aa452a8a5f09920bec4be8dab08ae0c5c52e8ed92496277217dc2430552297c52a83230e0e0594076831505f627dc34a89d311c10bee42e885b14aa4b8424c88e10f620bea154c2a9048620f46e884c911aa0c548e88a3d91164adc45548d593064adc4f0483d8552090c0b280ed1db220f413888afa4c2497c4c0483d9eba260a3c4c8b90da623a21b2c34906964c82154c24306ca28f415484c9115e26ec4f093631155138e27189fd107a2782271c10f0da626ea154c2a904860c8c1b28a3d02ca03b4245811909d6462c383815d25c2126434e80ad221e1ec484584c909162354271878891ab23a446a83150812363a154c24306ca28f42648ce104860c8c1b28a3d02ca03b4245811909d6462c38384990552422c154849902ba04642458a4101e20a4c5c742a9a5c23aec3d8812f0342066c33d82a9107128f652c89d7062a1a1c79d924b13e21e1424c8e7920b228f21b2c24302ca03b476c83650992352c670cd9f061a474418688e919c2239a6cfc9fd13f60c543488f709a970594076848b04860c8c08c8ed9021a0d94275918b0e0e057424c8baf211629062648a41062a47446c7840911a92906432836186c23efa1b2ca5914ae498413d88da84870d9412189f714aa0594076832320fa0b744ee8ed9021a1c2452e8a41029625f2520ca55254a))) (q (q (ReplayFast.packedGroup 6 0x1f2c39c87950f0617041a783530bb61aac32f837f0876132c6c3822322de03ec6a44b8196ae2ec48738d1f194e077c01783cb07a235dc6b680d70a8e0df41a78ce30f3a1c84805807717ca015c5c04ad78e9e2cba3adc60f15ad15fe3ad87b90afd2a3e5e68a8f1b0518ae5e68d83047e347a107c62b041d2ec668f923b1b052a9e5538cda9733186487d4b8f848a2f925c3cb571ada49c45c2c0310a72402c82f9108873b04ac046839d231d261601f89849703094c66d4b758c0e441a5a1c55515752cbe1268be496430dec1a7420f8aca083c7aa4ad783da03441188cfd00560e0429c910920c21f5c66d871f24d62a9e1298be4888309445f240918122023c2208be4951f09046534a67839e35f2524c20704122922527c235194d247e527830d062a247a528c2db1a91293e48b831b124929269388d7c948325142ea8934946308d45e64a21849e336a4fcd201122e0c7449248838622220a4e9c535260926e656b83c31bf925de28b85250ba116de2db86a892eb2dd48aa4957954e360c4fa929a91ab371c365924f209d22be1a88c5a914f14140514881987a2df411d8c2490bb1a7492748419772324c11a8ce88e83316c3a08c24906f039c36647f79772324c1208d528f5316bc7be4179814e23120b6d1e908b501860b6806102f21ea446d47c38916060a0b6c06102d9140e0d2826b184105b64bb816d00c22352251c48b07db38fc5cc416d8f8601860bc816d1fae01841f684a30f52239a1f6c48f14821ea447040619fae01840c7848f09a64704281840107da20dc4ef8691243a1fdc4408e79031e046457c8fe3137120de1f6848f148227721f6c18f091e134c281840123823d7c0c183ed10ba409c45784830fee25bc51581191fc50fb60c7848f1ebe29044209027090628c2030c3ed13be138c1f68837031e123c8e08dfd08020184440c97511010186348921d0fee063c24791c11bfa100408c8fe300c2229a41bd32d09a21b4c4ab8837203e498c0ac8fbc87db0fb442ec98115f2274a1f6c18f09a21b4c9968dfd0802123c8e084e307da217444589758d2239942ea897290bb1a4490e87f7031e123c8e08dfd0802046457c8fe300c23cec4594061831e37f408c932d0b7e138c24791c109a21b4c27280a7203e498c0ad81591f9e01847de91e3178d21064bf8af913f10fb64be818f02322be479d884107d905b60bc885d02d9218606c8a1a90bb03643d488c488b3103422c47a9829e3bbc525873d1dc91cce65082a11a891cc607490aa8947133c2df8e5682db05e4398816d094603644b581190e6647dc5c590ab25c51cce24791c101b23c4c46280a71426288c2ea827317922e8c12892628e6305b406c838f0cfa128c62f467b99462f2411a8cf882db128c0b680d912d63914430416d82da123c8e78702894703640c5896a82f3128c52c885d13c23f5c0bc867d0306063c07c897511d2029c5f58b85092747dc855417989a21b4c0c78fd711d237f4200817914c2116420f8a4888b3053c05791c30e621ccc22c8e51092647220bccdfd14be16fc3d48c5b0cba05e2251c9e1094619ea3d9cb2f030919ee06c8a2111aa25ea251c85d0946060c7eb867d14c63f5c4ba8d870dfe063c07c8a5f1b5a20043d98f5f183a28da251ca4f10ba260c7eb84d1265a2c840c781192292128c08e83ed06660a540cd867b1df9293e42e8af91305292e18f8dbe94831bfc7674a3d944e28e67ad8a24941b03644f149eb8666279e1988c60885b1bfc21649d39e7627ea4e6c0d91189235657c88d487e70fcc23e48619fae218246aca5913ae3cec4f847c381b2287a251c48f09ca046480f9263095a12e40ac80c1017a1b4c14a90990f86128c17881830cfa463c4f088d512eb199453148d59ac6351c16d8cd8919f40840609096915f19947a9486181b221744e18f3b13c5217606c8a2690b7122c5668b2e90af2ee4683823b1925215602583d4909b11bc236932a907b322c61184db1b6a371c8c9877b235520be1248ba2905705747df481f895a4522406c5a700ae158c0dd92030bb503f601d80fc901308bc1188c251ffa2df23f4c4d7215d164e00685928f87498c5fe91648f47062c24787a28f6f06fc70b47a98b7e25d416e459387663f02044c593084e022499b47a5a52a0f523d1c4d3239e1c0c73140678dde4962030c4330a3a14a4292868d08fa019c0308f648f173ee497b47498e9206ba3c4d2ed18a51e1e1fb8d968ef71a9c8dd477189b63f823a8c0310f511d3e3068dba8daf076c93444578692115a369c18f0ee119c63518edc836b0af40da45ef8c46486a2a6c2bf229d138e2458c6c84ef09dc96544a383124c7a228c4a71f310e4633a92e8870b12441c8436185de48d21afd1ed1f110d360ed92fe865711d4769430b8a7643ba16ec4cf168509161f18cde82cb05841d98ed6820f38fc9a640d9820e059406c848f01da13b49998245239e293c97a87b683473cec474417987862b5a083c0d9020e121c999817905ba068c76c836102f20b7408381a301b20d3413d925f06561e1473c830b0d0e398479e86d713d63b6c4b0430b82f20b7408381a31db20d3419587850ef627f44f081550bde3a020d1c0d9090e4ccc34b86ef1db23ce470c926d034609ec75a41a3a4be21520bcc0d9020e121c99981790d3a0b742198ed918da) (ReplayFast.packedGroup 6 0x158c02b85410ebe44340eb8d5726020adc6c38d490a860c2a2a0c197068a1d9c3ca870d044a384407282f51b0e38046a4439f81ea0024000855504123f9a07dc0f5001200042aa8209036600345498bcd0c6a2d0c5ab8249048e40948aa8be519b6136c34e864f0d8e303c98083791aae075c3c140f5801236140008ca7073e35f407d8cdb01ea2f941248cfd046a2f341e583d10cc235dc6b6879b0c1a0dec3eb906481eb329c1cf8d7d01f6336c0e7853b032600246c2800100b244143af87250f2a19845e68091006a15040548755019235dc63083c31ada0d145bb870d01ea04b460b46618a760f2c1e88d771ada00f459040fb9b0a0e7c6be8ca70a76002400080fb19fa08d45e683cb07a235dc6b6803d06f60d3c3c987c915ad15066be8b57250203143c1838324e20f0c6bb439f994e00246c280010a82336c1cf8cfd046a2f341e583d11aee35b43268195832a2d5a326c547007a073402b837d24ca43fa1cfc0010012329c2a08cdb0c6a36142d782491d522f9402c864d179a024401a864f01521c9c39187110e52441405881c7257607341f083e316ae35dc1cf8b0124fa0cc4568464f8c6a03140648b571aee08548c1464d8012336c57d8afd1c721a746b28e2b05fa29422a0c5490c6a36141268ed517ca0de41238cfd046a024c5e683cb07a235dc6b683e3007a151c1a787930e5214fc1018b568a7f015406680b0832b19a413240099b0a00046c185a30012065467e8197047208dc5e68ca71526461c1038ff7157635f46c385b90a2614cc2af8d6d068a14fc88f851119b514fe6c18d851afa447c66d853f00b22dd20cacd830b460d3410391231fee2aec12385b91afa14cc2ac8cdb1ada157c1248d87032a0d145f280590a7e14460ec8d5716760adc2888c168a7f181c982434d9b06329c120927f1799088e02c85410b4643fc3af82231ada2e3c1e286091aed088e3ca856303260d1401e8b770e1e1d5421d86610c9a0a7c7468d86801336146c185a300022d5c29f800919fa065c11c8bcd00922a4c6be85350abe181c1a68d6d24e2088c0188ff3038e07bc8b581af1aae361c15b864f1a910d365498d7d0b720f140f88d7719b60e0c1a6400996ae360c2d18001048e336c0048d7d0a6a181c0ed8223171e2f340158aa717ca03140478bfc801300041238cdb00ae0654549854f04123b345e681b30b7200ac0268d6d182e0d141248be5018a023c05487270e221e5c00491051c2203940eb8d871a920aec6ab453f96ae36146c185a30002329c2a08241046e2f3467e853f19b607343a88d7d0c0e2f561118b8f878a09245c78d768ea336142b181cd1b0608dc67e8241179a00bc2a085a3154e2f943aa91050ebe1d446b683c51aee182412247518f2a0a7c6c18241179a15040c985a3068a1d445bb870f1aee10ec330864d0792361c4ab8e8c954f0924000453f9b06329c11b80fb19f9088e5ab82231ad914466a4830b9c22193c28840fb848e000668f80fb154e2f546bb8bef0616010c2aa8c051afa18640d981c703ea082c66d80011ada0f445e68ab901aa095c5f2853f262100062b086190a720dec0004c1d8ac200062c087d10fa61f3c3ca81bb00020d3a602c30b224603ea185cbef17aa35dc5538d1f194e30146be861921ce338c12a825707a2336c5f28d6d06f60c2a602caa717de16a42a485650c42439c6718eed04ae0f4c71c819f0d3a1c2c3638dcf1b6d2fbe5ea8d77154e03ec5f78d851a3e329c87383d11ada00f42a38c051afa07841bd834f234e4422602c2030cd2098a5fed105235202a25eac0fb17aa2a9c5f7c555008606cc1058d5703ea336c5f5c2d91ac92f565538b818796439a5bac66917c92a9e6c18d1f01f617062e0837e8f9715642f345c1a4fe4d42107c39f041d132e11e8d1e81f7347c5ab8b8101f6132c6bb80d70eb62f3455c85c11afa07b41c1878317ca094c48c8cda8f0700ac047926b234202a22e0cb571a3e2e0407d84cb1aee1d6c5e6802b1572035c2e08cdb00ae074c3c18d850c42095c5f2808f01521c9c391871d0e5230e4058840511c11e0e0e980570eb62f3406b861123e61d8c3e7871f0ed630e413e837d1ada16e410693648b8316bc2aa819b0ad607dc2e0919924f616e41fb91550a620a3c2828ef707ad1d6e06b83d1225e35b40e3837d0eb635f430c873b8e76178a3adc031038e31d40fb8d5719b6015c03b871b0f2a0d3c2a18d8705ae382c6a444cb8aaa066c1e183cb1ada2f3455c803101a216bc2658d850c4a095c5f28055011e02a439387230f2e1ca42f18d7d0aca02c41f0870a89970f2c5e680d1078635b4018875b1afa18cc2658cdb0e2f015c0e991f30bb744443b145c18c4215942d48555033609640fb8e231b9e1c2a265c56b03ee389207dcd1f1b0603ec1bfc23f179903ee6c18b8116ae347c9a884cb1aee03ec12a8cdb06fe35f43c890ed0dad0dfe6b2837f19b503ee5ab84cb1aee035c30b8d8501f616e40e385c11afa14d41c18b750fa21f5c3e787ab23e64a3c55345c1838e035c63a81f719b647cc29fc7cf0ed64d9413e44cb96ae0f146b680fb1b0a095466d8d650cce35f41bfcc7506a70b646ab40fb9ada14fc5ab80fb1afa07b4111d2710bc6469c5ba40fb8b46182c018853f068a153c8968ffb03ee0a7c66d819523e6158c3af87650e2e)) (q (ReplayFast.packedGroup 6 0x42e46da4bb1993e2f1411a8cf48b0332646778235177d132e9818b7c81f703ec26585811b06091c68f823f252e2f32265cca71b06132c2c0824701f51f460f78c6c8cc3080419d45a580be04ac98a45a38ad616622c0c0fb0b024a7c0f893508b034a7c07d8cfd1b0608e45e6912b032a144c0e2447d8cc2345c68381ef16790dfe2d28c7f167a079c68b41b5806200ac5e04197836a11f459e41958016005405540fb9b0603ec68f8195032e0dfa29ac20d0675065e6c18d1f252e48ea0cad35101f703ec13f819481f7360c07d8d1f06fe03ec62f8d83247a03ee07d8bcd1762360c0ca81971ab635f46c18607049636120cbc001014e0a042e040fb9762360c0ca80fb040e00fc1cb929c81f735f429a8cdb038e03ec0248fcf17ca168c2c08607032e36122c0c5612626160467e87d104961f3c8828d848b472d5c9388383078a35da07dcd7d19b6329c2d1860701f636125eac3e106f210ba2d1c535038e08dc0cb8cfd1b0a168c5ea4bb19b062fac68f837f17d62ec462fd29726a1302620788c097d7065466d821317d6355a565ce0f23e5274e1aa8df288fb11f468a473b87021cea3fec7290e31170643c80d9118506560ca8cdb0ffa35f44e98d1f0b82360a4e9cd1f16ae075402b8d830c2a274a3fec1950ff9017602e8aca8ffb347c6c1823f047a2f348968ca68ecf12b4997456780ae1d9a0cac195179a159c00080a71139159e62f8cdb0ace2d5c14387fd181235f40ec8c6d93ce355a604c54f15751ff660482868acf2bf457d81cd03b6075c6538d7d1aae1ff42b48567255e318262fc195179a31b466d8c7516ae448c6be81d918be355a63ac00101b2076c0eb8d7d1aae19046bb80d318c20cc44624c6d99b6329c95d81cd16ae317e09c8c6098932f9c0c1495789563e82111c4ad1f8506560ca8d830496361466d8099072e40b4025803f0492255c6538d6d16ae2f9433381cd044635f2481c99701b2240a0cad29f19b6360c54985b91afa35b433381970329255e36284db22d6255c6534c0f832222ba604c9e7257530160c885e097fb092c524cdcb14912fbe01f9150971f33a46a9823719250abe1578d74955336cc14b406b875e01aa4cdc383133a266c2058894954f2a9c5548d510396327a5c2cb851ad20e0c5a74b8586f60df45a94b0f961e35e25bacb2516aa08dc59c4b49969232341518bec96930a841568c0895532aa455347ed8fda35c2597ccef193208dc6b047df8e3a1f7a554c1d9039e324a0e4caa9039109065f18b6504822f5a590cc991ac209045df47d78fae3352587cc9f046e33d2554caa9039e076c5924ad78cfa1572568cbd7046e2f62554cc9f16a607346694aa799a631bc0f28cc69493493c3734a319ae232741208bc28fdb33cc11b8c9c8faf31bc11b8cb48fa7134c6e2479b83e60cea23ec0cd17b504ee09d812708f91c9e3cd87268f97066c3e5479d9ee6061a3cdc0d701a22f0a0dac1b516a2033c587479785fe196414e47938dc611948114783809201441ee40638186018c3f64767805601da3a8c03314f51c9e58480d516a11c862d1824480c7018c061470f81ae315a36bcaf715ca10f454446618cc22d4c0f48d508cc307b40f58b488c9f08f46bc439d80be00fc1ce45a58b4a2c940f68c9e8b4b07840ef8b528a23309411e8c5a88e3151c01e834f234e419216bc381170906d606b80cb17c103d62b18c7b221900260cf8ddd249d00060008009036a189c07a8b4316ae11c46be82d703b6288216bc001001206d431380f508e235f45a18b5705ae2f34048802b049e336c02b8511078635dc06983830152468403b4511800200240da80f516862d5c31384711afa093c3918cda88e315943fe42d796862d5c1e88a93225e35b46be81f1149214e42f192fd19b503d60048001036a329c07a81c7049e336c0e7904b1af903d665381b50012000407a8b5705ae193c67e8a31049e336c65383c104a22f942388d7d0ac2198492a8dfa88e316a431385490aca08545548eed08e200641fc860288831aec81f430b8496430207acca7001200040da80f519b60c2c6bb864f19fa28c402b802f07a235b42a3837d069e1e743908077019a1102185cca705af06d41e58bcd0c9e4302112c5b907b106d600080091b060c2c6be81970e1e2f320cbc535049633f40cb85a501f6329c02481b5038e45ac0d785b91b0e35b41a2824f19b6158428841b581f6329c1258cfd0b4a0b5c5ab824f19b6158410385b91ada461c6c3824f19b6092c67e866917ca024c6fd875f0ece1e541128e1105ea13bc0da8c1685af03ec653824f19b61c9c6bb86d705ae1f4c6ab8795040a178c2dc8d6c8e4f0f14391c6671ad90b5e02b86d707061f4c3eb87950e3e178c98c82d71ada305c6a482bd1c7d0c2e6c1800900020c2c5e6800100121c3e1258d5a8c9f000412580088617360c5498ca701f7092c94d40f58012093c00040098002361400480f516862d5c07d8d7d0616336c0ed839f179a02440158667221a35b43af83c30e4a35dc06980a8873f157c5ab83cb07a235dc6b692710c1a14e48ea85e2861703ec6be8001001203d45a18b5703e244bc2dc8bcd1ada49c404885391c0a031459740fb8002002407a8b4316ae15546c28a9304123b345e681b30b720244015804d1ada305c1a280fb19fa065c2d3839f19b6) (ReplayFast.packedGroup 6 0x3ec82582628163347c5ab80fb016206d606880d7083102c605881b51aee347c6be86190126356a058c0b10a1207dc1298ce28a1306d46bb80b1038e347c5ab800101b21d6c66d41b58162347c049800101b206d412c8d850a1235f430788c28a1302c40da8253036a07dc67141b596ae03ec66d81b50e4635f21a9c095205906d65ab8cdb00ae03ec3e680b1038e347c049800101b20d4c6c291f30ec61c7c1e583c3036a01ca1a9c5a90aca0fc430188170e1502c668f809316ae000406c8be5019602c46be83531aee18644614353816235f468f8be5038e03ec1a985dd1b090d4e1a9825517a90d4e0588d7d1a3e2d5c5f280cb038e000406c80fb19b62e643918d7681632f9468f8093000203640588d8504c607dc1a98d770c220f8c1fd8a1086a72e0407d40b18162336c0fb825519c502c62b280fb0b5215245f280b106920d4c0cf85311dda4c9c6db8dcf19c2180a1a9c56501f616a468f8ab919c63bb40cd8cbc8163347c2b280fb0a922d5c2848596812702c414180b106a609345ab80fb17ca18841a980b1048e33f404980b116ae14fc3e88d7c8a7f02c41a98e3501f5024e5ab8353016218cc5f2864b1b0a024c6be80550a7e35dc1c1874f0fbe30e229fc63301622d5c1a98be50c9636140498d7d01f60f2c5e6802b073d024e02a80fb0a923b541bc824719fa024c2a08d7707c630e43fe853e8a83024c1bc80fb0a9201541e58393179a35b40da926b0e36169c11a8ca70a8206cc0268c168c9702c412783528c6709fc0584621819a031420cc76b1aed0e7e5ab8be500aa03ec1e18d6d24e2351a058c35316ae03ec68f839f0cc2192c0ef81ed194e35f4897856b0c4218cc5e68d851aee1c9c0588be504a62ae2058c5550c0a015404783e301621cbc3d6841906f21672325c661073e0d4c3968be504b2391c325825317a91dae1e58bcc8e5b19841cf86051a3e2d5c00080d901961e6c6c2827d0eda1dac38e87290e5a35f49288b868e5b015407d86331aee0f8c61c80b106fa023c396479b81960154302800101b203ec31286211aee35f41c18c390e3e1dbc13e466186a61e6c0e3839f1a3e0d4c07d8be50cc235f448c8d850c9617761e18b86873f347c1a98b57073e35f40f685dd0faa09646c2860f135d1f562ee8d1f16ae0e7c6be81ed06a62f9406587d51b0a183c44d4c7599fa338c118912f17991f5612a8ce301f615548978ca28bbb0d4c2ee879b84a61e6a2eecd1f16ae0e7c6be81ed000203645f280cb18ea36142af860f170e09f43b6876b0faa1f246638d7707060f8c2ee9108998f0f0c07d4c7592320d4a5eacd1f01f60f2c55c491984aa1e6e3cd8ce2873f0d4c07d86611c790d4e1a9828306a6181466d8b570002036407d8d1f03a624646be8bd51b0a47cc3e7876b04fa03441cf4bd599b62d5c1a98d1f123235f40e986050002036407d86251aee035c87d8c7517c924660e9800101b203ec31086331b0a369c6bb439f873e2f3229ac0fb07962f345ab80c503b6246407d43538a6a336c6b28c6106620d4a396cd6d0b370f445e6409181f60f2c5e680c50122015c88687630e3e1cb49358bd501610d3e38c871b0f9e1e541a781ba8a6b14d466d8b570002036407d8d1f03a6166c6c291f31b4e1d946bb87b91b3e35f466385330aa649c48844d9f81f61524663c0fb0796328e07d8ea721ce409426d8ca28b37336c29a859b1a3e03ec6638c7584ae338c63a8ab8987303ec61c8077179a00bc8978ca68b372d5c68f81d30002036407d8be51b5a35f42a48da91b0a47cc6d387631aee1c7c6cf859b23ca0f2c1e38ea71946439a6d6cd1f16ae032c0e9800101b203ec9888b991b571d8c6bb871f07962d5c5e690e724d616e49384da9a09603ea284c37903a60e4c6cf8d6d0e321c6c01887cf0f2a440c1a7c509069d14d613f85349b2f0e0c02b80fb0f22199c3b18d6d0e3e0f4461c8bcc8a6b365c0e38b5719b6000406c8d1f0a6a35dc3adcda70eb636126d3c0d71b4d1d6e68f80fb04ae338c3ad8ab88a6b03ec68f8d97038e336c5ab800101b214d46be821b18ea2f340688da91b0a47cc3078e0e9b53095c753453581f60f2c29a90e69b2f09fc6cb472387861c8a6cbc00101b2336c0e38be51a3e2d5c0658d971aee2e646be8da71b0a331e66380fa9b4f18445654d9f86f20e4c80580311ad9365e5f28d9701f6331c1314d9799b6347c5ab80cb038e03ec6be821b18ea2f3448cc9191b1f0f0c9384be1801e011c95a4bd9970a2f82322c4670c892f5e02f918e968f2f6411a8bd696732ce45844b11964a2c441538b46997b15547fe8cbd0a6135d606c88928e1718043854d638ade0ea26adca231a9703644a24d47a1d2178a670c6010036067c36d493b81da24ea66fca1f01b2250266cd1f702c533366788bf7087a33ea663c33b05e2412a65ed1ab264d2f866b78b510702359a59ccb39046a2c925edccbd17c22f6a361c23117850d261a4834b0d8532f665e8b6497b72f6c0648d1486cb09241b2819f214532f65d180cf178532d623c8576994742b40d9800d22aa0cec1628ec097c303540638be098f72a94561823b14f51d463a88ac298eb3ff480b912e97832dc45e0843d17951c9e3938b3d1746034c68a4c6d96e20a8c5da4c5f88de051a58ccb19186231543338c58988f2adc6238a7a97d7))))) (q (q (q (q (ReplayFast.packedGroup 6 0x52457c84eb1df20ce40c182671b461f1c39b824d029a01bc02d80df1176446420084150082068c89e89af117a009a0a6c1890232052477c81831b461ef4728901f029a13240a080f3014e059a0a4c14905e209fc40e414995f2206440988a9023213ac4118149046a04fc8c58189023204740c28e4300b6009c043859f2582316211ac14915f220644098189023213ac08e81851c86016c11a80870922294a11ac149031204640c28af910322074411824d00b6167c04680430ee9068e7b090a70709052657c8819104622cc0c4811903460524199901f030a2a742ef9301049a30aa0a4c1a315f2206441188a9031204640a48dd90282122c2cf8ea3030642c496092730182093412480ad0e2a24648ff82350fc231e464782f7164d068e57c88191152062408c901f023a061425680ad018202f400d909925ee45240c1871503461d32411c88f11223cec450481d83120ce240cc18902320bb477c8183103a47740c4811d10312076411818902320bb477c818305da2be40c4811924e602f408e881d11770514248808d001e010c8634823831204641768ef903060504081881d8212206693980c1015a2854411881d1f16206245bc6071a6122ce27588b711762be445984ed0e02062480f811d09720a542d28d6514a2336a45dc18909da1c0419e48b789da1c0404948b389da1c041768189067920560d0851b033614b433c82cc9027204c4118f3b10291c5645d88b71f1622ca2ebc33524250dae67189f521cd04562eb8715022a0dac22f4b0381f2433254ec4ad1d8d25768af825c855306fc12a82a88a1327ac954434fa5de142496c40b7899202da0dac34f0369169617885a4873b025c66c41ff83fe0e7239ac34b0e69052e54e814a81fb0aac07e411f8692047a19fc283067d1fe606c87f885af07b416b452f83f62fba252ced916f5115e297845682cb12943ac401f803e05921b6c41d06d9114614f895c886b10d4228473589c61cd20a5c4e30295293621c8a4c95db076c8304ac1960a2eaa55cc1c722e900b60ed802c949f075496b4a2180ae3f9250ec4cf23910b9e06c82e6942b030400d8fbc8d4f1a9c7f64a03a09a455436c4789989a1e2416c8c3093cb173426d8fbb084230d47ca8f62932f0ebc20e8dcf1f2e3d8a3c5c1192432040c0848fbd0f15259e08c846708ee3d347de911325ed259673d8f3c919f17cc46747b382321ecc7b3495b81b224721e7c3cf077d23c60c488f0926f2de48aa8b34923304645c58f910281245e6eb91b4921324747ad8960920f126450948f182324cea464c94910d223a2463c4c523a122f60cd87749163300c695843d1a751ab62df86ad1cba09e241fc4811405115624284548ce306840cf8671107d224e0cf902b0b65221672e9256910709bc7e9426984d221aa3b9c0f3021a40cc3b9818290d3133c4344645829e0c64742433f8be20cfc37a85f11d1e3a7c36d84ab0c8921be26b91d690d329943de8e511cce4cc240bc09917f91ff630080c120b51fe6138826f10f10b9e17389048fbf394416e46958d2a49123eac0d912511f460ab89168f9b251c06c8a248f5b24dc06c8a148f3725944f2476ba00e0b723adcac104c11d3e7ee88f88e5f125452544198832231a1c5c38b02751cb645880d910dd1c8e44280d910d11c2e4b380d911e11ad645e80d910e5198618e8b7e8c973e9c3f242e585ca2662319c14f12b5188616e91af21f117764a4891d063a23e22edcbd31e8108d65dd8ceb046a32522cdcbcf16be034469945418a2a421229fcb171882079c6104535836a23220b6c43302d906d60da88848a13095c83a43ab823a0eaa20ccf5b11910e7e18981130b7e09c49038e9b092e1fe21a7c31711050c2e2ea840d0d6906d618e88b081f7033c06a8b028163034c5b14091946e291c20388e880ef03644849261120d0006058800101260a1a000c09316ae000406c80fb00ee02440da8d77143a034c2cd83a4836b03ec0da807681232d5c058807701222f94049800101b2084c1858d77143a034c6308bcd032205f404a8f911bb50c2e07d81b580020f2c4db40918c4203ea03bc0b10122093405880930002036466d81b51aee0c2c6c28077194e08246be860d118501de5ab81c719b60c2c6c2910d0ec61c7c0da8d7700ae024c00080d9005e01dc60488c28617024412880b0836b2d5c05880fb0122092467e83cb179a06d46be8d8f166506d607d83cb179a082452740918162024c5ab800101b22f940488cdb03fa35f40da8d85061635dc306838307c6281c6e68a10861702c40488cdb03fa35f40f88ca716ae00bc0e3839e836b02c45108091838e02446be8b57036a365c6bb41b58a6a2f92048cb5717ca01540e380b10412329c01780911b0a176c882409197ca02c457680911aee2d5c0588209194e00bc07d8055038e08d45e683d11ada0df41a78076812302c41048ca701f6071c5ab83cb01222f341858d8481632d5c07d8d1f036a02c468f809316ae000406c84190a12336c12c8d850a7e35f40f6860f132d14fe20c80b10a12391c66d45098126000406c80b116ae347c0e98892883302c468f809316ae000406c80fb083214246be81ed132e183c6c2825518e9142620c80b11c7a03ea20ccb5717ca02c468f80930002036407d8cdb03a6265c20c8d7d262218646d544198162) (ReplayFast.packedGroup 6 0x1ef472882dd03060bec17680871306120426484f30f7a399c72880871dbe392c079882d1062197421e80f705a625cc211842112de0f7c2088d66822b140c04382fb10d225f207bc481099213cc3dd8e790d221a1c36887bd1cce39443df843109ba287476f8e4b02a6054407b86630cbe04522c8c59113f6148629083888bb3021c2ccc90913f9164628183888a4319140c14389810e25840c1848109920bec1c484f28a07060c17d8da30fbe1ef217dc183029a395417d44f589b647ea17dc2fb1155128684489e08683021c4ac40b7806202da17dc18305f60d040a690150902422447443418306053417d84a1175e0bb424088e910421a8c00c81131eee02b41a0827f06c20d7c1c2c11b1f724aaa1a0c2fb0942053447486a30032239c27a88e105da22741a083371b963d442df824f0bee360c86c92ba86830bec25088e9029a060c0a7801911ce3a1447082ed0ee61ab46118385113a1a8c41088e10cba140c00587990a424b048a883408a4322741c2847c8a072ebc1af81c50212127c1c28b3089eb0bb419e833904ce1dcc3c48fc5222912860c184812112053222bc0bf08ad127e021804105a510d60438980870f09b487942fb85f622e21c2c5991f690bee0c19003029b021c44540dba01a060a043c49f093213241c28591081613d43dd87a1010e127c27680dd155602b417d838701b60ad40a680d90ce2057421984eb09ae052c2608f8d14110fa624584f71e9a42ea06dc49f05f63b6406d8087029a036433884a085f70e1c17d8f1501b90bee17d808701b2286c51287dd13850bee24f82fb07c2021c06c890685f7006c24f80db175e0e1404384ed155602b40a680d90ce21324509840b00fa259c05385211331036e06d808701b2212c17d4387870a021c276849f155602b406c84c9014e288c1aec41526b5068e084918481bb021c06c80db144d01c6038838681b7068c06d850309b20d7424f8f7b0d3a04643ff81051c81036e24f849904f20e146d187bb1cf21ef4281849f09b6406c34e87c70e6e39443d081a302ba046404384eb01b2176497080ad0172443c05391c301ba036c133826b00de356c21485cd086a2ba41d8870f0bbe26fc4c483e90ba64672387c42909222ebc8fe9337208646aa2efc0f91dbd176604380d90816284a0d1c49f0932068a2d2c0d91425068e1c280d9010e127c0d184c909ea029c97080ad0f761e843de8e510b22169477590ca8b4b0364504459181b2021c5094503893e1b3c8f682fa822b176408a445786ea444a17dc08701b2289c0438457093e1f34970849900361ec424580871c820bea250c499003604645d784e31055115e1c284ed010e1c1424f845725c202b404380d91436241c2058f8b144610a46bb4457810e1f34264808701b220fc27987bd1ca21eec3d092e1015a282422b890682974cfc0a5449f829a021c50642fb899203640d184f50f7a399c17d922488af432c2508a1c8683334c16c8d50829712440a5842909ae0d547b4873507ae46dc3f4414d810e03644238457068205340a584570682021c35887cc88af0e1404384c901b2286c6d18389893e1ef21c2c08713990d0604380d9139a282420890f4846b22ec0a041a3a45248ba0a6c08701b2231499e8a228293102c50840df83423cb2043c0871e3a037c043801915f227ec45c813790d227da06fc189010e037c176883b203e12f40ac84ad24a63a1a06fc08703120ce4133833d0232061480f8159097e2be41248591053a1a2437582590f1102f626484110e561f6a043c087017a04dc06f81490df60bc457c8189117226ec4c9901f095a12fc141910b0a05052657c80df017a062408c89fb108626ec42287dd03060eac40f901e81bf02f404381890232132422b88cf203e12b406f8b03030645241d58f3b10c9037e06f89e0826f021c0c481370df60d0209bc0bd026e49cc80f84ad15f2062408c8843137605244fd4137817a021c0c488cf026e407c25692730232298c4f0886502931f7442d8182826f132479d80df97f6203a05ec08703120bb48ab4087810e09fc0c4808705e20ce2043c0df13d6037c17680bd0312047408c818509d6407c25c85a515f20a540a484ed026e030484c89a5142a021c2178c4b18660b6c631413781be0bb405e8189023a0464721818500b60e14275901f0972169494240bd81be062408c84eb203e061425c80bd0666093411a8c3718562c7c0ed814d18d102f657c8189023a04647218185029213b406080bd003642640138137134a068c024804d16364d1c21741a3934a13b40d1842f268e011c49b41a3987e1c3c5a841378312046480f81850182426400d811d1c8602f4013814901be04dc25c84eb09da068c0a68049009a30b4560934701a203542178b50834712fc25c84ad188a1f14380859f1ec2429c1c48491208a410c7a78e250d9505362cf8491214904de80f84b9095a062408c8185023a0bb427584ed033a09640328a1501824acc8c79149092204dc0c18a29085e2fa46328c67187e2d4407c860f03da262a06fc189023213ac80f811d030a390c25c80df029a016c0d18339049a08d43ba83858086476211ac267015a052426480c1014e269483541a38346167a0a6c1890232061405681490992376419c82670182029c514906a81bf062408c8185015a407c25c8e43023a)) (q (ReplayFast.packedGroup 6 0x66c0d08ce518ee0a84674833309dd1ffe0cd81a1154114ae0cf819b209a413c1e88839034213bc35e8011a51a19140084527895641e228cc013033e40aa26fd0ad035e01245c843f781c224421a4c9c3068f036448842359b663c8c6aa81b2804b002c08c8af905da477408482348043247479e894880370f2c2654013803620a43ff801310b2009408a4013802600840558346804b1ffc414801b10c60d242958025010e20cc05e82991dee2b3200dc3f7003621621fbc8290ffe021c26480191066219c4d887690802174c1fb434989be0d242938519101e174456f44df89be0d223ffc7ff1051203e00d83499052036442c80e11091006e00d841f101e0fdc1a4825704a2212400980210dfa02ac753480f81b220a2404d29f100b413c19b85e08fff0364424434b86f62d721a3c01b068e0d2c97347fd812a3e4481682d08fc30f2c280435186a2316c61d880918791f7625e84ad084e0f5a3edc3b10b5a0f523dfc5ff0dc51ec608a8ed901c11e362638eca8ee7468c7ef84ff0ff91d363c2878d0f423a9487b470f84ce1c3c38a473781b2209a39ac95b13c51cae2068407140d18263958d2d1a6a182469b472b8e56184c3068d388e5722dc69747159592184430b8d9c8e1f183c30c8d9a85d30ba448246d184da09ac43c4511866a1442332c6651221144628885088d6346c468346ad8db20e5c827414d857e0532348c5b9233d19de2a78df48ce3135c8f4466380c2243a32fc6bd0599191626b930e852f49b476882968c3b21ec07088da8aaf19d42fc44878aae121c99945f99da236ca2f3c87b010e236a2efc18911f1176643e80e111bd16667268c5283c7332c59b81e318e503de48980f713b116565f68c9b087a32922c8c6131a2d161e77e8ea318190dc618f88ea8107020c1b8453f80fe23ca290c915213a23aa281c2d301d20b32279c1cb165913c66578d5903c62d82121c243127d0d7648280f706b913763518e1b060d128651d86ea88ab0454030443f81c2018221ac08700c110c618d894883c314fc0f08b1503da309a210cf8b12910ffe7ad898e8713145c14c435d935a25344808f5b13550d064d4808712090bee4d480e11209078629f81e103be2c72121c93311ee05dc43c41518812105443a4137931a27742bd89c8817b04dc17680e1022a0a0c80a80bd021a45340a78ec511d2219c16e81511ca228dc3de884e817b04348a6814f1d8a23a44da826b017a2b140a58a36826f038408a84ed05f61a8c27482ed021a453424587e9048609fc09b866f0cee26f451d8fc5066e372a121cc230d460bb4086914d175e122c1a0835d09ee3edc23d811b1d66180400d908b04ee3eb41af84ad1f0e090a1aec6a3010a01fc9a7835e8683308c176810d229a122c09b866f0cee28ec4de847b028e448488f825d045213c217dcf5b1192297a09bc2d3026e0b3a0a9c28f0bcd053615e8eb0826f0af4979411585f604dc15a8e8f026e0bec15a8153022a053407084d713ee105453281130f7a3dd472880af20664324079860111da1baa17dc34102a60bea1a0c1530bb10bee4ff8115029a132484489b10ed2121420585d313d2403c4f64153826e054c9b4834082a7038417d8115029a054c72080f31ead0d0617d81151e7e298a17dc13701c2053408a86b109920bec3bc87da822b021c4b080871302038424580870d62045209bc34113f60d741a080e1026e4d3c79f80e1067e298a1aec4350683038409b934f010e038426b8f0b0cba0d747b6834086bb0384086848b1c82021c4b08087022b201408a4341867e166209bc13713f6021c0a6813701c20434720898102a7297422a8a34826f053407084d709163c2c086865d1c8204dc08a8e5b213620047528a64829b22e447380e10916135c0a686b1022a12140a982fb9cd227220a9ce4f1e1504568ad8cb7122d03e611f8d1481c303dc05b86fb05f6060c24080e10506006408a91c51e0a04e4097815301f212820a9cfd5180e0344589411581ee02dc836838881c302dc07b86fb05da3c1206dc4f30f763bbc4b28960816f060c24082fb099213cc3de8e510bbe060c07b80db003202dc24084a0816f036c0c1808712b225f407c80b681b703dc00c81830902132408a80db213a297a06dc2fb03061204264811501b603dc00c869d014e3f5407991ed09e61f1c39b841504e60384037835d015e02b41768fb709e61f043f384db213a219c52383af07fe174c2ff85f90c3646ac7804115810e25f408a80b785f6060c264848109e61ef42c3843f0f8e1cdc72880f70032021c4168983082a0d1426480b6822b036c043897d05da03cc17d80a70306120426484f30f8e1cdc20a827301c201bc7db835d015a03dc34e8c290f821f9c3dd8e790f4200640438833130604544b780bd10a225444b9827f075e09dc2bc8e96822b20cc3cc8dcf06be25cc1ac85d50c3a41ca06dc0f7003214844fe80db071102de053827306ba03840b38055016d005e00b908c81ef060c04380f7053e03e472a92c30fc503de07b89df0a060d0407bc1830902054c0898f77015a164408a8fa505f6054c0c18481099213cc3dd8df7029e044c7f580f71489054e07b843482a32ebc0458595043e088413b81bf0356377208ac0f7030612045318087099242744c040f78b22045480a811505f6060c24084c909e6) (ReplayFast.packedGroup 6 0x153c32347bd8aee14c2347cd11177e08c467744958a720dec2af920e82e314e41c08aec81bb25140b88d5b02ce03744be417182e2356c0b380e1092a1a3c53088e505ba39443de8e41109e28ca347c14f09923bbc7ad873d2392238a24acd5b02ce05c407084d914be422423f909b06aa11220b8cd5b02ce03cc06e897d1ab605c40b3c94514aa17ec4ee88a11172238405382ed1fae063c57c8baf14c225fc0a78a4b063e3bbc24a868f0e7a059c07990c30282046c1af803f16fd22e64fb88b91fae3f7453048b9804a40ba450ca55031e123c470902f004a053c16e81131eb61cf46fb91c11fd6290a444c2bf057a22f242fc27f070d205625c84b3097e025c85f8f1f028105ce1198231045e35845df8ffd193105c6089814f02e640cc18f873d1ca223946fb87bd1fd605c48408a43015a373c519444d889a22e21d5c195015620a404c8306804b2514012897d010e2952012c9451a9625f401286f7144500962768061102a288c0c586fd004a217c1d548158316123c355870305da23c440a87b2828b04641778f4d028a14fc0818a152572009a3f3c0ed12791f0655b8ac3045e2a923b8c8d50132413a201d0f3199a08cc2018d6a8e93467c1f6406b80d6180c962875a80d701ac009825a8da30e1c3688c7f0e92029436c87710a12341c0f281cb21c629b465c4771814a439a3a4c387014a439c36880190dfa34443e080a712091b46052838718f6413436c8019224a08ec3b886fd0d821ae43a492cd05fa130464c86d10f8203541dc8c9c8f83228418f88b310fd1b461c38c9900321bf437d826d04d62364472831f1112021c3684771814a0e1c8734749847602941c386d90df61af43b8861b0e923bf23b8c387059a1d2619a8c248c372774136898c870f1d241c385591fea19d46f6912b0c361af43b88c430f821f9c11f8d4505aa35823f3cc430b320b5468047c1870e15648958ff50cea37b45da8749070e186c35e855922561dc462182d5177d1dc61c3861b0d7a1564895874904ce0cdc97d82470f11186e1c3855911910e1e3a488cf0676233c2dc87710aaa06cc0268bf5001a1d2445d8f23225e16f437886fb0dfa1ae40c188bd22aa0bf417d838701c2368c4a289490f8209b43f3852d267229040a8861a870f060c1c38a54919f1dc42aa85b9036601345fa818317ce0cdc464d12101251dc60cd86c50ee244ac28985150a2e233c19b88c9151a22ba467c7712256144c28b88cf225614545468513009223a60ca8fcf23e9233e0cd88c98d3a13d23b8cf45117616e446487710d3a3c2489a88b88ee323242dc8771009a2fd445c477191922e443b881b291931b147a288bb0b720cdc464804d057a06cc82e92fb0ee316e4051877091932fd462448bba63642b479888bb16de4bec19b8b90917706bc00781b10a2e42b47a2829920b91d262dc8b3b185e1d248568f3111751d2659d85b9185e2fd43a48183056e3bdc760833517cd1d2659d85b9185e2fd43a4800d009222ec8aa8183117a0cc45f348bd961643cc5e0823117ee10f467848bb97ea1b1419988b88e932cec2dc8c2f17ea06cc3a485150aaa0ccc19a88af151a22e64488182916f3d242ac88b68f63257c3d885dc916f44840a048b39132021c43548a981de0bf486382949127075c8864891a1e62f0411f8c131ad610f46c0488b92aa0c7c4ed487d9ae2327411e8d1490f3316c612823d1879219e2da85308027004c8ae44f5802613d21f4c01307d11e2e009878a90cb004c44942a980260aa2431c01312cd1ece00987b2867f004c19f43ab80260eaa42dc01317d5002600980088f3b004c3ce483d802620f23d2c0130f49007e009801e8113004c044485980263312428c01325ed212e00990bc86db004c1b6484980262752422c0132529210e0098fbe907f004c8ac46db80261b6a2e1c0130b8517a600985e884ef004c13b483b802646aa41cc0131ee50cae009832a906b004c54d435f80260d7a040c0130101163e009858e9067004c90a435780260d5a418c0131f3920b60098f849057004c77448298026386a34dc0130d35208e0098ef09043004c75b481f802637722d9c0130b6514c60098530804f004c013481d8f7639e401048198bf625023fdc51b23c115ee2bd81e5251515ee63781d9192502de40980b714aa15ec51744dd80261372278c4f10ff607940f38b4c8ff71fec64b464f993e193c68b4813928a15ec494480f838e19f47ec8c91225210cc245911f14e601a21b8c37112291ffe18f89588bf70a7c03042af855e3272155cbad055614a2239c46d08e638aa296cac715a62a1a1fbc3f713ad14ae2a3803d03ca0dec2fd927889df135c849844e85570ac415584ee8a532fcc5b644f383e244aa0f1c1e326a6075c27944ef976633fa17bccc11a56199c69a42a19cbe28520d2d2e52461004639b8011108d06760cf819b2099004641c81a5033e0684294819b0a3600440ce82a105ee13bc64682371c1244ea008c19f0336413482781a507a220e429690930021069641c852b033e066c0ce90b9209906763ff819f03420c040cd819d04fe20d40d290b319311ffe0cf81a10602066c6728c8d0ffe069413f88348a5720e40cf819b034214ac15082f7191a08dc89d84ef06661af477e42f7854220e40cf81a10602066c17b8c1106663592150c839033e))) (q (q (ReplayFast.packedGroup 6 0x18c4826810f00220bc46e0821900be00fc414842b06020a4c6a141738e46338a087c2850692043c13590ac821f0a140a583ff19de35940b9810e87ff052c1a48283209a0ffc13587b702960d241418261012a097403280c3050a388490843ff86921edc1418285029622ac31285f10be633b44af840b12a60c7c4e8428582960d24141904f09be09ae17882851e0e0ffa0a5c34902960bc4135845516de1fd414186d88feb0d2422a814b05e22dbc13587b70132493c1418e8f21ae1fd44af445586920a0c135834902960bc44078e3f185e3cc48ff8454901f0d2413587b70db2435c04c901511161fd61a480ab06e2138c070426b8692052c178898d0692052c17890ad04d618e419a8631110249fc0f0426b91560d2413592ac82970d24141814a8fab00fc023814082970d24783834926d2052c3db8f050cc61f7c26b84a28f87499c921445591221f0c226414b8f6e0d240a58f0706761bd433186ad09c61f7a1ffc34908aa1edc48588eb1fba24520a5c7b7069222ac0088f0706720cec37a86310c6e198c3ea87df09c6135c1ff8ab915ba094c0a5880f22a24c3c1e880b087ff252c4c883ff12091f7e1a4818301c22afc24085208fab2d2c110825324fe2f6c45547b791ca1edc331c3490dea198a3dbc7b721ba0d223dbc18906911e4e26f904c8ea71a74968905c8e7b0d1c030890c8e474d447fe8ea68d230c5c77787851e5119ae20a886c86b70c3497c42db86aa3da4638835b0cd60ec4298411382260b6a24ac60d09291a1e28a88ba8b0f0a7c2c34071880a01c2326c1d51731117e024845e8857148c2154171806205c2270cc2f116d0fb634883ec817b1aac05e449d8cb2193224dc19f10cd068e17781a281bf037c0084487834219542984277985209da044c48d0111117e14f8be08833037c54a42db85b6127424d8a4a85b71384343845f200106068218e2881231f7c0c080d9012221ea0c0c181090e1e8c0488181090e1c8c20c88708123121c0c0809105b61e8a369cab7158608cc57745e58b72434c1ec429385262112211c049084510b65c8902d209d10ae28f851305021eda211c0430e4d0b7682686390fb10b6e0c69038812310b4048842b05b6123c7678423075e17ac26982dd1ec60f5c31c904d07be128c416819d10890b761d7842b08460b6c2f2901d091e3b3c2698fcf0cd2012c02482dd07aa33b43188b848bcb123c767842b075e17ac26985e50c5e188c6e283db209e42e42ad83df094620b4298442d89a61b4c0488423082f1f5450442dd875e134c2158fbb0be61e4c31c8dc51f2a0f6a048c7f50302121c3a980d91062105c0c084d308561bfc21682dd1aee1cf4777809090631d4c06c84d3085625ac4b986ff085a39b44b747538fbe1d4c47c47df89a61b4a3a9c7df015e1fd40c0883123f21d4c4088e73129120c63ef80af0fea060457a89248fbf060426987df127203643698a168fbf1fd449a8f410fbe1d2a40dc92b01b2282a3fac4d3090e1b4c3e647d3925e101c49347a7857a46023c8c09b2059193617f85b68af72a94577823d158511c655b8aef046e2a92212cdcd002e1e1a16dc5f305b6407220bca3d12d503ee4e6887a816302c45a888f301f62c32058c8e301610f862bd881a86af2d5459e823d16490b6e21285f304920d5c12980bf013e0f842768605033e1f4c2d79155126e121c75f84d3216a0ebc3c985cb08ca11e423b8373106218c4004853105fa20a48e9802926be04244a782e102721f1416d83d10c9a1e44238841719ae125466744719ad2327c276854716a6035c3d3441789da105c5a7849506f611c45954791884a17cc129824906ae3afc23b90b50fa61e4c318809f22aa172c2d7819f09a60ebc41882fd017e20a449b848706e6002429891d30212253c170813905b60f445a88d671ade199c668464d8c9a2d443fa8d2d0cce349a326c7c50c9a32ec65f8495198519363c88d29190a34dc3268f2e8f23105c5a084951689105e3c883830ec61eac20b42dba1c624fc16d914119722ffc59e8d7b00590b6e5df8ba105b62e4a49fc93f047632745928c6f17da0354016493f96e22e545848bc301ae00b249bc24906ae1f4c2d785f3017e027c2e589368fa71b64356804b0fa524de3c986f9045a10940cf8ebf09a60ebc23b83731062002429882fd1052196c271867c905b19bc978435786ae4a5c04f915525450d5e21285f3017e027c1ab882c91431554450482d833e3afc26992a3075e11ac1b9855507ae0024028885886af067c024882909a620b41ab83df106523f604388fc8ebb015c3ae91f2861320a4184458b8b164902499c923010e287a494c46118bd24661388273118103ee7c080fa90cf1594433491781b22412484c70517e12306460808710e1241e0de8026907f208c8d6883e92031964354430386f600dc29c830291e7033c0648b0691c7033447140b196ce035c05848c39a16230c0f38c7c84f3036413c8a1891e30f1c6f248c383da342a0a4c64b0292230a476c8231d65192e3258a0f081a2302325c415081222fa174c0d905d10416082802686171034325830a91cb021c48848e39f022d9c0628ba891b3358467782331a2123566b088cf85b2335238ac5551c391c3e0ae8fb323d51826304870f0c2a1c5245dc51d076220aa45cc4db0b7206cc293914a9143) (ReplayFast.packedGroup 6 0x1edc5cd446188c2435418c896a894f3ce426984b707964584817828707760f1420f8dc9094e092c28086e10d3e1a8c2fe84e9091e1ddc5268195056a0a7448d82ef10e2406409084b08a0313a4372846708f611b4344809b098202ac1ce8f4d1835129e81784b707960a1c253850103e24a7a280d02f096e129c1e283cb0d9e0a1c0e3929f1526081c66d8b5709e636146be8cfd0c0e2032279cd790cce35aa25bc48f0a01129e04c8a4888c343544f1443984961f62213c09b085910665a491908753344c59e8d170cce32e219fc5b50b52413a19ec82d06790b2602d802683df0c6c45a40e581060b240728207250e40b2072c2c915260cfc072843301060f7c25b84a712523d243658aef15b62b945388aeb03de0ea2164c2c9067f10cc04183df096a129c19f863b07ae0cfc31a846d08d612d431d86270aaa10cc04183df033610dc25384f30aee1e9219fc33f08661f9a19fc33f083203945a1892888330cfc0a581f10412071c5a1843301060f7c5728a7115d62acc02b8788867f10cc21c833f08320cfc219808307be109c15f86d6884f10e421b8299067d106602682bd02210cfe25a84a70866020c1ef833f07b90ea61c0873b0b7e28d219fca9301ca10cc04183df067e2b6c5728aeb03de14b453883810cce26840f88ab283df07bc0ec8a710a5e2aca19fc0e50866020c1ef8adb0dae2b642ac84f3240903960728205225e2bbc07282051e620adc59d916b0866020c1ef8af715b22a2407e8ae481cb081407290ad05910396219808307be0a7c16182b7058a2bdc57286d715b22a242a180e518310b26253843301060f7c25a83dc8107020c164833f086639f420c8f4912510b26164846b08c20ea419f808b0b710b26041833f072a106423784270592376a213c433067e156c33f4419886610dc8724083867e020c71f82ef0b7108c655b86d307a208c2041c083246e0af419f846f243216e2041c41904ce0cfc028819b087211842dc84270da614a456d8ad914f60f1404c8027010607dc9024427867e16e420c826708d611841e883c304622adc992858d01160ea220cc33f08322b0c219846b08c2348c5774419896e129c2de86cb067e156c23584611c7e14f420c8abb0752109c57d8293261514f619f85b90b7a01440cd843908c21b4c2948a79078a0264013808303ee2af2296c12d152d10662a784188a5314f456140338a5a14a40198a808a5314b40198a77087a29fa1d3c79b15c10cfe19f8427085212d423584a708c214a41ee85550b6e0e9c04591208b6f16dc104828708aa238a2dbc55504622adc99290250b1a0e1c0d991cd001a4554611870715a914a619f83cb0a5244b410485b68a530cfc1e5842908d611841d385290b6f4a5c3694529840e0a1c1498afa87432adc118ca7b04622b0a19fc46b08c20e8c89183a0856310cc966833f0b6d00de01b86370c62188c15886c319ea125467c42b1806e08c43618d1b092a345a155c29f0f260bc45dc82b116e10a8e1558bad0a5222ec1188d050546343a45dc2ab11762ef2471c29301262d0c80448cb9a2608c467848899112413245dc2ab16da0a8c5db48b79292021c52c46c399e61b0c68a48af836e0bac0d94877a09a4284028804d100b22f40c1466f85e20e1a2a4c2d12506017a1a8c293100a41341a886bd0cde15247ec83d307a221c2439c9051352254405e89b290e304349a2486783de2c8a41bc39d1c5519be40283510aa21af414987c1209a29a433c86530caa38ac180839c8a930a4c4028a69209a1f041a886bd0926152441b866f2172211241bc5511fa238aa2a4c293100a1f048268a69095a12fc85f83d12689124e149904d100a0d4435e83d11efa16ac1e985ef0f8229a485f92bd1516112438084670dd50d4640282930f8229a44188351209a124c41b826b0a9247dc2e780ab012e0f4c04d886705a604b42eb851311d1219e15a8d4322fd20de149904d07a6011c1174831892620b61498338901f0f4c22d86b91c5515d60c791be89270bb4149880e86a30a4c249833506a20bb4249c805052641342e285cb07a20f4c85c86310df61bd437f87c114d2124c16982cd217e240440f8339025a048409886450bae15d417d449380be303432284928b2b0b4c606805e845f4134949904d03060f448798ccd045e1652407c33506a10a166128c5d050a31523fad18904391f7e46580e110e51ede6a9823917711e261c085e300624c22391c03b0929137e077829c82a3137c0a8840d1261198e21c88368c4b267491989a286eb104c2068a2a817f0dd405f83f888131024202840f139510264e384091389137e0a8887688ab0e1c8124337849241d44ba43339686052c0a0416789da1bdc0b34293866e0ccc14982670f110ffe92784c087132b445f142938526091c19b88ae85270a4c123827f05060cdc1c491e5070e132a1c4c3370526091c13f84cb0aaa2e721a4cb4716c90a4e13f912f049e0cdc1998c4d18ba30941e583d118ae31541428e3518b10a1601e81e5092909ae05583d3012e026c35c845a8297155402681b2821f0d1c486405f8122017a032c1af0362003c1c4405f86920a0c087814b0f6e0d240b986f50df6017c71f8301211e382c331930f0fbd017e02f814b02e6413c311904d0f6e09741308e21012a019490880c280bf052c1a48173209e)) (q (ReplayFast.packedGroup 6 0xa0c00a80b900d2046401c80750a2a144c2e58077032a0714078863f253e09245558a8c81e3072424a8aa680ef01d401c80150506172c11a403985020a0c00a8075007202e2034c0770a5100e62aa85150e0a00e408c8ebb00d249dc721822c80d301248168fcf251100e638285130a2e1a3407282851aae153c2dc84eb0a2604f409c8069007102e600a82830122161200ac0750a36145c289828305020f842e180fd0c7e1be417986731e8a00542ae80b905d201d41f08281050603f4289851705e625b428d85c30ce63d1400a863f0aba02e437c91fd0a8502e628985170a36170c3f8824901723c5c3ec401580ea144c28b851b0b860a0c14083e101fa0bcc3398f4512da1bb4346863f0c8618bc28a85b901ca06b459d82b720ba03c400a8119142a1e1c0bf8139255e0e941bb81950bc9005607285b90f36040c124822d0f0e00540c283a50769061609c8c52820716a419940fd8b920bca03ac103050206cc0d8806d0c8601d400b8283012201340c285b905ce355c16282b71b0635246c38d6d01fa305a0c2c92323de26dc460418186260c544c14135922e2662081c06d0c860eca036c075002e0a0c0c0824b0492076c09a86f309760ff4036822d01421fc4174406d8302092c09a84bb07fa076c37986ed048e09240cf8075002e0a0c14086a11e3211ec23b81850482042408182e910ca3fc4096806c8483017c8b882f30b0d061609a81810d423c64124824b09760ff40ed86f30dda18fc1238075002e0a0c14086050ae645c423d8a3104820ba46dc8185218e04e40e48365019222ca2b9c13503021494124801700ea092c25d83fd03b61bcc1418549053a36e417444bb833e08a447643fd8502005c03a8224826b024409a436583920d9209ac1db0c7e0604123824900ea005c14182810e0a0f84179813502324b843f881851e8a04e41628b21123e03640e4852c826b0a0c14081db0e0a0f84179896d0c7e0604124824b033e01d400b82e90b72039489081b3058a0adc1d2800b001a3d1409a905d0f3608b428e85250d1a0ed61bb92af18a5076e14081db0b720ece00b8075151d076e00b807507b10606140801700ea08943ec41359ef20ff425d83b508ee0dcc32d853080eb01d4321809103021bb431782812256005c14190b923ee06540ed8135151a208c602811910a23c640258526826b47dc29283b1053a16ec04c83971f22138c09a41db8ef623b20c0c0750c7e190c140801705061c141f082f3217206544f284db0302371c15d905d097a2154414418189b606548fb90b905e63b644b6912b0a8604640ed857308e21fb42db8027012e0ecc2f0882b07aa04e409e818106cd16de01f804b074a140406c81c9170a23fa280c501118115ce1cb80a310a9150e85c8c0503220e745468a970d0d04d68b6854880eb0a048958017253e09241238099072e3c7c02580390c82360c6bb8d6d17ca01d45ab40399afa35b466d866716ad005e31c8135002e42e436d4017826a0244140912b0506005c4b6863b0c4e18d431c85cd07a206548f7811903b600e424ac1391715076e08c824d1c4207142b98187030a12e49574039807204bc63040399afa076c01c8d771b0a35b4940849483b724246588cab195a076c391413585060a0400b82f3053e18ec31386350c7235f46bb8d85179a12c42dc9121074a49c409a8b5689632f348048ca70492091c01a853b17ca4afc66d4017802e12c2297d12b22422c22266c2490fb112c631c8d5686cb2e545e48721178d0cce3cd90da85d306443a042e58d460bfc382929e850b0b9c29742358e0a2a3a091cf910b29005e1f08283050218e4313812305ca017c4b6833308ca11e423b846b0dd2172c17480170a3e31447918235050a127438943338b960a0c1408123048e0b9402f896d0c4e18d431c83e106ca0ba428f857708ce11ec236801718a23c8c11a8285093a0bf42394017821a390427184d7028e06cc9a28017059622a43cb86cc850b0ba428f812301220a0c140824705ca017c1248635046a4b84173828503221dd44cc42e985020a0c091819f048e16bc31c82e500be21141998f23051e2a3417443338246067c2d78845086e0a0c14082e500be25b42438653066644bc1e990bf05950cce14082830246091c31c82e985ce0a1495d8998850b0244124863b05060a042f28333001a06449709154826b034c35a412381220a041738283024618e4804852f0665048e140828307c218e431a84b112da0ba4897863b0c4e065404883d307a221c44a780471f9e0a14096813502462a5c8c78264850b0a14278852c850b315c1428c5889630b9402f43e18b6e0364266828109620f8448244b18962173426d8e770bfa1b12258c5cd09b6150c32184b08bfb45ac4fa8b8e8b6f0a042668091050616dc73b83e10a5a31322dbcf1501220a0c2db81910f36313a2dbc28101220a0c2948d5707c3173414086430c7e150c2d48b8f048e026478f83e08b53012445c4543844a1fda29ec2cd00bd12c631d84b10fee1b24362855903661a74006924e899b0a0414182e500be0ba476c8a1b01220a0c49184cd143e24cc240819112d63184376909d144d0ba614082e685cb0ba4172452f92660642296c1910a5323f44ca41db995e31cc0ed8b2c8a032814208922c896f06447e344b19aa612c411c8ce88963) (ReplayFast.packedGroup 6 0x38aa158c4b30b5e135c219829307a20ef41e1912709821ae417f86590562479a1dfc4090485020628883bf0526020436083d3079a135c82685af055e0a4c440814385260cd40a142afa08e3aa20a1c143025a303416983f68287215c110844681030a4c0a1904d01020bfc927801d0f2d02061df84ad02860a4c826912718f614440d088f10d9a4b3478184b70c8a2be4440833510ae0abc5d782d3025a04241af80811ff2111c823859e888f438c43382fa855f0a4c19a885703060a4c6a68447098a03842408665128e1bc437d852110f6037420a82ae888f0a4c46d84470486243c4e58273014e10345d44447888e1bc440c4143877e12b41e084bf1c72026417f846309ce38ac23a814289cf11bc0a1cf1f1f22050c19a8146897f12b480f8350895b0a4c25684bd01de12cc1a8904d031220541769252896712fc25984b9095a139a288c3bf0526139416d86fd09a615d41e5904d18f6127447884e785fa4b3225bc0991efd125e24b8d80877f14441df42b385662ffa24bcca5047a34721dfc2930db20efc26d8770877f0a4c827849705fa0bfc36c80991f220efa24cc6b103d228b21dfc293067215ec89886d9181a0b4c121849909520efc2278183096e13b416d84ff10fa3d2c27385bf00c219946c044e7848622b420689ce896f060c60682d3048603dc2df8d8113ae0384332449985a630342ca8293067215ec89884c109f21c04149833909f2090c4eb904f0db202642bd9131035a1ab437584e31d221804070815110f9125e149904f0db22a342928aa8892b1914858436f9a420dbc30a860b1b250dbe1b78d908913010c81e440588d610dc3de41498292192c52a43fd969624143e2813910490fce34a894887c303943c84391842208d21b7c60f1b290b6e37b902e851726c424b872e8503122416d83550b120dba0d2c4ed0bce0b8c0b78025034a1cd41458280834b0b8c0b780250722105c24281a487230574276816f004a105438482e309220f841c88333098a49721c8c4d926860e449a243e189da03642f383e1061a1cd45558499238e02b43a6893487c3231c1aa83328217042c0aa863282171f444774105821604121dac63120490ece31f8213050d0dee30184e707e613021bbd2270dd50dd6015807286cb0b8c491436383ee168a199c86112790bde31f91b28487017c4ee417794aa170412180d9142205dc4b442f3802a1c220ddc15101b2192a01dc37b0c12184c12b825518062f7c6438cc10076073c02c856124ca06ea174c86711850b76165841913b90b1641c88428573119c3a44285813e02545c442838aa21af436d4281861a0ca2138c645215508d600a8286844b16ac354421b84e609c446241db9a0e0a9468041c9857a051c0dac1f5223d06b623d84671e3e3e440a34199a3da06ac15e8a3b09760c02094cf511d6617c461185f723da04a45378487137a322c4bb807d03321a8c27f830506024a5c11141999ea247b409489bd191601f427f8eb3184617dc53784870602092c2f88ef70a0a25dc36c88550d5904a675985f1249a3d448f68c230d4613a40da884909f213f427f8225039247340d687151dda17bc2a991e903b60eac0ca803f008e0e940cc837702524abc6f08aa3155a2b3c3338a6a83b74734614904d18f609541d4805d06be04e424f41ad9d6617c40e482251ea206d427f84fd09f247b492686a31846076c0d6855b07560f620edd1cd0d5a076c43e86d92106012c0238255007e0d5c10d82810f8a08d448142819c7643ca11ac64f0c260bda10dc93b11ae03b4206892e839308947a881b509fe13f427c91ed1092145c75985f70be249343518c29035608d435681db10fa1b6400690830096011c12a803f0112086c2a58d5b03920a0446b80ed0fa50a062df88b106ea1fe44624235835608947a881b509fe13f427c91ed10923acc2f886a31dda17bc2a991e9046a413487183d704aa12f415c87e71ab6090468a87f904e62312120c61921e508d68f686a303460eaa112cf51036a13fc27e84f923da212475985f70be21a8c2748287049606ac18382ef097212f40ed91e923ce42fc4a741db860e12f48f687d906c60eaa0e4c7ad080a206a0dac1911b864b820d8c8c5142610346ad4185902624120bfc72b1422104c500411386d2044a081c18b091e051205ccbaf05de14fc8ee835e80eb1bbc8b0401780861cfa00ac069002a155400b401580d202e494b80150172091c124824b050601d40488515045a02843f8819118c22df462d8bd1186231743218ba718ad005614080690b720054809864307b102e605c927701fb190c05c8281044a01a205cc069050601248168fcf0122025c3f88c0e80db06d4446853480d301b405c862f00d20a0403a851301fa012c7e7810304c903f603a851300d20a0407e8103832a071207ec0fd00da02e4317826481fb02e431c863f0c86149c00a806d0fda18bc048806905060a0412680951e3211dc75f8c050b6e02aa078c4190596017a05cc0b90b9601d205cd29f00db01b403480990492092c04882831f2201d400a8515151a3bec25b8eb280db49fc034c28300d2190c31c82dd04920244174811925c2061c0ad822d0a2a01b203bc191099501a6547863b0c6a0a0c14090090492091c6be8bcd194e35dc5f28cdb0192073c01ccd7510d5005604882670502)))) (q (q (q (ReplayFast.packedGroup 6 0x202404c812308eb00fc049412382460cd619a808088c70bf422dc29d0a4a08b2034c0690db1112627480a309be1302223c56d22f50b2601f8095059110f668a90111a3510ae2338fcc884308b48b980a31c6d0ffe13382731bd6125a1e7c6ad21061b621dcc2f11fd10ec644780a711f50d2e21f891085d340bc0c78080858b463c0f142778c7618e4403421f843e06fc11081ab103e09da160c3b10f050ac6492831f11dd02d605a8b5b1b120e046c640b5816a2d641c18d8a816b0df41a540b381460ffa002c0b3000a02d2155c6ff02cd085e68e823f1795078631e842e82cb059430b859082cb35bc30a8d14822734646bc860f1afd030e5e2919b1a2d020e168801081030a4c61e80811062026414980c302ca008c1e883d31c7216bc0418339042e044c83782f1051a0b4435e85ef1efa1bfc31881e110e641dc83a8ebd1b5e00241298cb4851b017c30d4217810220c40e0c0991f210596040883101320a4c8168878822715448b48c48818720c493f8080810749d419c40818526307c149806b004622042aa88a70102020c81286371dee0f5c19c8051115d020e8bc838681030a4c03588810aaa4554006903d22ee06ca035cc5b187a08fc5be4033857a4822011c03301de00ec01180490342025c0ca80268067008c01d80810f4e0f4c94983d10aaa060c36b806b101e1bd437f803280d713942748033804600ec0248fcf252e00cc380862300c70a4c1304033804600ec94b80491f9e1e9c1e983c1225e49d40d082930d72118c19581c1028d008e01d87a701020a4c01b86fd0d821bc437d838700c612cc06e806b004638fc81e8bf5001e060c54180330fe612d41d782990a3e377c041801703ee098c0568183018603842108934818720644eb4083870e0bc402182b11bcd00ce1dc8752804701ac01b86fb0de21b0401d87a700c612cc06e86b9070e1bf404081a105260adc0d4828d0186008c15d8183010600cc478408383061fcc25b83af004e0b143cc811b00fe051c23f808304e62dac05381511a4e166c21e8c00810721ec2ec87df01c22344089888680470ef41e186cd0046020c7e040c38f4e11d40b28183150648641ef406b806e1b0401d80630966171c35c86fb0de20a4c33780a322aa118c006801d013e40f414e92210a3e3c0c966860308ea07241314063852600ec0408037074229f42e386b90df61bc436086fd10ee40f403183c30d9a030c07781a1053a147c10b815b00d6009a10bc7b10d1d07060fa825a81870a4c1d080370d7229f401d80810d8221dc81e80630d9a0f0c1de87a701860cd40d088290f323c2c7e040c38cde0ce2031c2bb1112060a01bc03b006e0adc14980c300a20af404081a10382385438a897723ca40942d58a7d07421b34077829d02c220a40ae80631d66119c758879907bd018e14983a114fa0ce40d087010d1a216427e806304c1070601d80370526030c2dc83c3079a1bd431886ff0c4617140e08217120248841558a7d0d9a027604e8260855748842e2915f013e4b340fa81650555085e149803b006e030c37a86310c4607040d0828f108a16e4113842a83871c9c2f341c18b8a0adc19c85b900a206840e1828f051a211401381c100fe087a0e1c90122aa488453e86cd01de12fc0b140c3807600dc15d82bd056e02042aa81a10526060c45e83b50b5e12cc81282170a621bd437f86370c46127416081c3051a20cc25b80c2838700dc01d8293057a020415d8183117a085c160828d034215542d78531204a18dc25485eb0dea127431186ff09660ed415b82e90187070c12980c3058a127c0d48b31084622ca061cca9018609dc00585e48387098c0e1849f05550ba61498183044e22f2160c29d003a455215dc4d72319085e01d8037051e45544bb8637096e135c00690d3013e188c37f8525052625740fa82aa806f00ec04082931c7e4604856903d038e010c98682f1042e14944bb82af0dfe18dc02f821f006e0ac612982ab8162187201bc29316160aac01b88ca842f00ec838903c81033d2432a82bf0d7a1fbc71f84ee80770a4c040803b209a1b642d784b30d7a17bc2a882bb1efa121c42b86310dfe18dc6288fd921c60ac426b82c116d21124232846708d215dc12981bf030e21cc0f581e51a2a320c2be8c8880770204149803b042e0ce415dc6bd0576425210cc6130c32346210bc29310f200ee19a80810caa0684149845b209e44c42bd809909ce0bfc17e83cf1d2221f425682190076152c24d84bb090e03742b4856b1d7e098c33481951f220d5c10b80c30b3e0634720815101c21264459840d134500ee149887d209e026419a864f1f223c7c1ab85d7074a0e0c17488cd133e344c29c803a84330a4c22d904f010244c42bd84e705fe0bf474883cf066a1bfc28882550be6111c31482190c9e21f482780991e3e0d5c1d2899a8a231bec149845b209e0204898857b09ce0bfc17e8e91079e191c2a585a11c1a135c43844ad876212b2273c29308b6413c04c857b22620cd404086550342028c5468e31249e22a4256c51509821a1c26b867888b7020414986bd0aa20f4c1e883cb095a38e453487c109ce38ac22d87db0dea45ca273ce3906a20a4c2f784bf82f60982256c4ad096605741a844ad87a20f4c04085510d7a2e342438c5110e23f62223c1c70ec22092204ce3905fe) (ReplayFast.packedGroup 6 0x48fc24786711a9a03b417e88f11a7e3acc23b86e3036103b61c782d1059a04cc177837f133101ae24786a3172241348d28c2312ee1c5418383010dd609740af8299056e11ec0e4405d80d2123c11a805d00d62ebc351824b04923acc23d84771e9a444c1af406b80d2469405880d900d21f34035805d033e08d401982270496092475984770d12444c076838f0cfa36045e585bf014e1702076c48f020a1344719406b80ba00cc03480b101b2050403591a50f5248fc8de80ec82830244812406b816201a402e806b046a0bbc247894f234a08d417785af0d463aa412390cf017101ae13b87a925e1017611a803300d2123c05886a309d20174268806b0fb209dc8f487fb12ee05b44de815f02c2306c23d83e880d71344251810d0281017611a803300d2123c05880d900d61f64072820500ba051c1c78cfb1b0208e45e54147846a00cc03587d9040a02c4034848f01ca01747418199028308d41028207091e051c0a0847b025101760cd86a309d245b433e85590a9a3d240d4882300ba0c22035c069016201ac04892bc80d700cc05880d900d603b61c78179179501ae11a803300d2123c06c82ef03463a0c06f806b07860ef42698091237e3f04094836d011610ac10481b1156901ae11a82ef01be068c0198069091e1a8c8d28c2309ba0c1c180811b037a01fc3ee8147232e1e9c10e403380d2123c05886a309d247dc0ca87e9012201ac0a48287094e0d7c27f804b00660c1c3b38977257a068c60d4033a3ee01a404881490d4606541af804b001a129c14384e90162123c3f484d301da00cc1258eb3097611ec23681ad1e9a05dc1d98ad6829313a435180b100d2123c3f484d3012203b40198149013202ac7c8804b044215ec95e86d6844313a435180b100d2052404c80ab009601ac7c88f1f091e1fa4269809101da00cc0ca80d902ee088424b8c510cfa0d8409481c5239a1a2433c854b075108861c78361239a1dfa0bbc06b01323e4427486a3016201a424787e909a60244076803301b238ac95e82fd0f5e0b444e14149891e1fa4269809101da00cc85c819501b2413c3e08977217e0f4471592bd105205241b0845f0486229413990f2829347348794033a17206541f09297205a0124184809b0066153411886d680d701a426986a309d246fc1e5814900d64a5c81686d3013505262748069091e1a8c3f480910162036414380b9071e4b22035c06909a646fc1e5887880d301ac85c814900d2172c2e2883e80d30524035819523ee01a4351801506be0124231414980d606548fb8069032202c40a486a306be012463082f310f10526035806903222a5c85c80b10d4613a44bb83d3217e0f4404d93451e3e09e47e389bd0aa22f9a035c069032202c40a4806b02ee132c38a8f4682ef01ac8128177110101ae03592fb02ef092c1798dca829301a4058807d0d121a2c00a81910442211403540698162036417a84e90d9e05bc462811902ba3fbc96c834f1c8a21340538f83013e370c12982571e8e01a45df8bc9172a0b641908bb9002a1e0409c8ba30e2247cc5844069a3ee10240d68e2d00d102c605880d90d4613a479382c709b60b940c88a97206242fc8168f1f1f8e3acc92685d3029227340bb82730672092c2f083cb18ad0ce60c88463079630fa172d0b923ee2aac7f78dc3107a4312163cf2701620364163816f118a2aac96c8eb9004a029c48c882e858f02c40c89307139908860cd819f099502c635184d50dde3a7403a855123da20d200fc5511e920b940ce904d224e31ec2d784991efa126c22180b1044219f4163833b0672314433c86370c62188c1eb881f003e194453a804f0cc6403c713838b1c0d08867a482e50932126c05890e7006f00dc77b40b18886126c7a482e5209a16bc24c8f7d012231ec893819d0cba03cc501809f093e0f1c0c190b1058e215c87386310102438c09687e30442219c058889888873d24172904d0b5e12647be849b088a110c87383d78c6e00dc45383d689373d24172904d0b5e12647be90e70c4618dc2a88c7b224e067424d8a03093a127c2558091033a1c1441186ea893f16bc2a892cd08423144410449d888a110c25b449b9e920b9482685af09323df487386230aa2024425d87048837235c3f1841a89333d2417286bd21cd0b9617286bb1e920d047c8435794d21f0485f43418132025c53487c11c550b961728f4903823df453487c107a616ac85f42e583823d24671862303823e4404a826084d32a945728a8515e62fe4559413d8322339a091c01513520d044a88905135e227420a88691366006414589b482034344805405d823601740a3406980d240b404b80491f9e1fc2034c101209e048c32180688247040494f406980d202440918101180a046409e804b01563f3c04b8186827b149c3b380691e1e048c080904f046a024460291f70fe202547e78f9103464a7c2a484990e090406034809123ee42e409180991f2202ac78f85490b2a012c00a849706ae0b94293887d1e1e1d9c231933510f204f43f882570c921c1437584770d12431443183a308be140406c810101ae09a2231c19110f10b960348099002a15ec8988f910a9247dc048812307921dc423183c9013202cc1728e908203344c0808bfe8933431478c448787061ad2091c1230db20a4c547447f9dfa14f2091c0150d5a)) (q (ReplayFast.packedGroup 6 0xf45aa8d53008235c4650853b0abe18342bf8ca1034e00d43348bc68083016c650829f0e660ab40088c13008203a428c82c90fb100f601e8d191ae200141248ca1000a093466a81cd005e33dc88687630e3e169c02b807900e6101c20980f4808b038c6a9403d800a099c8278107000a099c36c8ca103be35c406b802f0eba0df47ca8d6a800b328401e8d1900b22d5401781df008a34645f18d710c220f8c0658055000901165f1803d1a3201645aa80cb1942077c0178055008a413c04c871700e6335438d8757078a01bc6b58d530a8e069c071c2ad1f22304a037c03d1a322f8c02c8b55008a0f146b582d71af2032c65081df0402038c037889a81c718148e683351b05032601f86ac811f07fc6a94059808a00fc356803d8ba601645aa816b008a00fc5f18235007a071c0fd82151ae235cc66a82450b4e0e5c67b403d80b22d540228be3194200c41e28235072235ac0e381fb1aa600f42a38cd5220a1d543af829f055a1ccc3ca8c130e6210ec5bb4059808a2f8c650802f02d608d48fb81c7011e01641e28d791ad614ec2af83812562178a02cc1c703fa3354882875f0eae1e541e280591ad6304c2a38b77008e069c21d8d3c811f2f8c2e98d7107f603341f188bf01b221d202cc1c7042607f41e28d5319aa35ac1568b96808b2f8c6508bc70db21f64064804516aa091c66a81cd220a1d8c38f9116808b1b64022816b160101163ec86d9194235e402281cf028101160228d6b1af22f1c3ec86d900b22d541c0926b0e321f3c882814080b31f6436c8247008a35ac1a28ca11af214ec5e38035011e1b640c98cd500b244143aa875f053e1c34071816b0722354c5738fb30e6501166bc804502922d5409c8c5a8293328436c81e702921c643e7910519aa07e40b6c23502d70a4c6c14149978e32840f39116828f07e411a4045994235e429d8bc7006a1f6436c8d5303ca01145aa8141018a32846a981e50a7600d451087551666304c573837914e901166a98ca1008a0e548a98cd50eaa0ab45738a75182503260cf8be3178e023c2e98d7101920f8c0a38b55029235e46b983031ad601140b58d5303ca305466a81fb084a225a0b5c0450422109400a88d28293051c5aa8be3178e35c4064808f048e335460a81cb1aa60f641cc82f71b05051e5f18d71178e03240478d71028e07340a0414797c630540a0c24719a904ce8918d7880f70e0c03d412985b23582080cd7902e20f146b540ed83da077c6bc912d194101be31e8d82800b01cc38c871f0e521f243b780050a1a09f418b8d6080d7010c0da81f50a2606ca018c32300d6360c14983351a32354c6b080311afe01bc5e38b910db203b416a82d91a8a3354705825306c636045f18d79018e07ac70f8e1281db35840898363119d01be6c18293006203b46c18d61066a04046a940319b06358419a8d53119e360c149806f025200c46c186dd052634640358aef15e2095482783631af218646b883c90f2104a62b88d8305263464035825504b2413c5f181b516aa032c47040bd822a2512037c255172100c60188d8305262e446b083351aa601bc12a88ce80df360c14986d9178e01bc68c806b01ba09b4139811322462d5409481f723321b444358899116621fc05e889e825301ac06e8d83052634646bf827304da0cd46a98cd500ae224c3b1871f06e900c66c182931ac20cd46a9803101da040694b812881db413c052c35304c100c66c182931a3201ac06e826d014a35e430c8d7107920f140ca8d6b01da0fc45f18133252e096c55181f516aa178c1c08031020104ce6c18d61066a04a46a940ed9b060a4c0358d61066a354c5778af101da04a601d82d51a8903b694b8049205a3f3c04b85b10eb502966c1829300d615940528603067e16d4024912d03ee3f3c12d40a58aca01bc0358d83052602941e4841d0e0236dc33b8770814b15940378d8300d6029426d8700814b0ebc07683d480df01ac06e8d83052634640408aef15e213e40c684ff227e184410c8d7f1af2159403780a51e9603b64cb8df2814b06549488ddf0c060e7441482c1067d01be95182231bbd01ae6c18293066a34646a98d6100d62d5403780a50db2448c6bc81eb113a07d446740a59a3219a478f803f01321ab48918d7904b607ac0fa889c80df01ac5aa80ed052634640538bc70cd23c7c5f18099019e44046b8406b81da0a4c68c806b014e035c0658bc71ae22f8c31e83c5012a13cc083842c80d70cd46a982931a3207a403780ed25221bec30282ab00d62bc444e80a5178e04a4070811509ae162c24583cf0fd21d242ad881e8253237446f84cf17ba20043a2816b206e053c45a8af9110d029614980a517220cd46a98d1903d21814191827d0eda1c7488b837517c6015c083c25319a903b6035894901023584058c31f0bbd01ae37a8d8280d3065487e405d8d4613543778e9d00ea154441a403380ba00cc03480b101b203b436c806b020e0e3c33e80b9842e3602035c05d006603b436c80b100d201ac1148c23234a067424786a3026614c44118e83025202e4270413381b206ac8e68179174503b606c80b100d200cc02e806b0452469424786a309d205043d4923f1d5231ec26986711a9a0e3c07682fd11e246fc09985f50dbe04a2099c0b100d20364019805d00d605048d28c7b0d4613a43d482291d52) (ReplayFast.packedGroup 6 0x41341a08f91045d011640480450d7a0cd40118efc808b000c40485cd01ba173c174801120120f2c1e08d77008a024c57e8afb1e3e19a40a8809707f60fe42b7882a808b402402288090006136c21a8afd15f60a5c2208836808b20242e684db0d3a124c8048afd01262bec04d8f1e800700640228003209e41341e580670279011600187c1209e13a434b904d1c564b640ac85c70022173c41183c107960d0478a84db24a60d5c78f804500aa1bbc2834055805a000435e9282808b05ec0cb8de9118a1cb4744802c8007000c11a80450722084c0fc85e109960f4458c40459e2a08d400180450d2e004426d85e10996171c2e7828307961f544118ec918ae0cac02a92cf077d000e02b92d9008a1a5c008802d0006171c2e7828310461ebc375829504a236e2001c05725b20114016823502321a5c274801109b61f6423891610d96000c8fb8195206242fc93688511e3e1064588804b076607e458787d70cce33c411b8c9a80af01140c840558c023cca022c01100830014141845c807b068404140398c26000a01ac8231e6500be00a904e805b043c1a38087138100ae39b88468053336c067864c804b299c653400791ce29140578980800b135403a4003806203ec0018d7f000a4a4468c8031000e00a46c1862d00562f8c06580c716aa316c5e3803f005a083c6bc81390322354c093816f03d6009413d852d00fe16ca016c0051a3200ac5f180c7178e032c0648b548057000c6bf8257000e000c6bf80291b0618b40028b91078a35ac12c8cd5012a34641f8842f06f200c4948802b1af213cc29c81d516aa30741648ca904f60474045852c8057001c0018d7f0052360c31683bb07920fc4217803115de2bc42b2838d0736316c0c8817b02fa374c6ef4029808a001e0028d191ae203545e380cf17c6035c5aa929123ee0b22002c16b000a000c6bf8235000e2d541038438800f00145e380031afe03141288be2800b001c0028056800f001c1098234800f001c5aa800519aa000c6bf825117c613cc06683c51ae1001e0028cd5072200d2002c003049e35fa001c0050006001c014802a800f000c0028007005307c40b64007800e00a468c40078006001c00285d30c8e19240fb912d0b72411a014c0071ae21844001802f000a226c0fa81f716aa01ec6bc4003800e35c401780050ba633540018d190c2200a4015803916aa47cc56587630eca1eac3dc8d61064a354c1068d790c8e0e0c466802d22120e941aa8537083500e666a8029000a082c01a402b9a32001c6b8800501aa033c2118bc71f9e2f8a014c0031a32001c6b88611005e00142dc8d6b0052035406780d7178e2f8c5aa852f21d644b42998379183a35e2014c0050b7235ac0038d7100063464308802f0ba6226c32388a1224606cc5aa802906fa1d72001c16d007200ac5aa80071ae200bc00282091af236941c1803d17c6091460a850b00062bb201ec0071ae200ac5aa8005041235e41c18039007a2ccc5e3403d800a00e40158b55000e35c41048da51af205c46b580511f9d00e60158b55000e35c400280d3019a2f1c1a98be280570104002400780aa2d5401e8d19000e03445e380cb17c60d4c00240078062231401e8d19000e354c1928d60800f01545aa803d1a3200bc00285d3007208340f98d79022633540b891f3159635ac3af876301b21c9439c871f020238fc5e3829f058600ac2b380a918260de400383df087603fa01cc02f006200e202ac005007a01545c8805900863f3a02cc03d00aa0014906806b19a901560028055041607d402bc8d51aa5015601e85d3000a448c0898d79008634640d981af0a2a14cc02a8be300ae293c66a405780d6001202ac05b0a32094c5d7915e8083081c0b6403d800a05b40f88cd5040a00d60948d52805f00bc0e38d19006a00f40768b54807b00f46a9813f038e04ac68c8aef15e201046bc81d517ae3352020c1c7000a44b401a403d9a3207ac0f481d11af201045aa40359a3200f45aa80351aa607ac0e88d790083080c66a4035800a00f45aa803517c634645e380c716e6071c8908b3b0b724154448886f11ad00f668c81c7000a07b40e98d7919aa153c7f34035806a2d540e3803d02da346201ec1c703da074c6bc8e4719a900d600281c7006a05b468c819b059200f48968d78807b071c021811700b602342488aef15e207548c78cd4806b00140178d191722094c66a81d5026500be0e3816c800b32840028035005e00f45aa805b0082133436c4041838e2bbc57889851af2073c0f2808f19a900f60ef81cd008100be01e904f0db200bc93f8b54805f015466a8c5b000a00f414286d9209e346401a8ca115de2bc401791f30ebe0f147c887571ad6304c2a285471b02069c14f82a71a8a065402b817b23ee3a4417f8e0280af1b6487e8031083e118a02ac005007a094c82740458802450a01ecca1007a2d540178035000a09341248cd50fb2443404a875f0eae0f146b58547034e0114650803d16aa00141268cd5221a00d412487d9078a1d943dc85631b0635ac14983b31af214ec1c08582807b01546a9816b006a360c28781fb11a900d601e8b55006a015401e8b5501921b6202ac16b072100d60028ca11aa600d40ee81cb008334641268cd4806b00d46bc803d16aa00146a9804104a62352020d04f02d6085411a4035800a))) (q (q (ReplayFast.packedGroup 6 0x136c2e7868f1ff60b3c5708ae3217d014e35e86f112be17740708053261a40f2029c6f10f61013e37886b90102136c8aa800d207a013c0c487b0809f2b8457192cc807b3f3c12f402589b600941b5866f067500962e785cd007a0cc433780190036037412383371c72455405082ed00320bc40278025123a3a544514025804a21b4487891508a623aa012c66f0036028c0cf843f01262bf457d8cdb091604ac41590430049013e4c38991076219844a5403d90be136c00d827f048e38e48aa833d003a013c01e890503c604b4863403d807a4aec5e680a71131013e95d83b1179900f62ab80e08073136c36584f50046196a00dc003003600b60408c608037000c00d904d0526402200dc01b00060004017802d0602068434e8475075500d606e861d082a104c206862503c62ac4278402f866a008c32f402d8002000c00d875909b647dc6718331218e17e435d8afb217d006e40480038072173c01780010006006c35e8707005a413411a8c470eb201dc96c84cb0232068c1778503218e037c428812d02621e2c0de87f4805b000c017801b00721ae435e85cf0b8e000426d802d0e0e08d43ac90b9006a10dc0d1826a805b1c1c3ac87c106ae38ac01e8823027a06541358ce702f63ccc0d18cb28037006c00191ee803700e480483cb000600bc000801b1aee013c34c802c809f136c363866d005b0f2c42d80dd03760304016401ba012000485c884a8007000c804800300720f2c92c40038072006c0014045809e2312001c4db008a000a027c413082d01160c591be8007013c01c86b90d7a173c2e3802f00021d6414f800307a201144078473086e1f0411a81c700a6011c7e7885b037e09a2029c23505a600f41d981f90809011601c8003009e011435c86bd00021d6426d84b9217e0b4c0ca90fd04c2051c13240038dde00e435c86bd0b9e171c01780010eb2136c8268c47046a000c792805302be123c0d182ef01be0b34013828f037a046c03f80890fe9014e01c86b90dde0152027c6ef00721ae40278053097a0156183800280a7013c022802f0dde41342c08235188e00e42e386030a46147c35c80010eb2136c260805307862ad40018c2902c202240c0805680a7013c3f984ff0995013e377804500721ae4034804f09720c1c1d3404f80021d6401c86b90dde00bc2e386030ae21af426d90bf05a6096c1778234808b011401c86b90d7a173c2e3802f0002136c2ff804f23ee014c6f1825101761f041ab9339007a14c4605816280a71d6435c91f70dde1af42e384db08ca11e423b846b06f6026c85f82d102c60a3c42d404f9fb6107c1d786ef00721ae4000904d046a09441fc846508f2000c6148f4d06bd011620f86ef00721ae42e7802f00021d6426d92a1201e42d437184fd08f211ac1b983f5231202ec0228ab50cf62ec430680dc808b1d648fb90bf02c6302c42d403980021f6401c8045000a3d2c7ed804b009e2cbc3cd869d18520d7a027c41f018242e408f4045805e4a7c01c87070c023dbc6024039a53e00bc00084db00721c1c34b86cb0ce619b43ac84710fb2026c0228706806b28ec01a4045a17202ac51d84a1249242a201cc039008a4a7c01788c5209e08d43ec819521fa0e242f084ff0fda05fc066808b16e9011601c80d9253e413c23887d900021d6426d8235032a43f41c485e109fe1fb402286b701363c7c5ba80cd10f5011617784db0d96371c34c8db28073062c2f0402f8b9a00ba016c3af2081000e3cd85808003014c001804f1cea136c3638f11007200b40229009000247dc38791ee8003402457e800115f60e4485f8e2b0f6a03bc22840538006013c7889009091e1f82027c003005a1a7434c929f20121aec81f91f7053500e66718003805a011400184db0072173435e86b9009e01bc029821b01b9014e63f82b31a81013e0228059000600b402a803904ce0e441d9804f07a2173438384ed0bf60e9417084db237e062c0298921056202d2029c3a5065e2f643c2892d1dde1c2a027c0390b9a01140018707009e011402c83b3072200e435c86bd0b9e171c2e68055005a000c00884db09da38bc2fd805317622ad406e860d0cf609442c080671f820d9c2c984bd060e1e745ec89f90e15019e919848d1ac6180a029c0030072013c022805907662ec402a8ab507221734029835901ba183433d82511672019c243404f808a01641d98bb100aa2ad462383910072173435c86bd00060374306867b04a21604027807301ce36e4183806700d9013e26d800b009e1fcc1d284af097a0ebc48d8ddf0ada0492039c111025e26e4383406f86ae413202cc0390d7a00b46068efd01d201641e8827080b3210400180390b9a00b4022805880cf2ce406683488073413c0228039161e0ecc5c7863f005a000c02cc70709da17ec1b24039a09e03f402a87ed000600e406e405782fe231202ac05700aa13fc2f0805700aa006e27f801a80af1734321904e80ab011402b402d808a015402f802d00af000c383402d808a00b402ac045000613b439e402d805a47ba022c80900b21aec02a80450006173417484db20120f2c6bb8afd00ae10cc04d8f1f0001016602a900900aa0fac022880900060f2c6bb83d10796173417484db00ae4a4c7b49343008e0efc2328fcf07f1015e06e82e9087e19ac48740559012136c35e82930d72) (ReplayFast.packedGroup 6 0x27c04c8063022a015402b86f512be13ac03484d7098101a60c1889107be10a45ed88da80c7001c02b86f5123a007422d80990862001c040800100a9015e003800f0e02001c19a80010526007422d8099053a145c01f800d0366195c94880810552015a02cc5bf0061015e621803100ae015200ec03f252e007402c891d000e0cd400082931886020401880550632015c1298db90bba1bd447b4059800e0cd400082931886003c04081150062015452a86f512be36e4129805785b227bc11f8b948087296c18d89f2803b001c00e803f1bfe493c1489221001e1814380844909ae003c0008183008600c42df8a568087045448e8885128d003e01f8001001e38040218f0d0f2e007442e4043800e00fc1c3800f1bfe06a4149800117223f3c0d58e010de24a4412d8261037e111c34d8038801f00fc021800f00c627c2007c007007e003c02186f100c6014c4af400f800e0a4c00088d9007e003c7a4929100ae08b4927851d0a4a13d202bc0070526000446c8081013201560188e4d047e2efa021c007123a1bc4040894903121d3a007c0070de200fc19a800f00860154031891d00ae01640c1881d1b4501560218007007e003c000805500c7129407040598cea0b3a02ac6f112920a4c46c8387066a0164031929700a9018e0d4891080b31afc02c405585262b8c46c80a30de21bec06e8081066a016482486b70ea21304050805480b30b3c488405595c62364729924f016644e402a8f0902f6060c262848101b5010e4a080070de20cd4149800100c20b3c35f86b700862e443a880a300b208b405084c109d6257c5714059800e0a4c00083350de20184167803f070e06a40218b9101461d4435b86bf0cda1bec06e92910a3a16d402c809f0d1a0a844af836f15c61504260816301d641145484059972216d4948805512be397c115890704c501561b7836304c5010e01f9297000e1adc35f86f10526000436988d912be13ac213403f800e0cd4149800f000200ec86b8055059600fc00c8043123a015e18d8914808710d43ff89e0807f00040038055006200ec19a800f007e045402140558526013e82781c10db1010e07882cb05ba16fc4ec403f800200c40038293209e1b6404c803b066a003c7c880f105960b742df8912800f001c000803f247a00c201fc001000e00f69a892970c55001e01e8001007e49dc024801504fe0e1c0ca8fcf0062024c5f2808d24e648cc6f785bf000d00fe01e800104964a5c00a827f0b7200c40498d85224635f44ab86070dce037201ec001253e2a3c00bc0991e3e024a007c001053e00c40078093002e3fdc1a6929e802f05cc68f862b047a2a3401f9137194d003e1498335001e413c36c803b03821062007c335052600c414f8e3f001e06dc8248517002e45f47b5922b004b100c6648182802f0a7c00781b70a2a412400b8a8d2456076c1198ce9054a339200bcc430172076c152823f1769003e14f800d001e01240268b91188608b4292829b170608fc6364001804a0a7c0008293066a02040118029009e015c71f8ffd207a01a437a86370c620034021801722aa2f6449680b10d1d00a620c801f1df90006012829f0126000471c9155001a007481e90e704ce3184284812d08a100060128afb15fa024c14f817311c63c7c5a183d30002025c04d85ad056a45cc480903e804b009402a8029007a024c57e8afb11c63c7c5a183d107960f4c04b8ca71ada35dc2d689eb1aae14ac6be86351d5100f60148055004a16bc71c824b002a38547548d7d09623612014c055005238e48aa90e7001a155481e90df036500a601e80551d4e338c897804907963f3c0498d1f17ca35f46bb81f5005100f602a80251dda01647538ce3225e01240fb803c80b3015471c90e72246024a014c323005101560128293066a015402b85c50c4618dc318805900d2257403181f50e4e21ea034c0570c6e1bd414985bd022a01a48aa809f17b6237445a88df26923cf2034c11500ae18c431b86230b8a1bd419a829312ba1a3c031895f03ea070a031c55521a644842dc8017084611f45ec889480b338e4052405780ae01641e883d30e0238542d587150dd60ae495e405980ae019c70a85ab0aaa48fc8f2871505261c0437592bd08ce135c3a483c313a61b0c21e86190185015e01183350526015c031805900cf02f452a40638aaa48fc4bb82cf1c7e13bc40240598aaa48fc02b8e150b561c54033806900b2020408a82930aaa48fc0a580f3074229f470a871513e20554031817b0b5a130c0b487471006097490f81f50e4e237202cc7150aaa48fc70a85ab00ae052c0338069022a0a4c34783a114fa01642d686cd09ae257c14986c30dd6119c23b825d03ea2e7c39383a3170a1f7a034c2930d1e1b0c034806d1d7e0542036c4770dd61772034d08702a1019e14983a114fa0204478818900b30a4c04e926e80af155491f871500463fec3fe806280ab020402a818906a101560118335052600942d78e3922aa015426b83c7079a34fc15790e300ae007c0788f7c80af060c16682432162090202ad15501420a4c71c912718f6028c2d78023066a130402a87a912ee0b3415a822480ab0cd437a842108fd009626d802505261ae4027801b1c7245540518c7b224e38da027c04f03120202029c31b116d013e02786b90d7a008c19a829300a6)) (q (ReplayFast.packedGroup 6 0xa4c00483010db216bc3d4923f1d52050c2a98644801b00340168331000e439c00b8007001a279c671400d800e003494f902f00310036174833d001e001c00d801f003a00342d78f050f523aa4169827f000e048c09684f0803b003c00390091e0a006c2d78023212a001c2e885530c8a1874012801d18190096121891113ae21a44ef40238036000418085af1e0a1acc121891113ae277c43488aa803f001c873401d825a024a00dc0070036006619d827f048e001c95d8122801b0034007c2e90002003c1808019000e003c00d83d107a642548fb829912ee4c3c855859480333184007800700360f441e9801910e2253a00cc2e90002003c00383d107a642e40ca8af9025a04840988871008e00043ac801b0676137457d827f058a0d72007c2e901323e4419d88171e0a16bc1e883d3000e003c7be8c0d089e0b4c1a5400f81320f2c19d824b04920fec40b82471c720f441e083d31e3e065478280dd1f220cec13f800703c6003c5748905268a038444c894d135a176c4d1400f867609fc7828007086600d457f400d800e4022005c2cb0832014a004c0f108fe007c0274007805a063c00380090046002c0078455004600042dc8ef70061002e180800080130004003800f070e066c0249297032a002426e87008013003c897929726a2003c8959297001200342898001032a07140248fcf0016145c28a912d225e001c01685b9033603944b683ab211e137413285270d1a180c1f78d57132e04ec05b8b5703ae3372004c001001e00242dc82bb06010036007912b0ab200242dc8a9905f5002e007800100120adc94b830080130ba4798801c800f0244000800f0b720e1c00c80250ab2153496e912b03663bdc006800702ba41dc00486a50f9631441f68469030e094c823920a800f003c01285590366002c048800100320e1c2a68ef722423d2414980070dea0cd42dc88711f6e31441ae81c51662167431e8a9e804b024400c800f0526001c2dc8a990049001e7988006804b060c00c86f5066a0a4c048800f0b7200940d985130aaa00dc448929711d100de01681890a9e04b4007838708fa0d72018c50507b90096024804d00460b3a00cc00f003215544644019802a00f2007c3b90526020400780490032000437f86fd02ce06347e7929700020b6c130871500b240ec46c4019803206ac00780490526066c7e792970756207c0df825a8033003c02482931c7e3ff48dc9297205a48ac24a8024801f0cd4149819b001e1bc416d86f50062000400e83011dee141435181a9204a0c14414807f023613dc1ed83dd07be0e4c10f400f85d200740d580010336006440f8023060206a4007833505261c045d782270b1601fc01340198002066c00e800f05d6008c1808293060a06a4414807f0a0a3bdc10f83b50e0218f41ed400f8002007400c838705d6217c01b86fb00460c0482e869d1852010c01f81a9033620a406e8ef720ee08a40de826310f6016c0098ed904e6087c0a881830af2014430f85bd001e1b2c0f0858d107501463f287eb1bee39e47528da311ea36844a140438352066c0218828807f00741c381a903360004011803720ba20a418086fb05d6217c01f804384ae0e1201fc01d070e06a40cd8001004600dc82e8829037a006437d869d01ba30a4175885f20ee098c0098ed901c200fc02885d5008609cc468405192f6237c22c8a3e808717544688971014e0c7c5d2403f807e340c68682d51a4900fe0708273110e1da42ec4037803a437c1c34023803a000415f803700460a4c83140238d3a0afc7868023056e0cea01bc037003a0adc018833b007e081c049403f803a0adc018833b048e024c8918d571afa336c0ec8122806f007415b80310676238c93b403180620074245814c806300c41498023003a0af401f85b90ab601441b38001233a066c0a940318e0200c436f82930046007415f82bd03360004537855b057600fa018c70100020a4c0118b9105fe007415f82bd03361bac233822911da156c226401d800e0a4c7fb8092800f00c400e8183000e000402b8037008618aa01bc0571c7e4604856805505e219f4151833b006e0f5a02bce3f22de01943e188bd05e2224481280231e0900c600e8183000e017c12180f70b7e00c402ace3f2302409470a86811179007600e862b00aa1f0c00e80551c7e382c245844c80ab0074021c33518860154040401d800e38fc0008489230213bc26b844f12ee153404983d70601001e71f80070912460400e8bf50d7a024a00ec38705e20cec1c380072302173401182f10032037402183f6800f0e1c0008b9105e2007417e800680a70dc4070888a80872e0c139861c800f015c003403f830637b4448401d80021a7471f83051c16371c26c818324122242007c0f91785001e04083428003003c01f80070526000400e8b9111b201247e780430dea014c08a825b04c201ac316819703de237a029c00700861bd41498001003a236448e80530bb9010e003803f0526000400e8b9100923f3c46c86d3001e018c08a803114aa01644b189f300860c6412d826112f20d8c36e8165085a056c74840638002003c0318059128d018e0078066803b00fc94b801d000e020419a82930002015e62180558062015416a8bb5047e340200ec0a3001e00fc003808105260004700922125b6007422d87970142) (q (ReplayFast.packedGroup 6 0x2314003801b0e69000e000800b00120014007896b1b92000a007c001001a1f3400588c51246001c3b58734801b0004004800500560102005c00101b2001c39a80050022356c43d800b002610341ad400b8002001c39a80d900124a9447c830f02ae1804002887b04f6366405692a080130004003873500120364513800b1fba25aa005c001000e1cd4008800901b2289c79e880b0f3e00142768d5b00c2231400584d50056123c0c591bf1db20514199800d1ebe107c0078013090601c2004c87b002a25240048017001900260008923000e002439a40178002001c39a894912460014015869502060d1a00ac0011246001c39a89490022356c43d827b1d3223e2009c0010b4a24d2005c00100161e8c002400b8002001c0058923144e001439a896b063a00446ad8703003a35dc20f8a1302ea2312008c0910009002e00080d9000a001c010800b0122356a005c00110221e3c06c80070e6a21ec3428948800b000400387350022004c00280010e0a0c346b240058002005c00980070e6a0364186800b11f2004401580050f1635942f3800d0e1209d400a8d10802f000400980070e6a03641868011021e1a544a482b51d12359477f83768017000400887cd000e1cd4009800b00021e3418781570d26131c17182e716523eac1a383330e9604343be8e6705f21abc144865d2239004e00080070e6a00443e6800b124624cc4b5810b002639a47b68e851386197419984d71e15004e000800712661182008c0010016004c0088333090213140008923000e1cd4186888310f500460008923000e1cd476c810f07e6000476c810f1246001c39a80111ab642dc1b2830d065221ea009c001000e002c39a80d90992021c4b58fff144e005c6d18013066600446ad40178002036400387350016021c3bc896a8027000406c8a651189002e0008cde800f00040038017118a0004003800b04e6356a005c001000e005c4918091126625ac0059013144e28e4000800b2026001c00b8091126625ac0098a1e801700040038017012224cc4b58a1f00163c9c009c001144e248c015828b21121004240848506660a04007400b8002001c00b8923012200cc3824007804602440008023000e0364462800b1ab600640098a27014e009450985d51f52007a012c00101b2289c42992a112d602b40a7831f1bf1008e000800701b224cc4b58a1f0032002c1458a2680330004009800701b210040118a1f118a102c20880191425008e009800701b202440008d5b080223140d8841300330ebc7e5800e8027000400c800701b2004c00fce4512d5004e000800701b2002c009401d800203646e480448033000400380d9001624cc4b580138ba61da4513400b800200cc003c0011246006447c8007003a02446ad8949062e1394015887b02ea24d434892611dde00344a387850d3a1354196832708ae0b841a38baf001620a40138013076e1b54260400b8002248c348800d1ab60c5c0ba89350352021408481a3059619cc14482df03724d7c10e800b2466165a00ec001124623e4003802b00ba46944a3839f1ab500660008e4501b200644a485e7155602b40608935003a251c382830b1a3e00546ad401d8002391406c801912922aac34e8d4f04920c54688401980023ae406c8e4500321bb44a08827034a20f41a3401980024b6475c834f05ea00640ae86a7104e1c2403e82f30be21a244118efb0b1e094c1fe84291141005e06c826f10f5001e000816f0626064462940038002001c49180010006001c5128001002e356c0008019000e231400dc69302aa2aba00bc091000b000400389328007000400186ab002e24ca001c6ef08ba00142a880030db5004637686971dce00442f4401980021cd400380010066248a003c001002e03640078007128212142f3884f0f8e1e3c08c80190e6a4b647c18253049209bc4d391448033131c1868882800f036400387731269001e0008e450e6a03640488d5b10f609ec0158019061a359468884ff09f61ecc08e8ff105ee001c8ee81851abd006606c887b001e101c1868d5c802f000406c80170056251c0208940802f000406c800f002e1cd44a3815d200a00042768f151ab631ac3dd87a1081e057435184e9126a0da426d801909820eb41f292d307cd0066000846f08da061c3418f32802f03644a38001001e3c546ad8c6b0f8e1e3c9a5400f8002105a006c0010269002e1b987be80130c443a140078002043c14a8e88800700040cd819f00050006003800d05260cd401d80090dfa1bc400091ed0602141434e905d20ee028400580290d7a00bc007801700a6112c3228ead020a0f0c05f83bf1a7d005e0078007177e166411d8c98801f0034004800b0d7a001c01d86fd00020c0482e80a10d3a47b419a82931e3e06b401c85ed001a002437e86f1066a0004003803b20ba0c040508f911e3e002c017869d20ee0a4c0148ef70d7a4a4c029828d131a34246408b3e8017003400486fd0002001c01d905d0602028434e90770de20cd414986d921ae1ab47c884e3001500261748007001a0cd401d82930012000438083010d463fbc18280a1001e3e440558f1f035a3edc16582dd0832012c27186eb01ee060c33e833f04aa18042df9359002e0ffc458401787963aa47038825026e0efc447894b0c4223ea007c00d0102001c01d8001066a) (ReplayFast.packedGroup 0 0x10012001400186f31ab600343e6800b1246)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30780 : (runProg 6 (evenMask 217) (s30780,get4 s30780 0) p30780).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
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
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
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
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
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
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h22 h27 h30 h60 h64 h72 h76 h78 h87 h91 h94 h95 h102 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s30780 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3878,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1024,Z5754,Z1024,Z1024⟩,⟨Z2049,Z7232,Z2049,Z2049⟩,(R u87 Z2833 87)⟩,⟨⟨(R u76 Z176 76),(R Z4771 u72 72),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u87 Z1234 87),Z6094,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u43 Z2243 43),(R Z7426 u95 95),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z2997⟩,⟨⟨(R Z485 u12 12),(R Z5083 u78 78),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R (R Z1513 u94 94) u95 95),(R Z6688 u64 64),(R (R Z1513 u94 94) u95 95),(R (R Z1513 u94 94) u95 95)⟩,⟨Z2482,(R (R Z7634 u30 30) u94 94),Z2482,Z2482⟩,(R Z3311 u124 124)⟩,⟨⟨(R Z773 u95 95),(R (R Z5310 u60 60) u124 124),(R Z773 u95 95),(R Z773 u95 95)⟩,⟨Z1853,(R Z6926 u16 16),Z1853,Z1853⟩,⟨Z2651,(R (R Z7792 u30 30) u94 94),Z2651,Z2651⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4040 u60 60) u72 72) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1041,Z5782,Z1041,Z1041⟩,⟨(R u102 Z2078 102),(R Z7295 u16 16),(R u102 Z2078 102),(R u102 Z2078 102)⟩,Z2867⟩,⟨⟨(R u65 Z237 65),(R Z4798 u72 72),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1309,Z6304,Z1309,Z1309⟩,⟨(R u45 Z2310 45),(R (R Z7457 u30 30) u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u76 Z592 76),(R Z5148 u78 78),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R Z1596 u23 23),Z6779,(R Z1596 u23 23),(R Z1596 u23 23)⟩,⟨(R u113 Z2513 113),(R Z7662 u95 95),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3359⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5387 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1884,Z6971,Z1884,Z1884⟩,(R Z2680 u124 124),Z3680⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4538,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u22 Z1114 22),(R (R Z5847 u60 60) u124 124),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2178,(R Z7338 u16 16),Z2178,Z2178⟩,Z2885⟩,⟨⟨(R u87 Z346 87),(R Z4863 u72 72),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1343,Z6456,Z1343,Z1343⟩,⟨(R u109 Z2328 109),Z7508,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3198⟩,⟨⟨(R u76 Z612 76),(R (R (R Z5184 u60 60) u78 78) u124 124),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R Z1676 u95 95),Z6822,(R Z1676 u95 95),(R Z1676 u95 95)⟩,⟨(R u49 Z2529 49),(R Z7696 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3454⟩,⟨⟨Z972,Z5612,Z972,Z972⟩,⟨(R u102 Z1979 102),(R (R Z7002 u30 30) u94 94),(R u102 Z1979 102),(R u102 Z1979 102)⟩,(R Z2755 u38 38),Z3761⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4722 u60 60) u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R u87 Z1198 87) u95 95),Z5871,(R (R u87 Z1198 87) u95 95),(R (R u87 Z1198 87) u95 95)⟩,⟨(R u107 Z2226 107),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z2956⟩,⟨⟨(R Z379 u16 16),(R (R (R Z4898 u60 60) u72 72) u124 124),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1413,(R (R (R Z6570 u30 30) u94 94) u95 95),Z1413,Z1413⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7574,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3248⟩,⟨⟨(R u109 Z664 109),(R (R Z5265 u60 60) u124 124),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u102 Z1775 102),(R Z6877 u64 64),(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R u49 Z2579 49),(R (R (R Z7772 u30 30) u94 94) u95 95),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3501⟩,⟨⟨Z1002,(R (R Z5651 u60 60) u124 124),Z1002,Z1002⟩,⟨Z1996,(R (R Z7139 u30 30) u94 94),Z1996,Z1996⟩,(R Z2812 u23 23),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3882,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1028,(R (R Z5758 u60 60) u124 124),Z1028,Z1028⟩,⟨Z2057,(R (R Z7239 u30 30) u94 94),Z2057,Z2057⟩,Z2843⟩,⟨⟨Z183,(R Z4780 u72 72),Z183,Z183⟩,⟨Z1254,(R (R Z6198 u30 30) u94 94),Z1254,Z1254⟩,⟨(R u107 Z2270 107),Z7431,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u76 Z499 76),(R Z5087 u78 78),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R Z1517 u94 94),(R (R Z6722 u30 30) u94 94),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u49 Z2490 49),(R Z7644 u95 95),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z3316 u124 124)⟩,⟨⟨(R u76 Z809 76),Z5342,(R u76 Z809 76),(R u76 Z809 76)⟩,⟨Z1866,Z6933,Z1866,Z1866⟩,⟨Z2660,(R Z7797 u95 95),Z2660,Z2660⟩,Z3616⟩⟩,⟨⟨⟨Z35,(R (R (R Z4180 u60 60) u78 78) u124 124),Z35,Z35⟩,⟨(R u87 Z1083 87),Z5798,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u102 Z2087 102),(R Z7303 u16 16),(R u102 Z2087 102),(R u102 Z2087 102)⟩,Z2871⟩,⟨⟨(R Z269 u38 38),(R Z4834 u72 72),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1316,Z6332,Z1316,Z1316⟩,⟨(R u109 Z2315 109),(R Z7463 u95 95),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3153⟩,⟨⟨(R u76 Z597 76),(R (R (R Z5162 u60 60) u78 78) u124 124),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z6788,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2517 113),Z7668,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3382⟩,⟨⟨Z923,(R (R Z5409 u60 60) u124 124),Z923,Z923⟩,⟨Z1888,Z6976,Z1888,Z1888⟩,(R u113 Z2708 113),Z3691⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4580 u60 60) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u87 Z1177 87),Z5852,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2203,(R (R Z7345 u16 16) u95 95),Z2203,Z2203⟩,Z2890⟩,⟨⟨Z357,(R Z4867 u72 72),Z357,Z357⟩,⟨Z1353,Z6468,Z1353,Z1353⟩,⟨(R u45 Z2333 45),Z7526,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R Z3208 u94 94)⟩,⟨⟨(R u76 Z616 76),(R (R (R Z5191 u60 60) u78 78) u124 124),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z6839 u30 30) u94 94),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2549 113),(R (R (R Z7704 u30 30) u64 64) u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3460⟩,⟨⟨Z990,(R (R Z5622 u60 60) u124 124),Z990,Z990⟩,⟨(R u102 Z1984 102),(R (R Z7006 u30 30) u94 94),(R u102 Z1984 102),(R u102 Z1984 102)⟩,Z2771,Z3765⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4751 u72 72) u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u22 Z1212 22),Z5976,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨(R u107 Z2230 107),(R (R Z7391 u16 16) u64 64),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R Z2972 u60 60)⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4902 u60 60) u72 72) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1424,(R (R Z6580 u30 30) u94 94),Z1424,Z1424⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7588 u30 30) u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R Z3262 u95 95)⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z5273,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u43 Z1789 43),Z6902,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2604 113),(R (R Z7777 u30 30) u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3531⟩,⟨⟨Z1006,Z5723,Z1006,Z1006⟩,⟨Z2020,(R Z7182 u16 16),Z2020,Z2020⟩,Z2818,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3886,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1032,Z5770,Z1032,Z1032⟩,⟨Z2067,(R (R (R Z7257 u30 30) u94 94) u95 95),Z2067,Z2067⟩,Z2850⟩,⟨⟨(R u1 Z200 1),(R Z4788 u72 72),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1290,(R Z6244 u16 16),Z1290,Z1290⟩,⟨(R u107 (R u76 Z2277 76) 107),(R Z7443 u64 64),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,(R u45 Z3108 45)⟩,⟨⟨(R Z510 u78 78),(R (R (R Z5124 u60 60) u78 78) u124 124),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1576,(R (R Z6755 u30 30) u94 94),Z1576,Z1576⟩,⟨(R u49 Z2505 49),(R (R (R Z7652 u30 30) u94 94) u95 95),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3322⟩,⟨⟨(R (R Z827 u72 72) u78 78),Z5351,(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1873,Z6942,Z1873,Z1873⟩,⟨Z2667,(R Z7808 u95 95),Z2667,Z2667⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4243 u60 60) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u22 Z1098 22),(R (R Z5811 u60 60) u124 124),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R Z7311 u16 16) u30 30) u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2877⟩,⟨⟨(R Z323 u23 23),(R Z4849 u72 72),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1323,Z6364,Z1323,Z1323⟩,⟨(R u109 Z2320 109),(R Z7487 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u76 Z604 76),(R Z5173 u78 78),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1668,Z6796,Z1668,Z1668⟩,⟨(R u113 Z2521 113),Z7675,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3392⟩,⟨⟨(R Z931 u86 86),Z5414,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R u109 (R u102 Z1924 102) 109),(R Z6981 u64 64),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,(R u113 Z2718 113),Z3710⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4664 u60 60) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z1184 87),(R (R Z5861 u60 60) u124 124),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u43 Z2212 43),(R Z7357 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u113 Z2921 113)⟩,⟨⟨Z365,(R Z4884 u72 72),Z365,Z365⟩,⟨(R Z1358 u94 94),Z6476,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u109 Z2356 109),(R (R Z7533 u30 30) u94 94),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u45 Z625 45),(R (R Z5205 u60 60) u124 124),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1755,(R (R Z6850 u30 30) u94 94),Z1755,Z1755⟩,⟨(R u113 Z2553 113),(R (R Z7736 u30 30) u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3465⟩,⟨⟨Z994,Z5637,Z994,Z994⟩,⟨(R u102 Z1988 102),(R (R (R Z7059 u16 16) u30 30) u94 94),(R u102 Z1988 102),(R u102 Z1988 102)⟩,(R Z2782 u86 86),Z3793⟩⟩,⟨⟨⟨Z160,(R (R Z4758 u72 72) u78 78),Z160,Z160⟩,⟨(R u22 Z1216 22),(R (R Z5994 u30 30) u94 94),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R u107 Z2235 107),Z7406,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z2989⟩,⟨⟨Z455,(R Z5064 u78 78),Z455,Z455⟩,⟨(R u76 Z1456 76),(R (R Z6588 u30 30) u94 94),(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R Z2457 u16 16),(R (R Z7598 u30 30) u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3294⟩,⟨⟨(R Z746 u16 16),Z5293,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u107 Z1819 107),(R (R Z6908 u30 30) u94 94),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2614 113),(R (R Z7783 u30 30) u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3566⟩,⟨⟨Z1016,(R (R Z5744 u60 60) u124 124),Z1016,Z1016⟩,⟨Z2032,(R Z7201 u64 64),Z2032,Z2032⟩,(R u87 Z2822 87),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4022 u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1037,Z5774,Z1037,Z1037⟩,⟨(R Z2072 u38 38),(R Z7277 u64 64),(R Z2072 u38 38),(R Z2072 u38 38)⟩,Z2859⟩,⟨⟨(R u65 Z226 65),(R Z4794 u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1304 u91 91),(R (R (R Z6260 u16 16) u30 30) u94 94),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u45 Z2306 45),(R (R (R Z7453 u30 30) u94 94) u95 95),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(R Z5142 u78 78),(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨(R u27 Z1584 27),(R (R (R Z6770 u16 16) u30 30) u94 94),(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨(R u113 Z2509 113),(R (R Z7656 u30 30) u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3351⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5379 u60 60) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1879,Z6959,Z1879,Z1879⟩,⟨(R Z2676 u124 124),Z7834,(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4458 u60 60) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u22 Z1105 22),Z5839,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7320 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2881⟩,⟨⟨(R u87 Z340 87),(R (R (R Z4856 u60 60) u72 72) u124 124),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1336,(R (R Z6416 u30 30) u94 94),Z1336,Z1336⟩,⟨(R u109 Z2324 109),(R (R Z7503 u30 30) u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3186⟩,⟨⟨(R u76 Z608 76),(R Z5177 u78 78),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R (R Z1672 u94 94) u95 95),(R (R Z6809 u30 30) u94 94),(R (R Z1672 u94 94) u95 95),(R (R Z1672 u94 94) u95 95)⟩,⟨(R u49 Z2525 49),Z7682,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3413⟩,⟨⟨Z936,Z5601,Z936,Z936⟩,⟨(R u102 Z1972 102),(R (R Z6992 u30 30) u94 94),(R u102 Z1972 102),(R u102 Z1972 102)⟩,(R u113 Z2726 113),Z3756⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4700 u60 60) u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z1193 87),(R (R Z5867 u60 60) u124 124),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u43 Z2222 43),(R (R (R Z7365 u16 16) u30 30) u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u113 Z2937 113)⟩,⟨⟨(R Z374 u16 16),(R Z4894 u72 72),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u27 Z1365 27),(R (R Z6498 u30 30) u94 94),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u109 Z2361 109),(R (R Z7537 u30 30) u94 94),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3237⟩,⟨⟨(R u109 Z657 109),(R (R Z5244 u60 60) u124 124),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u102 Z1770 102),(R Z6856 u95 95),(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R u113 Z2557 113),(R Z7762 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3495⟩,⟨⟨Z998,Z5645,Z998,Z998⟩,⟨(R u102 Z1992 102),(R (R Z7098 u30 30) u94 94),(R u102 Z1992 102),(R u102 Z1992 102)⟩,Z2804,Z3800⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4764 u72 72) u78 78),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1220,Z6054,Z1220,Z1220⟩,⟨(R u107 Z2239 107),Z7418,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z2993 u124 124)⟩,⟨⟨Z478,(R (R (R Z5070 u60 60) u78 78) u124 124),Z478,Z478⟩,⟨(R Z1489 u30 30),(R (R Z6596 u30 30) u94 94),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨Z2477,(R (R Z7602 u30 30) u94 94),Z2477,Z2477⟩,Z3304⟩,⟨⟨Z750,Z5305,Z750,Z750⟩,⟨Z1837,(R Z6919 u16 16),Z1837,Z1837⟩,⟨Z2628,(R (R Z7787 u30 30) u94 94),Z2628,Z2628⟩,Z3578⟩,⟨⟨Z1020,Z5748,Z1020,Z1020⟩,⟨Z2044,Z7225,Z2044,Z2044⟩,(R u87 Z2829 87),Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3879,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1025,Z5755,Z1025,Z1025⟩,⟨Z2054,Z7234,Z2054,Z2054⟩,Z2834⟩,⟨⟨Z177,(R Z4773 u72 72),Z177,Z177⟩,⟨(R u87 Z1236 87),(R Z6108 u16 16),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u43 Z2244 43),Z7427,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R Z2998 u124 124)⟩,⟨⟨(R u76 Z488 76),(R Z5084 u78 78),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R (R Z1514 u94 94) u95 95),Z6713,(R (R Z1514 u94 94) u95 95),(R (R Z1514 u94 94) u95 95)⟩,⟨Z2483,Z7640,Z2483,Z2483⟩,(R Z3312 u124 124)⟩,⟨⟨(R Z774 u95 95),(R (R Z5311 u60 60) u124 124),(R Z774 u95 95),(R Z774 u95 95)⟩,⟨Z1856,(R Z6928 u16 16),Z1856,Z1856⟩,⟨(R Z2652 u60 60),(R (R (R Z7793 u30 30) u64 64) u94 94),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4046 u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1042,(R (R Z5783 u60 60) u124 124),Z1042,Z1042⟩,⟨Z2081,(R Z7297 u16 16),Z2081,Z2081⟩,Z2868⟩,⟨⟨(R u65 Z239 65),(R Z4827 u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1310,Z6312,Z1310,Z1310⟩,⟨(R u45 Z2311 45),(R (R Z7458 u30 30) u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u76 Z593 76),(R (R (R Z5154 u60 60) u78 78) u124 124),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1625,Z6781,Z1625,Z1625⟩,⟨(R u113 Z2514 113),(R Z7663 u95 95),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3372⟩,⟨⟨Z883,Z5398,Z883,Z883⟩,⟨Z1885,(R (R Z6973 u30 30) u94 94),Z1885,Z1885⟩,(R u49 Z2682 49),Z3684⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4542 u60 60) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u22 Z1119 22) u30 30),Z5849,(R (R u22 Z1119 22) u30 30),(R (R u22 Z1119 22) u30 30)⟩,⟨Z2200,(R Z7339 u16 16),Z2200,Z2200⟩,Z2886⟩,⟨⟨(R Z348 u72 72),(R Z4864 u72 72),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1347,(R (R Z6458 u30 30) u94 94),Z1347,Z1347⟩,⟨Z2329,Z7509,Z2329,Z2329⟩,Z3205⟩,⟨⟨(R u76 Z613 76),(R Z5186 u78 78),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R Z1677 u94 94),Z6824,(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R u49 Z2530 49),(R (R (R Z7697 u30 30) u94 94) u95 95),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3455⟩,⟨⟨(R u87 Z981 87),(R (R Z5614 u60 60) u124 124),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u102 Z1981 102),(R (R Z7003 u30 30) u94 94),(R u102 Z1981 102),(R u102 Z1981 102)⟩,Z2762,Z3762⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4724 u60 60) u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R u87 Z1199 87) u95 95),(R (R Z5872 u60 60) u124 124),(R (R u87 Z1199 87) u95 95),(R (R u87 Z1199 87) u95 95)⟩,⟨(R u107 Z2227 107),(R (R Z7371 u16 16) u95 95),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z2963⟩,⟨⟨Z406,(R Z4899 u72 72),Z406,Z406⟩,⟨(R u27 Z1414 27),(R (R (R Z6572 u30 30) u94 94) u95 95),(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7578,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3258⟩,⟨⟨(R Z665 u78 78),Z5266,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u102 Z1776 102),Z6889,(R u102 Z1776 102),(R u102 Z1776 102)⟩,⟨(R u49 Z2588 49),(R (R (R Z7774 u30 30) u94 94) u95 95),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3505⟩,⟨⟨Z1003,(R (R Z5714 u60 60) u124 124),Z1003,Z1003⟩,⟨Z2006,(R (R Z7141 u30 30) u94 94),Z2006,Z2006⟩,Z2815,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3883,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1029,Z5759,Z1029,Z1029⟩,⟨Z2058,(R Z7247 u64 64),Z2058,Z2058⟩,Z2844⟩,⟨⟨(R u76 Z187 76),(R (R (R Z4781 u60 60) u72 72) u124 124),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u27 Z1255 27),(R (R Z6200 u30 30) u94 94),(R u27 Z1255 27),(R u27 Z1255 27)⟩,⟨(R u107 (R u76 Z2272 76) 107),Z7434,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u76 Z500 76),(R Z5116 u78 78),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R Z1518 u95 95),Z6726,(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨(R u49 Z2491 49),Z7647,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3317⟩,⟨⟨(R u76 Z810 76),Z5348,(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1867,Z6934,Z1867,Z1867⟩,⟨Z2661,(R Z7798 u95 95),Z2661,Z2661⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4236,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u87 Z1084 87),(R (R Z5799 u60 60) u124 124),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨(R u102 Z2089 102),(R (R Z7306 u16 16) u64 64),(R u102 Z2089 102),(R u102 Z2089 102)⟩,Z2872⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),(R (R (R Z4835 u60 60) u72 72) u124 124),(R (R (R Z294 u72 72) u78 78) u86 86),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨Z1317,(R Z6348 u64 64),Z1317,Z1317⟩,⟨(R u109 Z2316 109),(R Z7473 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3158⟩,⟨⟨(R u76 Z599 76),(R Z5163 u78 78),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z6790,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2518 113),Z7669,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3384⟩,⟨⟨Z924,Z5410,Z924,Z924⟩,⟨Z1889,Z6977,Z1889,Z1889⟩,(R u113 Z2712 113),Z3694⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4586,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u87 Z1178 87),(R (R Z5854 u60 60) u124 124),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2204,(R Z7347 u16 16),Z2204,Z2204⟩,Z2891⟩,⟨⟨Z359,(R Z4871 u72 72),Z359,Z359⟩,⟨(R Z1354 u94 94),Z6470,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u45 Z2335 45),(R Z7530 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3209 u94 94)⟩,⟨⟨(R u76 Z617 76),Z5195,(R u76 Z617 76),(R u76 Z617 76)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6843,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2550 113),(R Z7706 u95 95),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3462⟩,⟨⟨Z991,Z5633,Z991,Z991⟩,⟨(R u102 Z1985 102),(R (R Z7007 u30 30) u94 94),(R u102 Z1985 102),(R u102 Z1985 102)⟩,(R u102 Z2772 102),Z3767⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4752 u72 72) u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u22 Z1213 22),Z5982,(R u22 Z1213 22),(R u22 Z1213 22)⟩,⟨(R u107 Z2232 107),Z7399,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z2978⟩,⟨⟨(R u65 Z443 65),(R Z5060 u78 78),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1450,(R (R Z6582 u30 30) u94 94),Z1450,Z1450⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7592,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R Z3263 u95 95)⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z5274 u60 60) u124 124),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u43 Z1802 43),Z6905,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2605 113),(R (R Z7778 u30 30) u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3545⟩,⟨⟨Z1007,(R (R Z5735 u60 60) u124 124),Z1007,Z1007⟩,⟨Z2021,(R Z7186 u16 16),Z2021,Z2021⟩,Z2819,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3998 u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1033,(R (R Z5771 u60 60) u124 124),Z1033,Z1033⟩,⟨Z2068,(R (R Z7261 u30 30) u94 94),Z2068,Z2068⟩,Z2852⟩,⟨⟨(R u1 Z206 1),(R Z4789 u72 72),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1299,(R Z6248 u16 16),Z1299,Z1299⟩,⟨(R u45 Z2299 45),(R (R Z7444 u30 30) u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R Z5125 u78 78),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u27 Z1578 27),(R Z6763 u64 64),(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u113 Z2506 113),(R (R Z7653 u30 30) u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3324⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5370 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1875,Z6947,Z1875,Z1875⟩,⟨Z2670,(R Z7809 u95 95),Z2670,Z2670⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4244 u60 60) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u22 Z1099 22),Z5813,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7314 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2878⟩,⟨⟨(R Z324 u23 23),(R Z4852 u72 72),(R Z324 u23 23),(R Z324 u23 23)⟩,⟨Z1327,(R (R Z6366 u30 30) u94 94),Z1327,Z1327⟩,⟨(R u109 Z2321 109),(R Z7488 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3183 u30 30)⟩,⟨⟨(R u76 Z605 76),(R Z5174 u78 78),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1669,(R (R Z6797 u30 30) u94 94),Z1669,Z1669⟩,⟨Z2522,Z7676,Z2522,Z2522⟩,Z3393⟩,⟨⟨(R Z932 u86 86),(R (R Z5415 u60 60) u124 124),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u109 (R u102 Z1925 102) 109),Z6982,(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,(R u113 Z2719 113),Z3713⟩⟩,⟨⟨⟨Z87,(R (R Z4682 u60 60) u124 124),Z87,Z87⟩,⟨(R u87 Z1186 87),Z5862,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u43 Z2213 43),(R (R (R (R Z7362 u16 16) u30 30) u94 94) u95 95),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u113 Z2924 113)⟩,⟨⟨Z366,(R Z4885 u72 72),Z366,Z366⟩,⟨(R Z1359 u94 94),Z6486,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R Z7534 u30 30) u94 94),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u45 Z627 45),Z5240,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R Z1756 u38 38),(R (R Z6851 u30 30) u94 94),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u113 Z2554 113),(R (R Z7737 u30 30) u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3467⟩,⟨⟨Z995,(R (R Z5640 u60 60) u124 124),Z995,Z995⟩,⟨(R u102 Z1989 102),(R (R Z7060 u16 16) u95 95),(R u102 Z1989 102),(R u102 Z1989 102)⟩,Z2787,Z3794⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4759 u72 72) u78 78),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u22 Z1217 22),Z6012,(R u22 Z1217 22),(R u22 Z1217 22)⟩,⟨(R u107 Z2236 107),(R Z7410 u64 64),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z2990⟩,⟨⟨Z459,(R Z5067 u78 78),Z459,Z459⟩,⟨(R (R Z1461 u91 91) u124 124),(R (R Z6590 u30 30) u94 94),(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7599 u30 30) u94 94),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3298⟩,⟨⟨(R Z747 u16 16),(R (R Z5295 u60 60) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u107 Z1827 107),Z6910,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2616 113),(R (R Z7784 u30 30) u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3570⟩,⟨⟨Z1017,Z5745,Z1017,Z1017⟩,⟨Z2034,Z7216,Z2034,Z2034⟩,(R u87 Z2823 87),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4032 u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1038,(R (R Z5776 u60 60) u124 124),Z1038,Z1038⟩,⟨(R Z2075 u38 38),(R Z7292 u64 64),(R Z2075 u38 38),(R Z2075 u38 38)⟩,(R Z2864 u64 64)⟩,⟨⟨(R u65 Z227 65),(R Z4795 u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1305,(R Z6276 u16 16),Z1305,Z1305⟩,⟨(R u45 Z2307 45),(R (R Z7454 u30 30) u94 94),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R Z5143 u78 78),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R u27 Z1585 27),(R Z6773 u16 16),(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨(R u113 Z2510 113),(R (R Z7657 u30 30) u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3352⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5383,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1880,Z6961,Z1880,Z1880⟩,⟨Z2677,Z7837,Z2677,Z2677⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4460 u60 60) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u22 Z1107 22),(R (R Z5840 u60 60) u124 124),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z2155,(R (R (R Z7323 u16 16) u30 30) u94 94),Z2155,Z2155⟩,Z2882⟩,⟨⟨(R u87 Z342 87),(R Z4858 u72 72),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1337,(R Z6448 u64 64),Z1337,Z1337⟩,⟨(R u109 Z2325 109),Z7505,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3189⟩,⟨⟨(R u76 Z609 76),(R Z5179 u78 78),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R (R Z1673 u94 94) u95 95),Z6819,(R (R Z1673 u94 94) u95 95),(R (R Z1673 u94 94) u95 95)⟩,⟨(R u49 Z2526 49),Z7683,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3417⟩,⟨⟨(R Z959 u23 23),(R (R Z5605 u60 60) u124 124),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u102 Z1973 102),Z6996,(R u102 Z1973 102),(R u102 Z1973 102)⟩,Z2731,Z3758⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4710 u60 60) u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R u87 Z1195 87) u95 95),Z5868,(R (R u87 Z1195 87) u95 95),(R (R u87 Z1195 87) u95 95)⟩,⟨(R u43 Z2223 43),(R (R (R Z7366 u16 16) u30 30) u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z2942⟩,⟨⟨(R Z375 u16 16),(R (R (R Z4895 u60 60) u72 72) u124 124),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u27 Z1371 27),(R (R Z6534 u30 30) u94 94),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u109 (R u102 Z2363 102) 109),(R (R (R Z7538 u30 30) u64 64) u94 94),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,Z3238⟩,⟨⟨(R u109 Z659 109),Z5258,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1771,(R Z6857 u95 95),Z1771,Z1771⟩,⟨(R u113 Z2558 113),(R Z7768 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3496⟩,⟨⟨Z999,Z5646,Z999,Z999⟩,⟨(R u102 Z1993 102),(R (R Z7109 u30 30) u94 94),(R u102 Z1993 102),(R u102 Z1993 102)⟩,(R Z2809 u23 23),Z3811⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R (R (R Z4765 u60 60) u72 72) u78 78) u124 124),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1221,(R (R Z6066 u30 30) u94 94),Z1221,Z1221⟩,⟨(R u107 Z2240 107),Z7419,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R Z2994 u124 124)⟩,⟨⟨(R Z480 u12 12),(R Z5075 u78 78),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R Z1490 u30 30),(R (R (R Z6598 u30 30) u64 64) u94 94),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨Z2478,(R (R Z7603 u30 30) u94 94),Z2478,Z2478⟩,Z3305⟩,⟨⟨Z752,Z5306,Z752,Z752⟩,⟨Z1849,(R Z6920 u16 16),Z1849,Z1849⟩,⟨Z2647,(R (R Z7788 u30 30) u94 94),Z2647,Z2647⟩,Z3589⟩,⟨⟨Z1021,(R (R Z5750 u60 60) u124 124),Z1021,Z1021⟩,⟨Z2046,Z7227,Z2046,Z2046⟩,Z2830,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3880,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1026,Z5756,Z1026,Z1026⟩,⟨Z2055,Z7236,Z2055,Z2055⟩,Z2840⟩,⟨⟨(R u76 Z181 76),(R Z4774 u72 72),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1245,(R (R Z6134 u30 30) u94 94),Z1245,Z1245⟩,⟨(R u43 Z2247 43),Z7429,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z2999⟩,⟨⟨(R u76 Z489 76),(R (R (R Z5085 u60 60) u78 78) u124 124),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R (R Z1515 u94 94) u95 95),Z6717,(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,⟨Z2484,Z7641,Z2484,Z2484⟩,(R Z3313 u124 124)⟩,⟨⟨(R Z775 u95 95),Z5312,(R Z775 u95 95),(R Z775 u95 95)⟩,⟨Z1859,(R Z6930 u16 16),Z1859,Z1859⟩,⟨(R Z2653 u60 60),(R (R (R Z7795 u30 30) u64 64) u94 94),(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4172 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1068 u23 23),(R (R Z5786 u60 60) u124 124),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z2083,(R (R (R Z7298 u16 16) u30 30) u94 94),Z2083,Z2083⟩,Z2869⟩,⟨⟨Z247,(R Z4828 u72 72),Z247,Z247⟩,⟨Z1311,(R (R Z6314 u30 30) u94 94),Z1311,Z1311⟩,⟨(R u109 Z2313 109),(R (R Z7459 u30 30) u94 94),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u76 Z594 76),(R Z5156 u78 78),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1630,(R (R Z6784 u30 30) u94 94),Z1630,Z1630⟩,⟨(R u113 Z2515 113),(R Z7664 u95 95),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3373⟩,⟨⟨(R u22 Z894 22),Z5399,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1886,(R Z6974 u95 95),Z1886,Z1886⟩,(R u49 Z2688 49),Z3688⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4544 u60 60) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u22 Z1121 22) u30 30),(R (R Z5850 u60 60) u124 124),(R (R u22 Z1121 22) u30 30),(R (R u22 Z1121 22) u30 30)⟩,⟨Z2201,(R (R Z7342 u16 16) u64 64),Z2201,Z2201⟩,Z2888⟩,⟨⟨Z354,(R (R (R Z4865 u60 60) u72 72) u124 124),Z354,Z354⟩,⟨Z1348,(R (R Z6460 u30 30) u94 94),Z1348,Z1348⟩,⟨(R u45 Z2330 45),(R Z7511 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3206 u94 94)⟩,⟨⟨(R u76 Z614 76),(R (R (R Z5187 u60 60) u78 78) u124 124),(R u76 Z614 76),(R u76 Z614 76)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6826,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2531 49),(R (R Z7701 u30 30) u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3456⟩,⟨⟨(R Z986 u91 91),Z5618,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u102 Z1982 102),(R (R Z7004 u30 30) u94 94),(R u102 Z1982 102),(R u102 Z1982 102)⟩,(R u102 Z2763 102),Z3763⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4726 u60 60) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u87 Z1200 87) u95 95),(R Z5968 u16 16),(R (R u87 Z1200 87) u95 95),(R (R u87 Z1200 87) u95 95)⟩,⟨(R u107 Z2228 107),(R Z7383 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2965⟩,⟨⟨(R u1 Z414 1),(R Z4900 u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u27 Z1415 27),(R (R Z6574 u30 30) u94 94),(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7579 u30 30) u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R Z3260 u95 95)⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z5267,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1777,(R (R Z6892 u30 30) u94 94),Z1777,Z1777⟩,⟨(R u113 Z2602 113),(R (R (R (R Z7775 u30 30) u64 64) u94 94) u95 95),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3506⟩,⟨⟨Z1004,Z5716,Z1004,Z1004⟩,⟨Z2017,(R (R (R Z7144 u30 30) u64 64) u94 94),Z2017,Z2017⟩,Z2816,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3884,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1030,Z5768,Z1030,Z1030⟩,⟨Z2059,(R (R Z7248 u30 30) u94 94),Z2059,Z2059⟩,Z2846⟩,⟨⟨(R Z190 u72 72),(R Z4783 u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1286,(R Z6236 u16 16),Z1286,Z1286⟩,⟨(R u107 Z2273 107),(R (R Z7435 u30 30) u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R (R Z3047 u91 91) u124 124)⟩,⟨⟨(R u76 Z501 76),(R Z5117 u78 78),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u27 Z1573 27),Z6736,(R u27 Z1573 27),(R u27 Z1573 27)⟩,⟨(R u49 Z2495 49),Z7649,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3319⟩,⟨⟨Z813,(R (R Z5349 u60 60) u124 124),Z813,Z813⟩,⟨Z1869,(R (R Z6937 u30 30) u94 94),Z1869,Z1869⟩,⟨Z2664,(R Z7803 u95 95),Z2664,Z2664⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4241 u60 60) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1093 u86 86),(R (R Z5804 u60 60) u124 124),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z2092,(R Z7308 u16 16),Z2092,Z2092⟩,Z2874⟩,⟨⟨Z300,(R Z4836 u72 72),Z300,Z300⟩,⟨Z1321,Z6354,Z1321,Z1321⟩,⟨(R u109 Z2317 109),(R Z7478 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u76 Z602 76),(R Z5164 u78 78),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z6792 u64 64),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2519 113),Z7673,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3388⟩,⟨⟨Z929,Z5411,Z929,Z929⟩,⟨Z1890,Z6978,Z1890,Z1890⟩,(R u113 Z2713 113),Z3696⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4612 u60 60) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z1180 87),(R (R Z5857 u60 60) u124 124),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2205,(R (R (R Z7353 u16 16) u30 30) u94 94),Z2205,Z2205⟩,Z2893⟩,⟨⟨Z360,(R Z4872 u72 72),Z360,Z360⟩,⟨(R Z1355 u94 94),Z6472,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u45 Z2336 45),(R (R (R Z7531 u30 30) u94 94) u95 95),(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R Z3210 u94 94)⟩,⟨⟨Z618,Z5203,Z618,Z618⟩,⟨Z1731,(R Z6847 u64 64),Z1731,Z1731⟩,⟨(R u113 Z2551 113),(R Z7732 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3463⟩,⟨⟨Z992,(R (R Z5635 u60 60) u124 124),Z992,Z992⟩,⟨(R u102 Z1986 102),(R (R (R Z7008 u30 30) u64 64) u94 94),(R u102 Z1986 102),(R u102 Z1986 102)⟩,(R u102 Z2774 102),Z3773⟩⟩,⟨⟨⟨Z139,(R (R Z4755 u72 72) u78 78),Z139,Z139⟩,⟨(R u22 Z1214 22),Z5984,(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨(R u107 Z2233 107),Z7401,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2979⟩,⟨⟨(R u65 Z446 65),(R Z5062 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u76 Z1451 76),(R (R Z6584 u30 30) u94 94),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨Z2435,Z7595,Z2435,Z2435⟩,Z3292⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z5276,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u107 Z1815 107),Z6906,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2612 113),(R (R (R Z7781 u30 30) u64 64) u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3547⟩,⟨⟨Z1008,Z5736,Z1008,Z1008⟩,⟨Z2022,(R (R Z7193 u30 30) u94 94),Z2022,Z2022⟩,(R u87 Z2820 87),Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4006 u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1034,Z5772,Z1034,Z1034⟩,⟨Z2069,(R (R Z7263 u30 30) u94 94),Z2069,Z2069⟩,Z2853⟩,⟨⟨(R u65 Z221 65),(R Z4790 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1301 u91 91),(R Z6256 u16 16),(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨(R u45 Z2300 45),Z7448,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u43 (R u27 Z532 27) 43),(R Z5126 u78 78),(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨(R u27 Z1579 27),(R Z6764 u16 16),(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u113 Z2507 113),(R (R Z7654 u30 30) u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3325⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5377,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1876,(R (R Z6950 u30 30) u94 94),Z1876,Z1876⟩,⟨Z2673,(R Z7812 u95 95),Z2673,Z2673⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4270,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u22 Z1101 22),(R (R Z5814 u60 60) u124 124),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7315 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2879⟩,⟨⟨(R Z325 u23 23),(R Z4854 u72 72),(R Z325 u23 23),(R Z325 u23 23)⟩,⟨(R Z1330 u30 30),(R Z6400 u64 64),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u109 Z2322 109),(R (R Z7492 u30 30) u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R u76 Z606 76),(R (R (R Z5175 u60 60) u78 78) u124 124),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1670,Z6801,Z1670,Z1670⟩,⟨(R u49 Z2523 49),Z7678,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3395⟩,⟨⟨Z933,(R (R Z5416 u60 60) u124 124),Z933,Z933⟩,⟨(R u109 Z1930 109),(R (R Z6983 u30 30) u94 94),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u113 Z2720 113),Z3715⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4684 u60 60) u124 124),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z1187 87),(R (R Z5863 u60 60) u124 124),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u43 Z2214 43),(R (R (R Z7363 u16 16) u30 30) u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u113 Z2928 113)⟩,⟨⟨Z369,(R (R (R Z4886 u60 60) u72 72) u124 124),Z369,Z369⟩,⟨(R u27 Z1361 27),(R Z6490 u64 64),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u109 Z2358 109),(R (R Z7535 u30 30) u94 94),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u45 Z628 45),Z5242,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u102 Z1768 102),(R (R Z6852 u30 30) u94 94),(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u113 Z2555 113),(R (R Z7739 u30 30) u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3488⟩,⟨⟨Z996,Z5641,Z996,Z996⟩,⟨(R u102 Z1990 102),(R Z7065 u16 16),(R u102 Z1990 102),(R u102 Z1990 102)⟩,Z2795,Z3795⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4761 u72 72) u78 78),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1218,(R Z6028 u64 64),Z1218,Z1218⟩,⟨(R u107 Z2237 107),Z7411,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z2991⟩,⟨⟨Z469,(R Z5068 u78 78),Z469,Z469⟩,⟨Z1466,(R (R Z6592 u30 30) u94 94),Z1466,Z1466⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7600 u30 30) u94 94),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3299⟩,⟨⟨(R Z748 u16 16),(R (R Z5300 u60 60) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u107 Z1828 107),Z6915,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2617 113),(R (R Z7785 u30 30) u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3572⟩,⟨⟨Z1018,Z5746,Z1018,Z1018⟩,⟨Z2035,Z7217,Z2035,Z2035⟩,Z2827,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4034 u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1039,Z5779,Z1039,Z1039⟩,⟨(R u102 Z2076 102),(R Z7293 u16 16),(R u102 Z2076 102),(R u102 Z2076 102)⟩,(R Z2865 u64 64)⟩,⟨⟨(R u65 Z231 65),(R (R (R Z4796 u60 60) u72 72) u124 124),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1306 u91 91),(R (R Z6292 u16 16) u64 64),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u45 Z2308 45),(R (R Z7455 u30 30) u94 94),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u109 Z3141 109)⟩,⟨⟨(R u107 Z551 107),(R (R (R Z5145 u60 60) u78 78) u124 124),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1588,(R Z6774 u16 16),Z1588,Z1588⟩,⟨(R u113 Z2511 113),(R (R Z7658 u30 30) u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3353⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5385,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1881,(R (R Z6962 u30 30) u94 94),Z1881,Z1881⟩,⟨(R Z2678 u124 124),Z7843,(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4466,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u22 Z1108 22),(R (R Z5844 u60 60) u124 124),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z2175,(R (R (R Z7334 u16 16) u30 30) u94 94),Z2175,Z2175⟩,Z2883⟩,⟨⟨(R u87 Z343 87),(R Z4859 u72 72),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1341,Z6450,Z1341,Z1341⟩,⟨(R u109 Z2326 109),Z7506,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3195⟩,⟨⟨(R u76 Z610 76),(R (R (R Z5180 u60 60) u78 78) u124 124),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨(R (R Z1674 u94 94) u95 95),(R (R Z6820 u30 30) u94 94),(R (R Z1674 u94 94) u95 95),(R (R Z1674 u94 94) u95 95)⟩,⟨(R u49 Z2527 49),(R (R Z7688 u30 30) u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3451⟩,⟨⟨(R u87 Z968 87),Z5606,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u102 Z1975 102),Z6999,(R u102 Z1975 102),(R u102 Z1975 102)⟩,Z2734,Z3759⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4712 u60 60) u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R u87 Z1196 87) u95 95),(R (R Z5869 u60 60) u124 124),(R (R u87 Z1196 87) u95 95),(R (R u87 Z1196 87) u95 95)⟩,⟨(R u43 Z2224 43),(R (R (R Z7367 u16 16) u30 30) u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z2946⟩,⟨⟨(R Z377 u16 16),(R Z4896 u72 72),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u27 Z1383 27),Z6552,(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7560 u64 64),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3239⟩,⟨⟨(R u109 Z660 109),Z5262,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1772,(R Z6858 u95 95),Z1772,Z1772⟩,⟨Z2574,(R (R (R Z7770 u30 30) u94 94) u95 95),Z2574,Z2574⟩,Z3498⟩,⟨⟨Z1000,(R (R Z5647 u60 60) u124 124),Z1000,Z1000⟩,⟨(R u102 Z1994 102),Z7112,(R u102 Z1994 102),(R u102 Z1994 102)⟩,(R Z2810 u23 23),Z3818⟩⟩,⟨⟨⟨(R Z167 u12 12),(R (R Z4767 u72 72) u78 78),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R Z1226 u23 23),(R (R Z6068 u30 30) u94 94),(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨(R u107 Z2241 107),Z7424,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R Z2995 u124 124)⟩,⟨⟨(R Z483 u12 12),(R Z5078 u78 78),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1509,(R (R (R Z6600 u30 30) u64 64) u94 94),Z1509,Z1509⟩,⟨Z2480,(R (R (R Z7604 u30 30) u64 64) u94 94),Z2480,Z2480⟩,Z3306⟩,⟨⟨Z755,(R (R Z5307 u60 60) u124 124),Z755,Z755⟩,⟨Z1850,(R (R (R Z6923 u16 16) u30 30) u94 94),Z1850,Z1850⟩,⟨(R Z2649 u60 60),(R (R (R Z7790 u30 30) u64 64) u94 94),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3591⟩,⟨⟨Z1022,(R (R Z5751 u60 60) u124 124),Z1022,Z1022⟩,⟨Z2047,Z7228,Z2047,Z2047⟩,(R u87 Z2831 87),Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3881,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1027,Z5757,Z1027,Z1027⟩,⟨Z2056,(R Z7237 u64 64),Z2056,Z2056⟩,Z2841⟩,⟨⟨(R u76 Z182 76),(R Z4779 u72 72),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R (R Z1253 u72 72) u86 86),Z6186,(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨(R u107 Z2269 107),Z7430,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u43 (R u27 Z3018 27) 43)⟩,⟨⟨Z495,(R Z5086 u78 78),Z495,Z495⟩,⟨(R (R Z1516 u94 94) u95 95),Z6719,(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,⟨Z2485,(R (R Z7643 u30 30) u94 94),Z2485,Z2485⟩,(R Z3315 u124 124)⟩,⟨⟨(R Z776 u95 95),Z5341,(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1862,(R (R Z6931 u16 16) u64 64),Z1862,Z1862⟩,⟨(R Z2654 u60 60),(R (R (R Z7796 u30 30) u64 64) u94 94),(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4178 u60 60) u78 78) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z1082 87),(R (R Z5787 u60 60) u124 124),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u102 Z2086 102),(R Z7302 u16 16),(R u102 Z2086 102),(R u102 Z2086 102)⟩,Z2870⟩,⟨⟨(R u22 Z261 22),(R Z4831 u72 72),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1315,(R (R Z6316 u30 30) u94 94),Z1315,Z1315⟩,⟨(R u109 Z2314 109),(R (R (R Z7460 u30 30) u64 64) u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u76 Z596 76),(R Z5159 u78 78),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R (R Z1646 u16 16) u30 30),(R Z6785 u95 95),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u113 Z2516 113),Z7667,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3375⟩,⟨⟨Z907,(R (R Z5405 u60 60) u124 124),Z907,Z907⟩,⟨Z1887,Z6975,Z1887,Z1887⟩,(R u49 Z2694 49),Z3690⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4578 u60 60) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 Z1175 87),(R (R Z5851 u60 60) u124 124),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2202,(R (R (R Z7344 u16 16) u30 30) u94 94),Z2202,Z2202⟩,Z2889⟩,⟨⟨Z356,(R Z4866 u72 72),Z356,Z356⟩,⟨Z1349,Z6466,Z1349,Z1349⟩,⟨(R u45 Z2332 45),(R (R Z7522 u30 30) u94 94),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3207 u94 94)⟩,⟨⟨(R u76 Z615 76),(R (R (R Z5190 u60 60) u78 78) u124 124),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z6830 u30 30) u94 94),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2532 49),(R (R Z7703 u30 30) u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3458⟩,⟨⟨Z989,Z5620,Z989,Z989⟩,⟨(R u102 Z1983 102),(R (R Z7005 u30 30) u94 94),(R u102 Z1983 102),(R u102 Z1983 102)⟩,(R u102 Z2768 102),Z3764⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4728 u60 60) u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1201,Z5972,Z1201,Z1201⟩,⟨(R u107 Z2229 107),(R Z7385 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R Z2970 u60 60)⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4901 u60 60) u72 72) u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1418 27),(R (R Z6576 u30 30) u94 94),(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7586,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R Z3261 u95 95)⟩,⟨⟨(R Z693 u16 16),Z5268,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1781,Z6895,Z1781,Z1781⟩,⟨(R u113 Z2603 113),(R (R Z7776 u30 30) u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3519⟩,⟨⟨Z1005,(R (R Z5722 u60 60) u124 124),Z1005,Z1005⟩,⟨Z2018,(R (R (R Z7179 u16 16) u30 30) u94 94),Z2018,Z2018⟩,(R u87 Z2817 87),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3885,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1031,Z5769,Z1031,Z1031⟩,⟨Z2066,(R Z7256 u64 64),Z2066,Z2066⟩,Z2847⟩,⟨⟨(R u1 Z195 1),(R Z4786 u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1287,(R Z6240 u16 16),Z1287,Z1287⟩,⟨(R u107 (R u76 Z2275 76) 107),Z7439,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,Z3105⟩,⟨⟨Z505,(R Z5122 u78 78),Z505,Z505⟩,⟨Z1575,(R (R Z6739 u30 30) u94 94),Z1575,Z1575⟩,⟨(R u49 Z2496 49),Z7650,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3321⟩,⟨⟨(R u76 Z822 76),Z5350,(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1870,Z6939,Z1870,Z1870⟩,⟨Z2666,(R (R Z7807 u64 64) u95 95),Z2666,Z2666⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4242 u60 60) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u22 Z1096 22),(R (R Z5808 u60 60) u124 124),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R Z2100 u72 72),(R Z7310 u16 16),(R Z2100 u72 72),(R Z2100 u72 72)⟩,Z2875⟩,⟨⟨Z309,(R Z4837 u72 72),Z309,Z309⟩,⟨Z1322,Z6356,Z1322,Z1322⟩,⟨(R u109 Z2319 109),(R Z7482 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R u76 Z603 76),(R Z5172 u78 78),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z6794,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2520 113),Z7674,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3390⟩,⟨⟨(R Z930 u86 86),(R (R Z5412 u60 60) u124 124),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R u109 (R u102 Z1918 102) 109),Z6980,(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,(R u113 Z2714 113),Z3708⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4656,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z1181 87),(R (R Z5860 u60 60) u124 124),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2206,(R (R Z7354 u16 16) u95 95),Z2206,Z2206⟩,(R u49 Z2902 49)⟩,⟨⟨Z363,(R (R (R Z4873 u60 60) u72 72) u124 124),Z363,Z363⟩,⟨(R Z1356 u94 94),Z6474,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u45 Z2339 45),(R (R Z7532 u30 30) u94 94),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3211⟩,⟨⟨(R u45 Z622 45),Z5204,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1754 u38 38),(R (R Z6849 u30 30) u94 94),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u113 Z2552 113),(R (R (R Z7733 u30 30) u94 94) u95 95),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3464⟩,⟨⟨Z993,Z5636,Z993,Z993⟩,⟨(R u102 Z1987 102),Z7025,(R u102 Z1987 102),(R u102 Z1987 102)⟩,(R u102 Z2777 102),Z3774⟩⟩,⟨⟨⟨Z141,(R (R Z4757 u72 72) u78 78),Z141,Z141⟩,⟨(R u22 Z1215 22),Z5992,(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨(R u107 Z2234 107),(R (R Z7402 u30 30) u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z2982⟩,⟨⟨(R u65 Z449 65),(R Z5063 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u76 Z1453 76),(R (R Z6586 u30 30) u94 94),(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R Z2456 u64 64),(R (R (R Z7597 u30 30) u94 94) u95 95),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3293⟩,⟨⟨Z724,(R (R Z5282 u60 60) u124 124),Z724,Z724⟩,⟨(R u107 Z1818 107),Z6907,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2613 113),(R (R Z7782 u30 30) u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3550⟩,⟨⟨Z1009,(R (R Z5740 u60 60) u124 124),Z1009,Z1009⟩,⟨Z2028,Z7195,Z2028,Z2028⟩,Z2821,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4010 u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1036,Z5773,Z1036,Z1036⟩,⟨(R Z2070 u38 38),(R (R (R Z7264 u30 30) u64 64) u94 94),(R Z2070 u38 38),(R Z2070 u38 38)⟩,Z2856⟩,⟨⟨(R u65 Z225 65),(R Z4792 u72 72),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1302 u91 91),(R (R (R Z6258 u16 16) u30 30) u94 94),(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨(R u45 Z2301 45),(R Z7452 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R Z5138 u78 78),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨Z1582,(R Z6767 u16 16),Z1582,Z1582⟩,⟨(R u113 Z2508 113),(R (R Z7655 u30 30) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3328⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5378,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1877,Z6954,Z1877,Z1877⟩,⟨(R Z2675 u124 124),Z7833,(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4454,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u22 Z1102 22),(R (R Z5815 u60 60) u124 124),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7319 u16 16) u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2880⟩,⟨⟨(R Z326 u23 23),(R Z4855 u72 72),(R Z326 u23 23),(R Z326 u23 23)⟩,⟨Z1335,(R (R Z6414 u30 30) u94 94),Z1335,Z1335⟩,⟨(R u109 Z2323 109),Z7502,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3185⟩,⟨⟨(R u76 Z607 76),(R Z5176 u78 78),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1671,(R Z6805 u64 64),Z1671,Z1671⟩,⟨(R u49 Z2524 49),Z7679,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3399⟩,⟨⟨(R Z934 u86 86),Z5599,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u109 Z1931 109),Z6990,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u113 Z2725 113),Z3719⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4698 u60 60) u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z1190 87),(R (R Z5866 u60 60) u124 124),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u43 Z2221 43),(R (R (R Z7364 u16 16) u30 30) u94 94),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u113 Z2934 113)⟩,⟨⟨Z372,(R (R (R Z4891 u60 60) u72 72) u124 124),Z372,Z372⟩,⟨(R u27 Z1362 27),(R Z6492 u64 64),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R (R Z7536 u30 30) u94 94),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u45 Z634 45),Z5243,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u102 Z1769 102),(R (R (R Z6855 u30 30) u64 64) u94 94),(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R u113 Z2556 113),(R (R (R Z7740 u30 30) u64 64) u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3489⟩,⟨⟨Z997,(R (R Z5644 u60 60) u124 124),Z997,Z997⟩,⟨(R u102 Z1991 102),(R (R Z7073 u30 30) u94 94),(R u102 Z1991 102),(R u102 Z1991 102)⟩,Z2801,Z3799⟩⟩,⟨⟨⟨Z164,(R (R Z4763 u72 72) u78 78),Z164,Z164⟩,⟨Z1219,Z6034,Z1219,Z1219⟩,⟨(R u107 Z2238 107),(R (R Z7414 u30 30) u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z2992⟩,⟨⟨Z477,(R Z5069 u78 78),Z477,Z477⟩,⟨Z1477,(R (R Z6594 u30 30) u94 94),Z1477,Z1477⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7601 u30 30) u94 94),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3300⟩,⟨⟨(R Z749 u16 16),(R (R Z5304 u60 60) u124 124),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1833,(R Z6917 u16 16),Z1833,Z1833⟩,⟨Z2626,(R (R (R Z7786 u30 30) u64 64) u94 94),Z2626,Z2626⟩,Z3575⟩,⟨⟨Z1019,(R (R Z5747 u60 60) u124 124),Z1019,Z1019⟩,⟨Z2043,(R (R Z7218 u30 30) u94 94),Z2043,Z2043⟩,(R u87 Z2828 87),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4038 u60 60) u72 72) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1040,(R (R Z5780 u60 60) u124 124),Z1040,Z1040⟩,⟨(R u102 Z2077 102),(R Z7294 u16 16),(R u102 Z2077 102),(R u102 Z2077 102)⟩,(R Z2866 u64 64)⟩,⟨⟨(R u65 Z232 65),(R Z4797 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1307,Z6296,Z1307,Z1307⟩,⟨(R u45 Z2309 45),(R (R Z7456 u30 30) u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u107 Z556 107),(R Z5147 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u27 Z1591 27),(R (R Z6778 u16 16) u64 64),(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u113 Z2512 113),(R (R (R Z7659 u30 30) u64 64) u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3357⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5386,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1882,Z6967,Z1882,Z1882⟩,(R Z2679 u124 124),Z3654⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4514,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u22 Z1111 22),Z5846,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z2177,(R Z7337 u16 16),Z2177,Z2177⟩,Z2884⟩,⟨⟨(R u87 Z345 87),(R Z4861 u72 72),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1342,Z6454,Z1342,Z1342⟩,⟨(R u109 Z2327 109),Z7507,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3196⟩,⟨⟨(R u76 Z611 76),(R Z5183 u78 78),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R (R Z1675 u94 94) u95 95),(R Z6821 u95 95),(R (R Z1675 u94 94) u95 95),(R (R Z1675 u94 94) u95 95)⟩,⟨(R u49 Z2528 49),Z7693,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3452⟩,⟨⟨(R u87 Z969 87),Z5610,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u102 Z1976 102),(R (R (R Z7001 u30 30) u94 94) u95 95),(R u102 Z1976 102),(R u102 Z1976 102)⟩,(R u22 Z2749 22),Z3760⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4714,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1197 87),(R (R Z5870 u60 60) u124 124),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u43 Z2225 43),(R (R (R Z7368 u16 16) u30 30) u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z2952⟩,⟨⟨(R Z378 u16 16),(R Z4897 u72 72),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u27 Z1386 27),(R Z6568 u64 64),(R u27 Z1386 27),(R u27 Z1386 27)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7569 u30 30) u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3242⟩,⟨⟨(R u109 Z663 109),Z5263,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u102 Z1774 102),Z6872,(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u49 Z2576 49),(R (R (R Z7771 u30 30) u94 94) u95 95),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3500⟩,⟨⟨Z1001,(R (R Z5650 u60 60) u124 124),Z1001,Z1001⟩,⟨(R u102 Z1995 102),Z7114,(R u102 Z1995 102),(R u102 Z1995 102)⟩,(R Z2811 u23 23),Z3821⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z4768 u72 72),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u87 Z1232 87),Z6074,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2242,(R (R Z7425 u30 30) u94 94),Z2242,Z2242⟩,(R Z2996 u124 124)⟩,⟨⟨Z484,(R Z5079 u78 78),Z484,Z484⟩,⟨Z1510,(R Z6670 u64 64),Z1510,Z1510⟩,⟨Z2481,Z7633,Z2481,Z2481⟩,Z3310⟩,⟨⟨Z772,Z5308,Z772,Z772⟩,⟨Z1852,(R (R Z6924 u16 16) u95 95),Z1852,Z1852⟩,⟨(R Z2650 u60 60),(R (R Z7791 u30 30) u94 94),(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3595⟩,⟨⟨Z1023,Z5752,Z1023,Z1023⟩,⟨Z2048,(R (R Z7229 u30 30) u94 94),Z2048,Z2048⟩,(R u87 Z2832 87),Z3877⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30780 ok30780)
