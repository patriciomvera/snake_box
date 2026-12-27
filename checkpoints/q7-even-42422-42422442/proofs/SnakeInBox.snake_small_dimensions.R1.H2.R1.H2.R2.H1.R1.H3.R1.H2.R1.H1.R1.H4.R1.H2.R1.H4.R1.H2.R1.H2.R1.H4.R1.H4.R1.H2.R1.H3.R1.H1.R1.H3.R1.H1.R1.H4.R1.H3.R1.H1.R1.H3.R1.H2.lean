import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def s9922 : Store4 := (node (node (node (node (node (lf 57349) (lf 1777817) (lf 738667307924226060) (lf 57349)) (node (lf 7748434236364146507923) (lf 1675403390463279188) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 57728185999369) (lf 3195253) (lf 57728185999369) (lf 57728185999369)) (node (lf 175926223028272) (lf 131955623100444) (lf 175926223028272) (lf 175926223028272))) (node (node (lf 11074084997) (lf 1013431976446263456) (lf 828755800662409258) (lf 11074084997)) (node (lf 10268893331) (lf 16980598971) (lf 10268893331) (lf 10268893331)) (node (lf 59926403964965) (lf 1008922875703066708) (lf 59926403964965) (lf 59926403964965)) (node (lf 1646665) (lf 7822194198753371848744) (lf 1646665) (lf 1646665))) (node (node (lf 92919001325703) (lf 15906676901) (lf 1062939679261065252) (lf 92919001325703)) (node (lf 12550627475) (lf 139654890127584) (lf 12550627475) (lf 12550627475)) (node (lf 12148170901) (lf 1008889885857382424) (lf 12148170901) (lf 12148170901)) (node (lf 8781650092016033906830) (lf 131956429193312) (lf 8781650092016033906830) (lf 8781650092016033906830))) (node (node (lf 918828891648401540) (lf 15638012073) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1351843) (lf 3350935) (lf 1351843) (lf 1351843)) (node (lf 16980074677) (lf 9298167903037351002136) (lf 16980074677) (lf 16980074677)) (node (lf 974937) (lf 9371954907919625748556) (lf 974937) (lf 974937)))) (node (node (node (lf 1597573) (lf 1126021966727823514) (lf 1062926485121531916) (lf 1597573)) (node (lf 117108257235091) (lf 134706483601589) (lf 117108257235091) (lf 117108257235091)) (node (lf 101716168319113) (lf 3449251) (lf 101716168319113) (lf 101716168319113)) (node (lf 1663171) (lf 1144037459110920220) (lf 1663171) (lf 1663171))) (node (node (lf 11074183301) (lf 1876131) (lf 1062942981286101034) (lf 11074183301)) (node (lf 10671546503) (lf 2072701) (lf 10671546503) (lf 10671546503)) (node (lf 59926672416781) (lf 131956429054048) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912455598217) (lf 918833291304992808) (lf 114912455598217) (lf 114912455598217))) (node (node (lf 110512261177481) (lf 16040911047) (lf 110512261177481) (lf 110512261177481)) (node (lf 8191210140627843104918) (lf 3293449) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 134702322458773) (lf 1080950782188306456) (lf 134702322458773) (lf 134702322458773)) (node (lf 123709085524113) (lf 139654084329598) (lf 123709085524113) (lf 123709085524113))) (node (node (lf 10671497359) (lf 1941613) (lf 10671497359) (lf 10671497359)) (node (lf 99517413531813) (lf 3547567) (lf 99517413531813) (lf 99517413531813)) (node (lf 16912957612) (lf 774711497837576220) (lf 16912957612) (lf 16912957612)) (node (lf 2023623) (lf 9371954912317672259668) (lf 2023623) (lf 2023623)))) (node (node (node (lf 1597579) (lf 1024085) (lf 87970862727188) (lf 1597579)) (node (lf 117110136316053) (lf 16443416757) (lf 117110136316053) (lf 117110136316053)) (node (lf 1044936279962468516) (lf 3383707) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 97926681115943859833552900) (lf 6346436652957855711262) (lf 97926681115943859833552900) (lf 97926681115943859833552900))) (node (node (lf 2617368583) (lf 7315726437) (lf 104464342564912) (lf 2617368583)) (node (lf 6789122479188201341064) (lf 17114816751) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 104465014505614) (lf 139654084190334) (lf 104465014505614) (lf 104465014505614)) (node (lf 8634004080183119200394) (lf 1080987067146305576) (lf 8634004080183119200394) (lf 8634004080183119200394))) (node (node (lf 7453250302387237781643) (lf 1621353597059760168) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 88521357598865) (lf 3326229) (lf 88521357598865) (lf 88521357598865)) (node (lf 4362543129) (lf 8264898033328603856920) (lf 4362543129) (lf 4362543129)) (node (lf 1728659) (lf 1135030259721961536) (lf 1728659) (lf 1728659))) (node (node (lf 10671480967) (lf 17114734831) (lf 10671480967) (lf 10671480967)) (node (lf 8412526037914533249156) (lf 3342661) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8523358271) (lf 102258876825628) (lf 8523358271) (lf 8523358271)) (node (lf 5973286937) (lf 9372081019704308629600) (lf 5973286937) (lf 5973286937)))) (node (node (node (lf 4630585349) (lf 1843423) (lf 765703206855852070) (lf 4630585349)) (node (lf 954862087049461892) (lf 2089207) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 26941055131685) (lf 116561319460892) (lf 26941055131685) (lf 26941055131685)) (node (lf 8412634141899923931268) (lf 1080987066475216926) (lf 8412634141899923931268) (lf 8412634141899923931268))) (node (node (lf 79791760605869319544422404) (lf 7315693637) (lf 129753110380592) (lf 79791760605869319544422404)) (node (lf 7969822190145161560200) (lf 2089185) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 35737416572945) (lf 1080980468465827856) (lf 35737416572945) (lf 35737416572945)) (node (lf 112713566560397) (lf 9371954890327439704108) (lf 112713566560397) (lf 112713566560397))) (node (node (lf 112709673787525) (lf 1621353596925313064) (lf 112709673787525) (lf 112709673787525)) (node (lf 123156108083344) (lf 3522847) (lf 123156108083344) (lf 123156108083344)) (node (lf 12416524441) (lf 131953476173848) (lf 12416524441) (lf 12416524441)) (node (lf 1098997070630109380) (lf 9371954905720602493000) (lf 1098997070630109380) (lf 1098997070630109380))) (node (node (lf 114908697043081) (lf 132507192107241) (lf 114908697043081) (lf 114908697043081)) (node (lf 1035920284480454790) (lf 3211625) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 17114325179) (lf 138546787123228) (lf 17114325179) (lf 17114325179)) (node (lf 14564368537) (lf 765699906978791436) (lf 14564368537) (lf 14564368537))))) (node (node (node (node (lf 1106053) (lf 2056395) (lf 8707601870102859120652) (lf 1106053)) (node (lf 1220629) (lf 13724936101522781798484) (lf 1220629) (lf 1220629)) (node (lf 101716168335525) (lf 3277173) (lf 101716168335525) (lf 101716168335525)) (node (lf 565315) (lf 1135023662652096540) (lf 565315) (lf 565315))) (node (node (lf 13221568645) (lf 843877) (lf 882798996190953514) (lf 13221568645)) (node (lf 10671562903) (lf 17114816755) (lf 10671562903) (lf 10671562903)) (node (lf 59926403964941) (lf 1008922877850550356) (lf 59926403964941) (lf 59926403964941)) (node (lf 57729796874309) (lf 8264916056523206393896) (lf 57729796874309) (lf 57729796874309))) (node (node (lf 84122371432581) (lf 16443547813) (lf 1062942977795948586) (lf 84122371432581)) (node (lf 12550627467) (lf 3285391) (lf 12550627467) (lf 12550627467)) (node (lf 12416622757) (lf 131951596109848) (lf 12416622757) (lf 12416622757)) (node (lf 114912858316945) (lf 1135030263480287328) (lf 114912858316945) (lf 114912858316945))) (node (node (lf 87420906365067) (lf 16040960235) (lf 87420906365067) (lf 87420906365067)) (node (lf 1368227) (lf 3375425) (lf 1368227) (lf 1368227)) (node (lf 16980074669) (lf 9371954879332323426328) (lf 16980074669) (lf 16980074669)) (node (lf 974871) (lf 1135039061183922252) (lf 974871) (lf 974871)))) (node (node (node (lf 1138823) (lf 794709) (lf 765699907113009166) (lf 1138823)) (node (lf 117110136283283) (lf 16980549845) (lf 117110136283283) (lf 117110136283283)) (node (lf 128105521160357) (lf 3187075) (lf 128105521160357) (lf 128105521160357)) (node (lf 1613893) (lf 138554572242972) (lf 1613893) (lf 1613893))) (node (node (lf 13221666949) (lf 1990891) (lf 1098971778305130538) (lf 13221666949)) (node (lf 31337759285257) (lf 16980549869) (lf 31337759285257) (lf 31337759285257)) (node (lf 59926403915789) (lf 131956429316192) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560262138234951729288) (lf 954862088324022312) (lf 8560262138234951729288) (lf 8560262138234951729288))) (node (node (lf 110512261243017) (lf 16577781927) (lf 110512261243017) (lf 110512261243017)) (node (lf 8191210140627843104910) (lf 3326217) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 3825623079) (lf 6346436649659320827928) (lf 3825623079) (lf 3825623079)) (node (lf 1745107) (lf 1080987068354265146) (lf 1745107) (lf 1745107))) (node (node (lf 113810124972175) (lf 68726792233005) (lf 113810124972175) (lf 113810124972175)) (node (lf 6641602578041397330052) (lf 3195205) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1564735) (lf 123157382692892) (lf 1564735) (lf 1564735)) (node (lf 1630359) (lf 1135039061720793172) (lf 1630359) (lf 1630359)))) (node (node (node (lf 1597587) (lf 696349) (lf 765702107344224292) (lf 1597587)) (node (lf 117110136283269) (lf 139104664330421) (lf 117110136283269) (lf 117110136283269)) (node (lf 11611234443) (lf 3506559) (lf 11611234443) (lf 11611234443)) (node (lf 117111747322053) (lf 1008905283181477918) (lf 117111747322053) (lf 117111747322053))) (node (node (lf 13355835527) (lf 7852597349) (lf 107762877497392) (lf 13355835527)) (node (lf 7969822190145161576596) (lf 9408965512754617893054) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 130854635782310) (lf 8264825971336519286800) (lf 130854635782310) (lf 130854635782310)) (node (lf 1679437) (lf 131952938582060) (lf 1679437) (lf 1679437))) (node (node (lf 24740957921293) (lf 13282128667113555558440) (lf 24740957921293) (lf 24740957921293)) (node (lf 123705863954585) (lf 3424537) (lf 123705863954585) (lf 123705863954585)) (node (lf 101716973658265) (lf 1080958478769815576) (lf 101716973658265) (lf 101716973658265)) (node (lf 1744981) (lf 1144037459110920256) (lf 1744981) (lf 1744981))) (node (node (lf 13892837519) (lf 17114718443) (lf 13892837519) (lf 13892837519)) (node (lf 8412526040113556504708) (lf 3318163) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8523341883) (lf 1144016568389681180) (lf 8523341883) (lf 8523341883)) (node (lf 15101272277) (lf 1144052859924365436) (lf 15101272277) (lf 15101272277)))) (node (node (node (lf 4630683653) (lf 1827023) (lf 91270202916902) (lf 4630683653)) (node (lf 954862087250813060) (lf 17114783975) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 26941055131661) (lf 123158389325852) (lf 26941055131661) (lf 26941055131661)) (node (lf 8412670170696942895236) (lf 9371954882630858309662) (lf 8412670170696942895236) (lf 8412670170696942895236))) (node (node (lf 79791760605869320014209030) (lf 7852564549) (lf 134151156957232) (lf 79791760605869320014209030)) (node (lf 10671579283) (lf 2072817) (lf 10671579283) (lf 10671579283)) (node (lf 11289920815357025861650) (lf 9298113855443775946768) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 114912724033677) (lf 123157382692928) (lf 114912724033677) (lf 114912724033677))) (node (node (lf 774698310208405636) (lf 15638257833) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 319523) (lf 3162407) (lf 319523) (lf 319523)) (node (lf 1531963) (lf 8265096191712208519192) (lf 1531963) (lf 1531963)) (node (lf 972894631594852500) (lf 1144046260170244168) (lf 972894631594852500) (lf 972894631594852500))) (node (node (lf 936828446616682632) (lf 7852679219) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1384489) (lf 3309929) (lf 1384489) (lf 1384489)) (node (lf 140200551866527) (lf 139646432968732) (lf 140200551866527) (lf 140200551866527)) (node (lf 1843417) (lf 87970325856268) (lf 1843417) (lf 1843417))))) (node (node (node (node (lf 1138821) (lf 1663131) (lf 765688905688498188) (lf 1138821)) (node (lf 10182981044251920580612) (lf 16443662549) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 92919941079177) (lf 3309941) (lf 92919941079177) (lf 92919941079177)) (node (lf 1614019) (lf 131956428505116) (lf 1614019) (lf 1614019))) (node (node (lf 10000375941) (lf 942183) (lf 936842191719497770) (lf 10000375941)) (node (lf 10268893319) (lf 17114816747) (lf 10268893319) (lf 10268893319)) (node (lf 26941055082509) (lf 131955623747668) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729259970569) (lf 1080958479843557416) (lf 57729259970569) (lf 57729259970569))) (node (node (lf 92919001325701) (lf 15369543845) (lf 855785088431358000) (lf 92919001325701)) (node (lf 157234323775510) (lf 3318163) (lf 157234323775510) (lf 157234323775510)) (node (lf 12148056213) (lf 1134990677302804504) (lf 12148056213) (lf 12148056213)) (node (lf 123709085556881) (lf 1144037462735044704) (lf 123709085556881) (lf 123709085556881))) (node (node (lf 9731956875) (lf 16846282987) (lf 9731956875) (lf 9731956875)) (node (lf 1400995) (lf 3440961) (lf 1400995) (lf 1400995)) (node (lf 12483723436) (lf 1135039057694261272) (lf 12483723436) (lf 12483723436)) (node (lf 1777815) (lf 1080987070099095636) (lf 1777815) (lf 1777815)))) (node (node (node (lf 1597575) (lf 1024097) (lf 87970460073998) (lf 1597575)) (node (lf 99516071190661) (lf 16443547861) (lf 99516071190661) (lf 99516071190661)) (node (lf 128104447385737) (lf 3219847) (lf 128104447385737) (lf 128104447385737)) (node (lf 97926681079912863791333380) (lf 139654083887132) (lf 97926681079912863791333380) (lf 97926681079912863791333380))) (node (node (lf 13221798021) (lf 1925283) (lf 97867272699952) (lf 13221798021)) (node (lf 10330573028832560988180) (lf 2089087) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 11611185293) (lf 1135030264486920288) (lf 11611185293) (lf 11611185293)) (node (lf 13893214411) (lf 1008905283852566568) (lf 13893214411) (lf 13893214411))) (node (node (lf 7379382255801213173892) (lf 15503777959) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8191210140627843072142) (lf 3277077) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1515577) (lf 810740302104297496) (lf 1515577) (lf 1515577)) (node (lf 1728707) (lf 9371954898024021098554) (lf 1728707) (lf 1728707))) (node (node (lf 13892722831) (lf 9298240007368016167084) (lf 13892722831) (lf 13892722831)) (node (lf 8412526040113757855906) (lf 3260741) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4362592315) (lf 16107601948) (lf 4362592315) (lf 4362592315)) (node (lf 2023575) (lf 1144046260975550548) (lf 2023575) (lf 2023575)))) (node (node (node (lf 7158066364012550996100) (lf 630813) (lf 90170691289124) (lf 7158066364012550996100)) (node (lf 810731505810817156) (lf 9298262528114529304756) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12550758539) (lf 3539327) (lf 12550758539) (lf 12550758539)) (node (lf 125908377247941) (lf 131953476223006) (lf 125908377247941) (lf 125908377247941))) (node (node (lf 13356032135) (lf 7047258181) (lf 114359947362352) (lf 13356032135)) (node (lf 7969822186296669536392) (lf 2089213) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 130854635782286) (lf 1080947483116503056) (lf 130854635782286) (lf 130854635782286)) (node (lf 59928551661581) (lf 8265096202707324796972) (lf 59928551661581) (lf 59928551661581))) (node (node (lf 42334217707533) (lf 13282128667113555558440) (lf 42334217707533) (lf 42334217707533)) (node (lf 123705863954577) (lf 3359007) (lf 123705863954577) (lf 123705863954577)) (node (lf 12416622761) (lf 954862087250280472) (lf 12416622761) (lf 12416622761)) (node (lf 64327135043605) (lf 138554572243008) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 1187857) (lf 17114718439) (lf 1187857) (lf 1187857)) (node (lf 10847144904496058220550) (lf 3514795) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8523341855) (lf 123151745286172) (lf 8523341855) (lf 8523341855)) (node (lf 14564368585) (lf 765699906710355976) (lf 14564368585) (lf 14564368585)))) (node (node (node (lf 9463472261) (lf 2089183) (lf 93469226172458) (lf 9463472261)) (node (lf 204823) (lf 1108019664322756792) (lf 204823) (lf 204823)) (node (lf 59926672416811) (lf 16107724828) (lf 59926672416811) (lf 59926672416811)) (node (lf 8412670172895966150788) (lf 1144046257351671838) (lf 8412670172895966150788) (lf 8412670172895966150788))) (node (node (lf 79791760605869320014209028) (lf 15906709733) (lf 765702099828031524) (lf 79791760605869320014209028)) (node (lf 10671579275) (lf 2072801) (lf 10671579275) (lf 10671579275)) (node (lf 102816485367955) (lf 1080987065535692816) (lf 102816485367955) (lf 102816485367955)) (node (lf 131405532684431) (lf 16107601984) (lf 131405532684431) (lf 131405532684431))) (node (node (lf 918828891648401546) (lf 15638241449) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 352291) (lf 3326247) (lf 352291) (lf 352291)) (node (lf 9224227823600260169882) (lf 1080980469002698776) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1098997070630109332) (lf 1080987069562224716) (lf 1098997070630109332) (lf 1098997070630109332))) (node (node (lf 3422724115) (lf 9224480056519836713138) (lf 3422724115) (lf 3422724115)) (node (lf 57727112241161) (lf 3342697) (lf 57727112241161) (lf 57727112241161)) (node (lf 17114325151) (lf 954875276826345500) (lf 17114325151) (lf 17114325151)) (node (lf 1777865) (lf 1062937482385784844) (lf 1777865) (lf 1777865))))) (node (node (node (node (lf 1204357) (lf 2056347) (lf 8707628891700623392780) (lf 1204357)) (node (lf 99516071190675) (lf 16443662517) (lf 99516071190675) (lf 99516071190675)) (node (lf 128104447402149) (lf 3342709) (lf 128104447402149) (lf 128104447402149)) (node (lf 1630403) (lf 1135030259721961500) (lf 1630403) (lf 1630403))) (node (node (lf 11074117765) (lf 1892581) (lf 1044928582776586282) (lf 11074117765)) (node (lf 10671546515) (lf 17114816699) (lf 10671546515) (lf 10671546515)) (node (lf 59926672416805) (lf 131955624009812) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729796874249) (lf 9371720700947792756776) (lf 57729796874249) (lf 57729796874249))) (node (node (lf 92919001391241) (lf 7047274535) (lf 92919001391241) (lf 92919001391241)) (node (lf 8191075032088930599054) (lf 3350935) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 16443154597) (lf 8264852997332330070040) (lf 16443154597) (lf 16443154597)) (node (lf 132505178579089) (lf 138554572701820) (lf 132505178579089) (lf 132505178579089))) (node (node (lf 87420906365063) (lf 16040943819) (lf 87420906365063) (lf 87420906365063)) (node (lf 1466531) (lf 3522881) (lf 1466531) (lf 1466531)) (node (lf 16912957620) (lf 1144046256949018648) (lf 16912957620) (lf 16912957620)) (node (lf 1728663) (lf 9298167936022699835476) (lf 1728663) (lf 1728663)))) (node (node (node (lf 1204363) (lf 794653) (lf 765699907515662356) (lf 1204363)) (node (lf 117108257235077) (lf 16443547829) (lf 117108257235077) (lf 117108257235077)) (node (lf 828755251310133384) (lf 3359103) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 97926681115941660810297348) (lf 1144052852273938460) (lf 97926681115941660810297348) (lf 97926681115941660810297348))) (node (node (lf 1006706695) (lf 8929278100447367282850) (lf 101165807632432) (lf 1006706695)) (node (lf 119307280490633) (lf 210015244697662) (lf 119307280490633) (lf 119307280490633)) (node (lf 16040419471) (lf 138554572824700) (lf 16040419471) (lf 16040419471)) (node (lf 13758980235) (lf 8265096200508301541416) (lf 13758980235) (lf 13758980235))) (node (node (lf 9597722763) (lf 1621353597059760200) (lf 9597722763) (lf 9597722763)) (node (lf 8191210140077751713934) (lf 3293461) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362543145) (lf 7379454317788934766616) (lf 4362543145) (lf 4362543145)) (node (lf 1990867) (lf 131956428505152) (lf 1990867) (lf 1990867))) (node (node (lf 10671480971) (lf 9298226494919463764140) (lf 10671480971) (lf 10671480971)) (node (lf 8412490009117514285188) (lf 3293509) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362592287) (lf 138550545711132) (lf 4362592287) (lf 4362592287)) (node (lf 9076798002143725928598) (lf 1144046261780856928) (lf 9076798002143725928598) (lf 9076798002143725928598)))) (node (node (node (lf 1409359877) (lf 1024029) (lf 1062939682751217700) (lf 1409359877)) (node (lf 954862087250813074) (lf 1040503) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1417261) (lf 116559171977244) (lf 1417261) (lf 1417261)) (node (lf 117111747289221) (lf 1080980469405351966) (lf 117111747289221) (lf 117111747289221))) (node (node (lf 79791760605864921497911300) (lf 7852630117) (lf 127554087092272) (lf 79791760605864921497911300)) (node (lf 7969822190145161576584) (lf 2089201) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 35737416605713) (lf 954842291477118992) (lf 35737416605713) (lf 35737416605713)) (node (lf 130305886871749) (lf 1080987067414741036) (lf 130305886871749) (lf 130305886871749))) (node (node (lf 112709673787531) (lf 1621353597059530792) (lf 112709673787531) (lf 112709673787531)) (node (lf 123156108132496) (lf 3490079) (lf 123156108132496) (lf 123156108132496)) (node (lf 12416622745) (lf 1008905282778824728) (lf 12416622745) (lf 12416622745)) (node (lf 134704738771141) (lf 1144052852273938496) (lf 134704738771141) (lf 134704738771141))) (node (node (lf 79724190736521) (lf 17114718415) (lf 79724190736521) (lf 79724190736521)) (node (lf 15503532199) (lf 3178857) (lf 15503532199) (lf 15503532199)) (node (lf 12819325087) (lf 16106651676) (lf 12819325087) (lf 12819325087)) (node (lf 1777877) (lf 87970057420808) (lf 1777877) (lf 1777877)))) (node (node (node (lf 10000343173) (lf 1826975) (lf 801734202898137130) (lf 10000343173)) (node (lf 253975) (lf 17114833147) (lf 253975) (lf 253975)) (node (lf 24741897609229) (lf 138551552344092) (lf 24741897609229) (lf 24741897609229)) (node (lf 8486430125394151096454) (lf 774711499179786280) (lf 8486430125394151096454) (lf 8486430125394151096454))) (node (node (lf 84122371432583) (lf 15638241445) (lf 8707628904894762926116) (lf 84122371432583)) (node (lf 12550660251) (lf 1974497) (lf 12550660251) (lf 12550660251)) (node (lf 12148170917) (lf 837753097467166744) (lf 12148170917) (lf 12148170917)) (node (lf 8781650092566125297806) (lf 1008922876843917396) (lf 8781650092566125297806) (lf 8781650092566125297806))) (node (node (lf 918828891447050372) (lf 16175145129) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 417827) (lf 3162419) (lf 417827) (lf 417827)) (node (lf 12550840493) (lf 1080987066072563736) (lf 12550840493) (lf 12550840493)) (node (lf 9002984002601856041108) (lf 9298167931624653324364) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 10134659219) (lf 1675407238955417700) (lf 10134659219) (lf 10134659219)) (node (lf 57727649128457) (lf 3285391) (lf 57727649128457) (lf 57727649128457)) (node (lf 175926223028280) (lf 1008922871206674460) (lf 175926223028280) (lf 175926223028280)) (node (lf 14564270233) (lf 6272631652368769122316) (lf 14564270233) (lf 14564270233))))))
set_option maxRecDepth 524288 in
private def p9922 : Prog := (q (q (ReplayFast.packedGroup 6 0x109403c82328143049c090841c807301f406f402f807200040178075009e102a029c11704860bcc10180b6800b0014119805308390156060822280a70fec08f84150482045c02982ab017608ac1374053822e090417a841100a6028409f842d00aa06740c682ce80ab10ec208843303be08d2029c43b02b200b421981d503f2014c02a837c81770bd40a38097052a02ec0eb8258846b075411d82db03f2015410d4005822e0012119c1170406001405b4097828e025a101c2030252048c20e42038852046c21c40b787f60ff408e83f8808f011c05b409d82fe0b94169809c82b300b418040d781b2035c0518204816f08040ac80b680c30a4403040b58402055c05a41ff814603440ff403f840200fa022c045016902e614880b883d701a40c340b3846a02ca0e0c17d00e60acc1018207038207ac06740e781ce03940ae422f824610f210cc017046606940ea818f018209520fcc339057607e419d41fd82aa03a4086811083f3085c19b41f382b207f20e6c157089d04b6064834b019d031e0ea82c3060d02961638280813b054404e4067814a034403380c681df04b407741c380fa075413d8085058a0a0a0cdc085033606420dfc215042e0f7a05cc1f9017102ee0ed829480bf017c17840b3834a060a021c1710086112a01fc157016602ec01f413b851a07dc09d40f581ea064a0d6c28b032505e60bc825c832b025c0ca80f280db09dc036411582a20992028c11500a106260e6818880db01b40e181ad037d066e10c82ec82cb04dc09c816481830b8417c4087848a066a01ec087018200f20cac19503bd074614481d0830304dc0c041c98392092a0ecc3e904c20f1209ec1f303b1028612080f281030914179403d827a0284040403b862e0c6400a40018076000401e418782ee0bfa0a4c21d030d026e0a4809a83ff02fc063403f81a2028c05b82d9007d061e0e6818704020a640f741ab835607fa0edc1f703b5043612d822e81df08fc01380ee81bf09ec06f40db847e043401080ee806f00bc01b40318062036a166c253059a0b720d4c1a9059d095e0fb8256860300a40ef4259805200b40ed40cd88a60764015809480c70bf403180cb85fa033406580a904b10bfe05f80ca835707940f581aa85fb02ec05380c883eb02a40fa41c780d2033204dc029012f090c07940078136001c04b407b838e01ea0c4c18904110bce01380f285e3067c0f7404f809e016a12ec2a7056501c6067806f80de01c400a422f84ba08ba142c2450339095e1458452840b02fc06741f5814e00520ccc205038106360fa81d88047114c0ec80930331007e00f802303b504ee0ca845281eb0a1412b40df81be04ea06dc0db01e9060e0c1818c831f060c0c7419183060642175c30d06010b8618682ea859b0b8417e42c985c20bc213ec2f30591086617f82cc832707d40c941c58432071210dc01b060503ce07080f2833706140cd41d1839e09f2040c1d1010103b607080ec81df038407740eb81c203aa07cc0e301f1076e0e581da836306240d84199830a06620cfc187033d06fe10d81be8383086c0e042b3843a0aca066c21f0199031e10f80c685d3087c22340c9843e0322065c21f01950b9e10f8448819f087c06742d9843e1132031c06300ce0052138c27108a90abe15a82d902ca053c10782af057a0ee2157c30f05b10a4e0b98297055d09860fc826080b3016400a41dd83ee0772130c2930171093610c80d3049902b605682d305c907760e581dc8327072c0c941dd85160772059c0a3043e034406380b70166018c13042d985760eca130c087007d02e60e580b88117024c0458014808709840c0403f808600fc00a42a985d20b9a0bac175013d02e604881dc813f02e404f416586d20aa41d3839f02ca0b641c8831280c3072c03042d985520e9c16c839e8723034c10783a2869701a406c4165873e0aa41d3816506270d2c184c151061d05961cf82a9074e059416cc39105ab02e4062416586d2115c16a816484430ba416c41c5838a0882169c30905a502e605c83a4861f05c4189844a84c309841874459843e05dc2234457843e09360bb824c83bf072c0ef4455843a0a9c0bd82b283b3072c0ee419383260762229c1cb03b1027604e80ac88a30a14146828f84e609d41174287850e0a3c117444f840202ca226c0bd00c6031a188c311061d112e14b8171055d0e9614b8175055d0e861578313861e0c44171817e84af072c1468257045d0b560ab8201014602cc048821307410aa615b83a484cb05bc062817f05aa098618882e2849b028c223424b84320992030c1f703b9017e126824b03dd0096012805e80bb0aa40b4400580ba001403041fd83fa098414e42ef85e60bba183c18303aa063a163c2c7060d0c2e180830d05f10c0e0c1823b03aa064217ac0e10052051407941b7836e082216fc30b05bd0b161628304833b06140ce4035806a07ba16dc27b05870bb4161830305010b5e0708027025a03aa0dec30b05b503c6070802d048a03c2019c187006606f4124819e859f061401682450331077e0fb81de858b0b14167426781c200b412280ee84cb07cc11040dd81ba00c407a4259817a005212bc26704ca08220ffc1ff016d088e12c822304ad02e616b82f5062502c605c81e50161112605380bb019d111e05f80c8818b05bc04fc09f0189) (ReplayFast.packedGroup 6 0xa9c22a8013007a013401b8273025e0a1c046815d053a02d40af813f0006007401a83b680ef053c1d64075821a07f414e80f7050d01ce0af835280df054404e406582f6004a02fc30907d1017615f83ec80b70c94193803e80af08b400a404f841e0e0415d804e80a3015c0d780c300ca014202cc17507d90156034807b00ae0162029c1ed03ca055412f829c809f08341c1404980de032a01ac0350092013c095822e809f10040908404809b09d414d8178809707dc2294049806a1104221811f081101160a98044808f034c05181cc800300041fe8429023e105a01dc0e301ca04ca01cc29f054e059a01bc17700e100d601a81250252046c21f4035806a100c08c8406806b047409383fe8007098c0014031841e06fa017c21f0412079c064402d84ee028c0be80730382033c0f48198804b03a40a9810e803307ec00c401381ae061a004c1850012004c0fb8453004a076a014c29904e1009e06880a302fa071a00cc0d503890036006801906560c6c15d82170659006600c82bf0639006615e82bf042e0cba008c0d100310036106820f0416061400480130022003401d8257063d0096148809480370a8400d40218146052200dc21f017e062200cc0a3008d005e06a81ea801f022c030400b8146034422c400781c603840884005806a017a001c23d04f209b2000c0a10006047420a800700060474219800b0006048c08e8117048a00b413382f501e6025c09f83fb085e10ec208842d046e09ec0008435000a10dc083800e800b08dc07d800507ee0414007c14b0835001613d81a704460bdc17c82df05d600e413f815b00b90006016811704ce03ec0dd82cf050a06a400281a103a60fdc03a82810156000413e83048017001c0018123023a028408b8415028610cc04083fa800f000c091811d0142045c003800b082a050c1fd80c1086d002e001811d014210540038003023a10dc00580030246047413480b7022e08fc17a80190472009c1798097027e10bc208843b085a02ac0ea807d038609ac0cd400b800e000c08e800b07ee045c06d843680170284001811d0829001e0c58003024604740508117000e06840d281a3002e1054014809b028a0fec1fb843500f2016c005800f009a02640578452802f000c08e8411000604740508415000e068c0d282390006048c08e8269002e014c21d83fb07ee10d416b807901f60414119841b0366091c10d82ef05f6094200bc003023a051c21d813f03aa006c00381a3034a08e40018123023a09a41fd83f7086a10b403c82db046606cc0c840078006048c08e80a1022e001c20a83fb004e0b5c04b81450876005c208400780060284003801901f608e4091811d082a0fdc08280210836091c16680dc800f000c091811d0142045c0128225048e10541fd841b004e040c0828097085e0fdc003843a804b03ec11c8003024604740508117004a10541fd8021004e0fdc04b843b0432095420882f9028a021a012c0fb004a08e400180dd005e0be417d82e104fa060c0d980fb000604740508415083600140828075006e0fda017c0fb04720952012c2390599008608b841507f61034010804e802f006c11c8085018e0bbc11282fb049d001e11c8019020201540c1826b04fe0c2c1114003800e108400b8423047200c4050841304d2045c0a180530006042408583f50406109c03b80b7004a02ea001c42b028603ac16b80ed000600a401083f9044e08fc20783f5036a109c0ea802f01fa03e420c402f8752064c1d54007802e108c11c8031034202842098117029a001c01780eb01da00a4010823f081e0fd40d58427020202ac1a6402585f2103c0138086800f02842098017084608e401881a1005e03ec1348117040602dc013809708560bcc11f842704460be41708085081e00941fa8049009608cc0c98006810b006c183402f810a051400d840e802f02842098117048a00b413380f3005e108400b83f5020a029420c4017805e005c210402f8142104c0168117048a050c07940178142104c0168117048a099c07d8031034209a40588419020e080c21380b704460bd417d840f04fa005c055802e81630284209802d022e091407980a5829604fc20f408785c20092042c145028e103c2158307028e10ac0ea813f05b6107a018c03107ea02842098269022e080c20e80b7004e0214077826701d6109c21181450286069407f840f084202c4055834e810b045c050841304d2080c05b8027012e10ac11b803107ea03ec04282f5028a08fc12284270846069402a8025803206940c780b303a606cc04c800f0049021608b80a1082609a410180b7004e025c215823700620fd4207801700ee108c167808703a6065409f8143083e108403e827b0156021405282d080ef005c07d81170142104c1348203016e009c04b842b046e075403b82ef05920bec16580bb084202ac16d802f083e069409f8427018308fc17940bb81f6040c0858419084e091c0d2825280ef005c08b80a1082609a410180b7004e025c2158237060e086c0d2826b084e08fc08580f3084204fc05581c3083d00c6050841304d2045c01080db084e08c410180b7017603ec0828419048e094417b81bd0062102c027c077009d02ee08b8021012e10ac10180b701b6109c13380eb084604fc0a2841f081e09ec00d81d505b6031c10d81a30366)) (q (ReplayFast.packedGroup 6 0x5440044011800a083c15d8376801f0ad4002c00d002e00440078017000a0052007c01700260004007820b01720e0a007c0130002005c00740138026005e002800d041a005c00c8017000a003410683d2802f005c106800d042e02e4108837e802f085c1068016803300041c44017801a0dd41848340802b0f5c000838e801f0c241a24005856e003c00a800d0009003e15b820d001d005600a82b7001a0f3a00ac20d0027083c1bc401187a200041c3400f87aa00041c5400d857e003c00082b9071a0034007800100220af41c54011801e000400880b906d90046007800104220e02007c00f057e0af41ea400f857e085c1bb400d86120d0a005c00106d900260008342800f0f3c002c0010709000e001816d02e20dca001c37102e60dea000c003057e000c0028001000e002c0628221062a02e42258008801702e41ca4007800e000c15c82bd02de085c04f83f2800f000c00082b900160d22002c0030002084c1cb82b900b1000e00182bb0002000c1098005041e0e4c15a82d50789001610782b507ca00141308006800b09840ee8083073601441a340038006083c0064003800602e41078001000a0adc007826502a205d41b14005841e00141e0400f868e0c241cd400b86120e72002c20f0006001405c8007822a0d7a002c0010731000e10980068003000c15e80030002084c0078011000a002c0b34011842e0afc1f5400f8006085c15f82b907e60c241b24005849a0012005c091008d001615f8005008a0c24002400985720f22002c2bf0572085c1f940038426000c002820f00120aec1e040098012098400c400982e200240ee8013010600e2004c30906b5001610780050426000c003816701720c240054007809e085c1f34005800600041098005000e028c150800f00360774044808f0011003e0278018800f007406c81f9009e05c40bb8163076a04dc21840058002084c001820f000a001c05c800d842e0f0a004c0bf02ee0042003c005000e0c241ab4007800e0ab401a804902be00b2003c309066500160278005064601041d783bf000e0f92002c2ad009e0032001c213000a000c1078009056a076410782b5079a0d8c0ee8083007607c41ec81ad003d002615a806a8007083c0028009007a083c15b8001001e000c1e0400f800203640b3829106520184025802b00490026109806b0426013c10982b707c900161098005001e0022008c0e700e1003e15d801d0146077404482570056006c15a80bf066200da004c009041e00a401e40098426000410a8005058207dc0e580bf043e0a64032817b054e11540738009014600840f78249006603d41ee820d07c5002606c8009041e0f72004c17b05d202fc15380e705321154004802f035e010c0fa4005809a00a40354001800a00041848011057a0afc10b8365001e0f1a008c0010426001418482bf0046009a000c0050426005c01f8001041e00540b8829706ae004403b83a0802b083c009c26105760d7a000c0170002059c00b800f041e002e10b83608003002c009816103ba095c015821f039602fc15082090036028c00880d100ce022407882d9006200540db81b901ca00040b182ae8027002c14581f700d205dc17381610199002e107801300160d5a009c2ad001e0c3c0098049006901460b8803982a200e2024c29100a60b0201fc309000900e61d0817f03c607840564017841e005a013c041075600441aa402380b60d7200cc2bb07c9005e15683bf06420c8c01f800d80be0d6a002c019000a0af400b8166800b001400c82b9004e0afc06a81c9001a07ec148800f004604f411480830126018c0b5836700de07c41ed40278426006415c805c8033001400c80268063028c06882d9043e02fc150804900ce082402b81b0804f083c00fc21507c1006615a80050061003e05180d101220732002c0190426001415d82b700d6003c00f80b902cd007e00f820f0789007e03082910326083c0368362801f07dc034805102ee003410282e70152003c00a801f00a9003e07180e5026100160028027001d0016109800500720ad403581dd035a0d9c107806d81060f341ec81f1007705b40374039856a01ac00ec28b03ba07dc0b080cd00fe00d2002c01d000a003e10783ee800b05a4036800f040e02f40b3829902fa0acc09d800d00c20014072828f02820742007c00d02fa0a64034812d015201cc159803b026a00e4089800e80e705f409680a90396087c1588209035e059c0068061000a0394045406d84260132002c1f7039605f4036829900d201841488093032604c4006821f01c607d4002401d84260074160406b809e0fa200ec035001a029c054817700a201a405f82a7003a039c00a8043009b013c1f24043832e1144025403d842e0fc2016c1650085001e01e8157017e028c100825f005a001c01b404980d607fa022c17108960cd41ac8315055206040394041829e0c3a01ac0bf02ee04b2016c08d008900960be82fd001a012200ec45502f607b41024013829e0d42001c33d00060f2c0b6817d056a055c194832b04020a6400e8445029e05a400983b0803b05f40ab83290656080414c8139026e0ec41db801380260acc15282a300e9004e01680a302ae080414c821d04ea09cc143807503e6073c00281ef004a01040cf400382fa028c15a815706520cac1008299017e) (ReplayFast.packedGroup 2 0x140068003000100161078003000a08341b7400580060aec00583bc80030eec000836a8007001415d800d000e001415d8003000a0984008800104160e02001c00f00220004002816100060cfc184837280070044000800502c2000c00482e306220a4c1c6400982fe)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9922 : (runProg 5 (evenMask 217) (s9922,get4 s9922 0) p9922).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  intro h16 h26 h27 h30 h46 h56 h64 h78 h87 h88 h91 h94 h96 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s9922 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 (R u107 Z2278 107) 124),(R Z6934 u88 88),(R u1 Z3 1)⟩,⟨Z455,(R (R Z2970 u26 26) u60 60),Z455,Z455⟩,⟨Z1009,Z3843,Z1009,Z1009⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z5179 u56 56) u78 78),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩⟩,⟨⟨(R u65 Z64 65),(R Z2483 u110 110),(R Z7322 u16 16),(R u65 Z64 65)⟩,⟨(R u107 Z542 107),(R u109 Z3141 109),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1102,Z4674,Z1102,Z1102⟩,⟨Z1837,Z5321,Z1837,Z1837⟩⟩,⟨⟨Z175,(R u113 Z2555 113),(R Z7430 u88 88),Z175⟩,⟨(R u109 Z663 109),(R u128 (R Z3314 u96 96) 128),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u94 Z1339 94),(R Z4916 u78 78),(R u94 Z1339 94),(R u94 Z1339 94)⟩,⟨Z2048,(R (R Z5643 u26 26) u56 56),Z2048,Z2048⟩⟩,⟨⟨(R Z299 u78 78),(R u124 Z2674 124),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u113 (R u65 Z866 65) 113),Z3613,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u94 Z1552 94),Z5049,(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨(R u43 Z2213 43),Z5831,(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R u109 Z2328 109) u110 110),(R Z6978 u88 88),(R u65 Z23 65)⟩,⟨Z489,Z2982,Z489,Z489⟩,⟨Z1029,Z3861,Z1029,Z1029⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5186 u78 78),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩⟩,⟨⟨(R u65 Z69 65),(R u113 Z2510 113),(R Z7328 u16 16),(R u65 Z69 65)⟩,⟨(R u107 Z556 107),Z3158,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1111,(R Z4694 u56 56),Z1111,Z1111⟩,⟨Z1876,(R Z5344 u26 26),Z1876,Z1876⟩⟩,⟨⟨Z186,(R u113 Z2613 113),Z186,Z186⟩,⟨Z773,Z3357,Z773,Z773⟩,⟨Z1353,(R Z4933 u56 56),Z1353,Z1353⟩,⟨Z2093,(R (R Z5649 u26 26) u56 56),Z2093,Z2093⟩⟩,⟨⟨(R u87 Z334 87),Z2734,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z920,Z3620,Z920,Z920⟩,⟨(R (R u94 (R Z1569 u78 78) 94) u96 96),(R Z5073 u78 78),(R (R u94 (R Z1569 u78 78) 94) u96 96),(R (R u94 (R Z1569 u78 78) 94) u96 96)⟩,⟨(R u107 Z2238 107),Z5856,(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u46 (R u45 Z2335 45) 46),(R (R Z7176 u16 16) u88 88),(R u65 Z30 65)⟩,⟨Z501,(R u124 Z2988 124),Z501,Z501⟩,⟨(R Z1037 u88 88),Z3881,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1756,Z5193,Z1756,Z1756⟩⟩,⟨⟨(R u1 Z100 1),(R u49 Z2523 49),(R (R Z7335 u16 16) u88 88),(R u1 Z100 1)⟩,⟨Z612,(R u128 Z3239 128),Z612,Z612⟩,⟨(R (R u87 Z1195 87) u88 88),(R Z4718 u56 56),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z1939,(R Z5408 u56 56),Z1939,Z1939⟩⟩,⟨⟨Z244,(R (R Z2650 u56 56) u60 60),Z244,Z244⟩,⟨Z808,Z3420,Z808,Z808⟩,⟨(R u27 Z1419 27),Z4947,(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5781 u96 96),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩⟩,⟨⟨(R u87 Z343 87),(R u87 Z2822 87),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z933,Z3641,Z933,Z933⟩,⟨(R u27 Z1579 27),(R (R Z5138 u78 78) u96 96),(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u43 Z2251 43),Z5868,(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u109 (R u107 Z2409 107) 109),(R Z7307 u16 16),(R u1 Z39 1)⟩,⟨(R Z510 u78 78),(R u124 (R u107 Z3031 107) 124),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1096,(R Z4168 u78 78),Z1096,Z1096⟩,⟨Z1780,(R Z5303 u56 56),Z1780,Z1780⟩⟩,⟨⟨Z165,(R u49 Z2528 49),(R (R Z7339 u16 16) u88 88),Z165⟩,⟨Z617,(R u128 (R u124 Z3296 124) 128),Z617,Z617⟩,⟨Z1218,(R Z4890 u56 56),Z1218,Z1218⟩,⟨Z1976,Z5502,Z1976,Z1976⟩⟩,⟨⟨Z286,(R (R Z2654 u56 56) u60 60),Z286,Z286⟩,⟨(R (R Z829 u78 78) u96 96),Z3467,(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨(R u124 Z1459 124),(R (R Z4987 u26 26) u56 56),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R Z2202 u110 110),Z5810,(R Z2202 u110 110),(R Z2202 u110 110)⟩⟩,⟨⟨Z392,Z2867,Z392,Z392⟩,⟨(R Z986 u91 91),Z3794,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u87 Z1613 87),(R (R Z5155 u78 78) u96 96),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u107 Z2272 107),(R Z6919 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u109 Z2325 109),Z6942,(R u65 Z19 65)⟩,⟨Z459,(R Z2971 u26 26),Z459,Z459⟩,⟨Z1017,Z3847,Z1017,Z1017⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5181 u78 78),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩⟩,⟨⟨(R u65 Z65 65),(R u49 Z2490 49),(R Z7325 u16 16),(R u65 Z65 65)⟩,⟨(R u107 Z545 107),(R u109 Z3143 109),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1105,Z4676,Z1105,Z1105⟩,⟨Z1849,Z5322,Z1849,Z1849⟩⟩,⟨⟨Z178,(R u113 Z2557 113),(R Z7574 u88 88),Z178⟩,⟨(R u109 Z664 109),Z3324,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u94 Z1344 94),(R (R Z4917 u56 56) u78 78),(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨Z2079,(R Z5645 u26 26),Z2079,Z2079⟩⟩,⟨⟨Z328,(R u113 Z2708 113),Z328,Z328⟩,⟨(R u113 (R u65 Z872 65) 113),Z3614,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u94 Z1554 94),Z5050,(R u94 Z1554 94),(R u94 Z1554 94)⟩,⟨(R u43 Z2224 43),(R Z5833 u56 56),(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u46 (R u45 Z2330 45) 46),(R Z7055 u16 16),(R u65 Z24 65)⟩,⟨Z495,(R u124 Z2984 124),Z495,Z495⟩,⟨Z1030,Z3866,Z1030,Z1030⟩,⟨Z1731,(R (R Z5188 u56 56) u78 78),Z1731,Z1731⟩⟩,⟨⟨(R u65 Z70 65),(R u113 Z2515 113),(R Z7330 u16 16),(R u65 Z70 65)⟩,⟨Z579,(R u94 Z3202 94),Z579,Z579⟩,⟨Z1114,(R Z4696 u56 56),Z1114,Z1114⟩,⟨Z1887,(R Z5346 u26 26),Z1887,Z1887⟩⟩,⟨⟨Z187,(R u113 Z2616 113),Z187,Z187⟩,⟨Z774,Z3359,Z774,Z774⟩,⟨(R u27 Z1362 27),Z4937,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5743 u56 56),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩⟩,⟨⟨Z335,Z2754,Z335,Z335⟩,⟨Z930,Z3633,Z930,Z930⟩,⟨Z1572,(R (R Z5122 u26 26) u78 78),Z1572,Z1572⟩,⟨(R u107 Z2239 107),(R Z5858 u56 56),(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u46 (R u45 Z2336 45) 46),(R Z7294 u16 16),(R u65 Z32 65)⟩,⟨Z505,Z2991,Z505,Z505⟩,⟨(R u87 Z1071 87),Z3885,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1768,(R Z5242 u26 26),Z1768,Z1768⟩⟩,⟨⟨(R u65 Z127 65),(R u49 Z2524 49),(R (R Z7336 u16 16) u88 88),(R u65 Z127 65)⟩,⟨Z614,Z3263,Z614,Z614⟩,⟨(R (R u87 Z1196 87) u88 88),Z4746,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z1943,(R (R Z5469 u56 56) u96 96),Z1943,Z1943⟩⟩,⟨⟨Z261,(R Z2651 u56 56),Z261,Z261⟩,⟨Z810,Z3434,Z810,Z810⟩,⟨Z1453,(R Z4962 u56 56),Z1453,Z1453⟩,⟨Z2155,(R Z5782 u96 96),Z2155,Z2155⟩⟩,⟨⟨(R u87 Z346 87),(R u87 Z2828 87),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z934,Z3756,Z934,Z934⟩,⟨(R u27 Z1585 27),(R Z5147 u78 78),(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨(R u107 Z2269 107),(R Z5871 u56 56),(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u109 (R u107 Z2419 107) 109),(R (R Z7308 u16 16) u88 88),(R u1 Z44 1)⟩,⟨(R Z511 u78 78),(R u107 Z3042 107),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1098,(R Z4172 u78 78),Z1098,Z1098⟩,⟨Z1781,Z5306,Z1781,Z1781⟩⟩,⟨⟨Z166,(R u49 Z2530 49),(R (R Z7341 u16 16) u88 88),Z166⟩,⟨(R u109 Z657 109),(R u128 (R u124 Z3301 124) 128),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1279 u26 26),Z4892,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z1982,(R (R Z5612 u26 26) u96 96),Z1982,Z1982⟩⟩,⟨⟨(R Z294 u78 78),(R u124 Z2663 124),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u49 (R u1 Z846 1) 49),Z3498,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1466,Z5042,Z1466,Z1466⟩,⟨(R Z2203 u110 110),(R Z5813 u56 56),(R Z2203 u110 110),(R Z2203 u110 110)⟩⟩,⟨⟨(R Z402 u88 88),(R u49 Z2902 49),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z989,Z3799,Z989,Z989⟩,⟨Z1614,(R (R Z5156 u78 78) u96 96),Z1614,Z1614⟩,⟨(R u124 (R u107 Z2274 107) 124),(R (R Z6920 u16 16) u88 88),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u109 Z2326 109),(R Z6959 u88 88),(R u65 Z20 65)⟩,⟨(R Z483 u26 26),(R u124 Z2975 124),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1018,Z3848,Z1018,Z1018⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5183 u56 56) u78 78),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩⟩,⟨⟨(R u65 Z66 65),(R u49 Z2496 49),(R Z7326 u16 16),(R u65 Z66 65)⟩,⟨(R u107 Z547 107),(R u109 Z3145 109),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1107,(R Z4678 u56 56),Z1107,Z1107⟩,⟨Z1853,(R Z5323 u56 56),Z1853,Z1853⟩⟩,⟨⟨Z181,(R u113 Z2558 113),(R Z7644 u88 88),Z181⟩,⟨(R (R (R Z747 u13 13) u16 16) u47 47),Z3326,(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨(R u94 Z1350 94),(R Z4919 u78 78),(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨Z2090,(R Z5646 u26 26),Z2090,Z2090⟩⟩,⟨⟨(R u87 Z329 87),(R u113 Z2718 113),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u113 (R u65 Z875 65) 113),Z3616,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R u94 (R Z1566 u78 78) 94) u96 96),(R Z5052 u56 56),(R (R u94 (R Z1566 u78 78) 94) u96 96),(R (R u94 (R Z1566 u78 78) 94) u96 96)⟩,⟨(R u107 Z2230 107),(R Z5853 u56 56),(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u46 (R u45 Z2332 45) 46),(R (R Z7056 u16 16) u88 88),(R u65 Z27 65)⟩,⟨Z499,(R u124 Z2986 124),Z499,Z499⟩,⟨Z1031,Z3868,Z1031,Z1031⟩,⟨Z1754,(R (R Z5189 u56 56) u78 78),Z1754,Z1754⟩⟩,⟨⟨(R u65 Z71 65),(R u113 Z2517 113),(R (R Z7332 u16 16) u88 88),(R u65 Z71 65)⟩,⟨(R Z588 u16 16),Z3211,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u94 Z1138 94),Z4704,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨(R u109 Z1918 109),(R Z5347 u26 26),(R u109 Z1918 109),(R u109 Z1918 109)⟩⟩,⟨⟨Z189,(R u113 Z2617 113),Z189,Z189⟩,⟨Z775,Z3417,Z775,Z775⟩,⟨Z1413,(R Z4939 u26 26),Z1413,Z1413⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5746,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩⟩,⟨⟨(R u87 Z336 87),Z2782,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z931,Z3637,Z931,Z931⟩,⟨(R u27 Z1573 27),(R (R (R Z5123 u26 26) u56 56) u78 78),(R u27 Z1573 27),(R u27 Z1573 27)⟩,⟨(R u107 Z2240 107),(R Z5859 u56 56),(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u46 (R u45 Z2338 45) 46),(R (R Z7295 u16 16) u88 88),(R u65 Z34 65)⟩,⟨(R Z506 u78 78),Z2997,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u87 Z1082 87),Z3886,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1774,(R (R Z5243 u26 26) u56 56),Z1774,Z1774⟩⟩,⟨⟨(R u65 Z130 65),(R u49 Z2525 49),(R (R Z7337 u16 16) u88 88),(R u65 Z130 65)⟩,⟨Z615,(R u128 (R u124 Z3291 124) 128),Z615,Z615⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z4747 u56 56),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z1962,Z5494,Z1962,Z1962⟩⟩,⟨⟨Z263,(R Z2652 u60 60),Z263,Z263⟩,⟨Z812,Z3460,Z812,Z812⟩,⟨(R u124 Z1454 124),(R Z4985 u26 26),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨Z2175,(R (R Z5784 u56 56) u96 96),Z2175,Z2175⟩⟩,⟨⟨Z353,(R u87 Z2831 87),Z353,Z353⟩,⟨(R Z959 u23 23),Z3763,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u27 Z1591 27),(R (R Z5152 u78 78) u96 96),(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u107 Z2270 107),(R Z6766 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u109 (R u107 Z2420 107) 109),(R (R Z7320 u16 16) u88 88),(R u65 Z62 65)⟩,⟨(R u43 (R u27 Z522 27) 43),(R u124 Z3102 124),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨Z1099,(R (R Z4176 u56 56) u78 78),Z1099,Z1099⟩,⟨Z1782,(R Z5309 u56 56),Z1782,Z1782⟩⟩,⟨⟨Z167,(R u113 Z2549 113),(R Z7411 u88 88),Z167⟩,⟨(R u109 Z659 109),(R u128 (R u124 Z3302 124) 128),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1286,(R Z4894 u56 56),Z1286,Z1286⟩,⟨Z2041,(R (R (R Z5613 u26 26) u56 56) u96 96),Z2041,Z2041⟩⟩,⟨⟨(R Z297 u78 78),(R u124 Z2669 124),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u49 (R u1 Z849 1) 49),Z3506,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1518,(R Z5043 u56 56),Z1518,Z1518⟩,⟨(R Z2204 u110 110),(R Z5828 u56 56),(R Z2204 u110 110),(R Z2204 u110 110)⟩⟩,⟨⟨(R u1 Z414 1),Z2942,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z999,Z3800,Z999,Z999⟩,⟨(R u87 Z1618 87),(R Z5166 u78 78),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z6928 u16 16),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u109 Z2327 109),Z6967,(R u65 Z21 65)⟩,⟨Z488,(R u124 Z2976 124),Z488,Z488⟩,⟨Z1019,Z3849,Z1019,Z1019⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5185 u78 78),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩⟩,⟨⟨(R u65 Z67 65),(R u113 Z2506 113),(R Z7327 u16 16),(R u65 Z67 65)⟩,⟨(R u107 Z551 107),(R u109 Z3147 109),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1108,(R Z4680 u56 56),Z1108,Z1108⟩,⟨Z1856,Z5326,Z1856,Z1856⟩⟩,⟨⟨Z184,(R u49 Z2579 49),Z184,Z184⟩,⟨Z772,Z3328,Z772,Z772⟩,⟨(R u94 Z1351 94),Z4932,(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨Z2091,(R (R Z5648 u26 26) u56 56),Z2091,Z2091⟩⟩,⟨⟨Z331,(R u113 Z2719 113),Z331,Z331⟩,⟨(R u113 (R u65 Z876 65) 113),Z3619,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R u94 (R Z1568 u78 78) 94) u96 96),(R Z5053 u56 56),(R (R u94 (R Z1568 u78 78) 94) u96 96),(R (R u94 (R Z1568 u78 78) 94) u96 96)⟩,⟨(R u107 Z2234 107),Z5855,(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u46 (R u45 Z2333 45) 46),(R Z7175 u16 16),(R u65 Z28 65)⟩,⟨Z500,(R u124 Z2987 124),Z500,Z500⟩,⟨(R Z1036 u88 88),Z3880,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1755,(R Z5192 u78 78),Z1755,Z1755⟩⟩,⟨⟨(R u1 Z89 1),(R u113 Z2521 113),(R (R Z7333 u16 16) u88 88),(R u1 Z89 1)⟩,⟨Z606,(R (R (R Z3234 u47 47) u61 61) u64 64),Z606,Z606⟩,⟨(R u87 Z1190 87),(R Z4716 u56 56),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u109 Z1925 109),Z5403,(R u109 Z1925 109),(R u109 Z1925 109)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z2649 u56 56) u60 60),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z776,Z3418,Z776,Z776⟩,⟨(R u27 Z1418 27),Z4943,(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5779 u56 56) u96 96),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩⟩,⟨⟨(R u87 Z340 87),Z2785,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z932,Z3639,Z932,Z932⟩,⟨(R u27 Z1578 27),(R (R Z5125 u26 26) u78 78),(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u107 Z2241 107),(R Z5865 u56 56),(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u46 (R u45 Z2339 45) 46),(R Z7303 u16 16),(R u1 Z37 1)⟩,⟨(R Z508 u78 78),(R u43 (R u27 Z3018 27) 43),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1095,(R Z4166 u78 78),Z1095,Z1095⟩,⟨Z1775,(R Z5299 u56 56),Z1775,Z1775⟩⟩,⟨⟨Z164,(R u49 Z2527 49),(R (R Z7338 u16 16) u88 88),Z164⟩,⟨Z616,(R u128 (R u124 Z3295 124) 128),Z616,Z616⟩,⟨Z1215,(R Z4762 u78 78),Z1215,Z1215⟩,⟨Z1975,(R Z5499 u56 56),Z1975,Z1975⟩⟩,⟨⟨Z277,(R (R Z2653 u56 56) u60 60),Z277,Z277⟩,⟨(R (R Z827 u78 78) u96 96),Z3465,(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨(R u124 Z1455 124),(R Z4986 u26 26),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2195,(R Z5788 u96 96),Z2195,Z2195⟩⟩,⟨⟨Z380,(R u87 Z2833 87),Z380,Z380⟩,⟨(R u87 Z969 87),Z3793,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u87 Z1612 87),(R (R (R Z5153 u56 56) u78 78) u96 96),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R (R Z6767 u16 16) u88 88),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u109 (R u107 Z2421 107) 109),(R Z7321 u16 16),(R u65 Z63 65)⟩,⟨(R u43 (R u27 Z531 27) 43),(R u109 Z3134 109),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨Z1101,(R Z4184 u78 78),Z1101,Z1101⟩,⟨Z1833,(R Z5317 u96 96),Z1833,Z1833⟩⟩,⟨⟨Z172,(R u113 Z2552 113),Z7419,Z172⟩,⟨(R u109 Z660 109),(R u128 (R u124 Z3307 124) 128),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u94 Z1338 94),(R Z4910 u78 78),(R u94 Z1338 94),(R u94 Z1338 94)⟩,⟨Z2046,(R Z5638 u26 26),Z2046,Z2046⟩⟩,⟨⟨(R Z298 u78 78),(R u124 Z2672 124),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u49 (R u1 Z850 1) 49),Z3553,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u94 Z1550 94),(R Z5047 u56 56),(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨Z2205,Z5830,Z2205,Z2205⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z2968 u26 26) u60 60),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1008,Z3823,Z1008,Z1008⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z5178 u78 78),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u107 Z2277 107),Z6933,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9922 ok9922)
