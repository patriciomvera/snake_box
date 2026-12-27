import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit333356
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
def fstPort (b : Bool) : Nat := if b then 0 else 31
def sndPort (b : Bool) : Nat := if b then 48 else 47
def common (b : Bool) : List Nat := if b then [16,32] else [15,63]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [23,27,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [39,43,45,46]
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
    (degree : ∀ p ∈ [0,31,47,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit333356
namespace Q7.Orbit333356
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

end Q7.Orbit333356
namespace Cert333356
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
end Cert333356
namespace Cert333356
open Q7.Orbit333356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,31,47,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,55,59,61,62]
  else [3,5,6,9,10,12,17,18,20,24,33,34,36,40,51,53,54,57,58,60]
def which (s t x : Nat) := if x = 16 ∨ x = 15 then s else t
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
end Cert333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 31 47 48 = [3,3,3,3,5,6] := by decide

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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,31,47,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit333356
open Q7.Orbit333356 Cert333356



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
private def s30593 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3342697) (lf 2113540) (lf 2113540)) (node (lf 57727112241161) (lf 9372026932528314974224) (lf 57727112241161) (lf 57727112241161)) (node (lf 119310502125705) (lf 74775447830536) (lf 119310502125705) (lf 119310502125705)) (node (lf 136904835670185) (lf 90163309215756) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 25840603766799) (lf 810737553325326360) (lf 25840603766799) (lf 25840603766799)) (node (lf 104465350049934) (lf 6862945485923151052828) (lf 104465350049934) (lf 104465350049934)) (node (lf 122609439662223) (lf 8657453076) (lf 122609439662223) (lf 122609439662223)) (node (lf 17114800311) (lf 8707610878401625505806) (lf 17114800311) (lf 17114800311))) (node (node (lf 118207768879251) (lf 918828892922937388) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416622761) (lf 6863008537417445982238) (lf 12416622761) (lf 12416622761)) (node (lf 5973401673) (lf 129751030005810) (lf 5973401673) (lf 5973401673)) (node (lf 3449251) (lf 8707556839604143472662) (lf 3449251) (lf 3449251))) (node (node (lf 990895282853224602) (lf 1144030864524427348) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 401441) (lf 9298086849239174463532) (lf 401441) (lf 401441)) (node (lf 6375989279) (lf 6125057697579801018376) (lf 6375989279) (lf 6375989279)) (node (lf 3195179) (lf 909817289648783396) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630683653) (lf 3539313) (lf 4630683653) (lf 4630683653)) (node (lf 128105521160357) (lf 6198817661073102192664) (lf 128105521160357) (lf 128105521160357)) (node (lf 1486237360290627659) (lf 1157536164036034568) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1639371844329504812) (lf 129749620244492) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 7600770206283894702214) (lf 783715955829489692) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11879686313) (lf 9371765730346996776988) (lf 11879686313) (lf 11879686313)) (node (lf 7583965201) (lf 891801246972297238) (lf 7583965201) (lf 7583965201)) (node (lf 2039993) (lf 738672804676943892) (lf 2039993) (lf 2039993))) (node (node (lf 48929945329673) (lf 1080959579020197934) (lf 48929945329673) (lf 48929945329673)) (node (lf 104466222637210) (lf 7600959365160463040542) (lf 104466222637210) (lf 104466222637210)) (node (lf 16711885001) (lf 1157554860163170378) (lf 16711885001) (lf 16711885001)) (node (lf 3408145) (lf 909809593067388950) (lf 3408145) (lf 3408145))) (node (node (lf 122606218076311) (lf 6198790635077291409424) (lf 122606218076311) (lf 122606218076311)) (node (lf 2105505) (lf 7896107283534492270646) (lf 2105505) (lf 2105505)) (node (lf 761945) (lf 1044909887320375304) (lf 761945) (lf 761945)) (node (lf 3375425) (lf 1062940778772709414) (lf 3375425) (lf 3375425)))) (node (node (node (lf 40134926082057) (lf 3473789) (lf 40134926082057) (lf 40134926082057)) (node (lf 4094009381) (lf 7527046284777389129752) (lf 4094009381) (lf 4094009381)) (node (lf 42336231399437) (lf 141298250317836) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523472943) (lf 882783596853755918) (lf 8523472943) (lf 8523472943))) (node (node (lf 114910844559503) (lf 783715955963707422) (lf 114910844559503) (lf 114910844559503)) (node (lf 29140480991253) (lf 9150566931048665137180) (lf 29140480991253) (lf 29140480991253)) (node (lf 14363033746) (lf 891801247240732698) (lf 14363033746) (lf 14363033746)) (node (lf 1711438235534327868) (lf 90163309215764) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 1270064574955225115) (lf 963870386754863158) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 12685058221) (lf 7527055300772736909352) (lf 12685058221) (lf 12685058221)) (node (lf 1794203) (lf 6051171642093026263048) (lf 1794203) (lf 1794203)) (node (lf 3244315) (lf 7453223280784909303834) (lf 3244315) (lf 3244315))) (node (node (lf 1368227) (lf 6198817656675055681552) (lf 1368227) (lf 1368227)) (node (lf 47834058006599) (lf 8855401027962940342330) (lf 47834058006599) (lf 47834058006599)) (node (lf 1777873) (lf 78068681129996) (lf 1777873) (lf 1777873)) (node (lf 3293511) (lf 1044943972181000242) (lf 3293511) (lf 3293511)))) (node (node (node (lf 10403045515) (lf 810737552788455440) (lf 10403045515) (lf 10403045515)) (node (lf 1433647) (lf 6346391615862070296604) (lf 1433647) (lf 1433647)) (node (lf 1062970472298815684) (lf 88520215904270) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 1153054011597390000) (lf 7231817309306648477710) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 46731190509573) (lf 819747502097350696) (lf 46731190509573) (lf 46731190509573)) (node (lf 855785096552431766) (lf 8043555122140730982430) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1540282755513507862) (lf 882796797234806822) (lf 1540282755513507862) (lf 1540282755513507862)) (node (lf 2105599) (lf 891820483057057812) (lf 2105599) (lf 2105599))) (node (node (lf 8043492070650799079562) (lf 1135017068199903304) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819325111) (lf 9371909852132142661672) (lf 12819325111) (lf 12819325111)) (node (lf 14832804045) (lf 1044909887320129544) (lf 14832804045) (lf 14832804045)) (node (lf 3227941) (lf 8560172040397571784730) (lf 3227941) (lf 3227941))) (node (node (lf 1324087980348211239) (lf 7527046280379342618640) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 57729259987013) (lf 9298276015816687157320) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908841) (lf 693636807732150284) (lf 1908841) (lf 1908841)) (lf 3359063)))) (node (node (node (node (lf 1204363) (lf 3342701) (lf 1204363) (lf 1204363)) (node (lf 89464347826477860678582280) (lf 6641530511643681980440) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 128107668906181) (lf 74775447896072) (lf 128107668906181) (lf 128107668906181)) (node (lf 1117020816129196200) (lf 1044925280483049484) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 1216014783430656015) (lf 918823944382414872) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 3288719377) (lf 7527046286976412385308) (lf 3288719377) (lf 3288719377)) (node (lf 999913480378728590) (lf 108862456250388) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 17114652855) (lf 1044913185855258638) (lf 17114652855) (lf 17114652855))) (node (node (lf 100615985488019) (lf 981879287706239020) (lf 100615985488019) (lf 100615985488019)) (node (lf 16711622825) (lf 7822239229252087496734) (lf 16711622825) (lf 16711622825)) (node (lf 8120901717) (lf 1157536168062566468) (lf 8120901717) (lf 8120901717)) (node (lf 3383707) (lf 7305649325995941199894) (lf 3383707) (lf 3383707))) (node (node (lf 17044242358287) (lf 1135024764781297750) (lf 17044242358287) (lf 17044242358287)) (node (lf 1564849) (lf 8855274920576303972398) (lf 1564849) (lf 1564849)) (node (lf 17114587355) (lf 7453223270889304653832) (lf 17114587355) (lf 17114587355)) (node (lf 3326251) (lf 7453367401470543560740) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11208302727) (lf 3408249) (lf 11208302727) (lf 11208302727)) (node (lf 8560081976655523119240) (lf 6862900447727854010392) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 120410416455883) (lf 78067540279308) (lf 120410416455883) (lf 120410416455883)) (node (lf 139104396091597) (lf 1062957271447273484) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 7600842271574514024582) (lf 900809546141335580) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 16174686377) (lf 7896044218846057807900) (lf 16174686377) (lf 16174686377)) (node (lf 14027448465) (lf 1044923634303172630) (lf 14027448465) (lf 14027448465)) (node (lf 17114833083) (lf 891795194289242132) (lf 17114833083) (lf 17114833083))) (node (node (lf 84628054252200188107194376) (lf 819754099167117364) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4094124061) (lf 8043699237328807100446) (lf 4094124061) (lf 4094124061)) (node (lf 51133398212635) (lf 675614712372756488) (lf 51133398212635) (lf 51133398212635)) (node (lf 3522833) (lf 7453367393773962166294) (lf 3522833) (lf 3522833))) (node (node (lf 8191210140627843104910) (lf 6862873421732043227152) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 42336097181701) (lf 9371873831031705026614) (lf 42336097181701) (lf 42336097181701)) (node (lf 729121) (lf 8560172030501967134728) (lf 729121) (lf 729121)) (node (lf 3506497) (lf 8707745999584586399782) (lf 3506497) (lf 3506497)))) (node (node (node (lf 84122371432583) (lf 3383707) (lf 84122371432583) (lf 84122371432583)) (node (lf 7315365933) (lf 9371765728147973521432) (lf 7315365933) (lf 7315365933)) (node (lf 100344827939109294114897932) (lf 108862456250380) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1648386740366983214) (lf 1062927584632930318) (lf 1648386740366983214) (lf 1648386740366983214))) (node (node (lf 936845490254913678) (lf 900809546275553310) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 11363464596172608667668) (lf 9372080982320913285148) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 48933972254741) (lf 1062938033081122842) (lf 48933972254741) (lf 48933972254741)) (node (lf 2072797) (lf 1044925280483049492) (lf 2072797) (lf 2072797))) (node (node (lf 87421711769739) (lf 918836589504331834) (lf 87421711769739) (lf 87421711769739)) (node (lf 16980091053) (lf 9371765736944066543656) (lf 16980091053) (lf 16980091053)) (node (lf 8389369947) (lf 7305550239107557474312) (lf 8389369947) (lf 8389369947)) (node (lf 3440925) (lf 7231871359099246788634) (lf 3440925) (lf 3440925))) (node (node (lf 29140078338053) (lf 7526983229984559317008) (lf 29140078338053) (lf 29140078338053)) (node (lf 179226167328839) (lf 9371927876426256826426) (lf 179226167328839) (lf 179226167328839)) (node (lf 1712289) (lf 1044913185854963724) (lf 1712289) (lf 1712289)) (node (lf 3539273) (lf 1062977062656868402) (lf 3539273) (lf 3539273)))) (node (node (node (lf 15944059559941) (lf 918823943845543952) (lf 15944059559941) (lf 15944059559941)) (node (lf 4228243471) (lf 6862900449926877265948) (lf 4228243471) (lf 4228243471)) (node (lf 52232104534087) (lf 891801246435426318) (lf 52232104534087) (lf 52232104534087)) (node (lf 16980582613) (lf 6125057700878335901710) (lf 16980582613) (lf 16980582613))) (node (node (lf 10182981059645284720644) (lf 927833893154439208) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 3825655833) (lf 6641611579735509680158) (lf 3825655833) (lf 3825655833)) (node (lf 14564384919) (lf 909818389160312865) (lf 14564384919) (lf 14564384919)) (node (lf 3162371) (lf 909835981346619412) (lf 3162371) (lf 3162371))) (node (node (lf 1286173) (lf 963882481382768716) (lf 1286173) (lf 1286173)) (node (lf 12819292335) (lf 7527055302971760164908) (lf 12819292335) (lf 12819292335)) (node (lf 14832738461) (lf 7231799291609604079624) (lf 14832738461) (lf 14832738461)) (node (lf 3162407) (lf 8707755000186771390490) (lf 3162407) (lf 3162407))) (node (node (lf 100617059377319) (lf 7527055287578597376016) (lf 100617059377319) (lf 100617059377319)) (node (lf 57730333745221) (lf 9372081008709192351820) (lf 57730333745221) (lf 57730333745221)) (node (lf 66527500509225) (lf 882787994900283404) (lf 66527500509225) (lf 66527500509225)) (lf 3539291)))) (node (node (node (node (lf 872488965) (lf 3285391) (lf 872488965) (lf 872488965)) (node (lf 92919941079177) (lf 7526974227183351070744) (lf 92919941079177) (lf 92919941079177)) (node (lf 8560262142083443769540) (lf 747672313591545864) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1925323) (lf 891803990382395404) (lf 1925323) (lf 1925323))) (node (node (lf 113809185431691) (lf 981874339165716504) (lf 113809185431691) (lf 113809185431691)) (node (lf 7583703085) (lf 7527055294175667142684) (lf 7583703085) (lf 7583703085)) (node (lf 5436465229) (lf 141302814277652) (lf 5436465229) (lf 5436465229)) (node (lf 136354878636214) (lf 8560172033800502018062) (lf 136354878636214) (lf 136354878636214))) (node (node (lf 7896026205551489900690) (lf 1144008874291871788) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4094124083) (lf 7600896314765679738910) (lf 4094124083) (lf 4094124083)) (node (lf 8120901657) (lf 909835981346619425) (lf 8120901657) (lf 8120901657)) (node (lf 3178765) (lf 747680004871340054) (lf 3178765) (lf 3178765))) (node (node (lf 52228882915343) (lf 1135026963804553306) (lf 52228882915343) (lf 52228882915343)) (node (lf 1548465) (lf 9372026949020989390894) (lf 1548465) (lf 1548465)) (node (lf 14967038111) (lf 7231871349203642138632) (lf 14967038111) (lf 14967038111)) (node (lf 3309875) (lf 8560181053094384680996) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13355835527) (lf 3506553) (lf 13355835527) (lf 13355835527)) (node (lf 3959808045) (lf 7822131139562495524888) (lf 3959808045) (lf 3959808045)) (node (lf 1053962173398221003) (lf 8657207308) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1135039063399416012) (lf 1044946171204288524) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 44531361898509) (lf 963859940924637212) (lf 44531361898509) (lf 44531361898509)) (node (lf 3691421747) (lf 9297996768450533867548) (lf 3691421747) (lf 3691421747)) (node (lf 16174948553) (lf 1157554856673509398) (lf 16174948553) (lf 16174948553)) (node (lf 15772377275) (lf 747682203089190932) (lf 15772377275) (lf 15772377275))) (node (node (lf 7969822190145161576584) (lf 963869287243235380) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8389107765) (lf 8043735266125826129950) (lf 8389107765) (lf 8389107765)) (node (lf 14832853195) (lf 882780298318807048) (lf 14832853195) (lf 14832853195)) (node (lf 3227927) (lf 8707754997987748134934) (lf 3227927) (lf 3227927))) (node (node (lf 270365) (lf 5829873768000938803216) (lf 270365) (lf 270365)) (node (lf 1459212463588810756) (lf 9372062982216054931510) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 1827033) (lf 8560199052099731406856) (lf 1827033) (lf 1827033)) (node (lf 3195205) (lf 8560199068592405823526) (lf 3195205) (lf 3195205)))) (node (node (node (lf 110511187435657) (lf 3506559) (lf 110511187435657) (lf 110511187435657)) (node (lf 130304007577765) (lf 7822320290746845429784) (lf 130304007577765) (lf 130304007577765)) (node (lf 130305886871749) (lf 129749620105228) (lf 130305886871749) (lf 130305886871749)) (node (lf 7584194665) (lf 675618012786769934) (lf 7584194665) (lf 7584194665))) (node (node (lf 1237139) (lf 981874339568369694) (lf 1237139) (lf 1237139)) (node (lf 1499191) (lf 8043537107742221467678) (lf 1499191) (lf 1499191)) (node (lf 12544200349672429617172) (lf 909817295487451172) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 1720445434923302974) (lf 891803990382395412) (lf 1720445434923302974) (lf 1720445434923302974))) (node (node (lf 120407060603027) (lf 1080966176089964602) (lf 120407060603027) (lf 120407060603027)) (node (lf 4228341807) (lf 9298059825442386935848) (lf 4228341807) (lf 4228341807)) (node (lf 6241820701) (lf 675614712372822024) (lf 6241820701) (lf 6241820701)) (node (lf 3359007) (lf 8707610884998695272474) (lf 3359007) (lf 3359007))) (node (node (lf 1315079681447600132) (lf 8855148803294062952464) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 127008023109831) (lf 8855355999663247949896) (lf 127008023109831) (lf 127008023109831)) (node (lf 1925283) (lf 90162369560588) (lf 1925283) (lf 1925283)) (node (lf 3260747) (lf 8560199085085080240196) (lf 3260747) (lf 3260747)))) (node (node (node (lf 42333143965709) (lf 1080953530431176720) (lf 42333143965709) (lf 42333143965709)) (node (lf 4228243471) (lf 7822131141761518780444) (lf 4228243471) (lf 4228243471)) (node (lf 6375989319) (lf 1062938032275816462) (lf 6375989319) (lf 6375989319)) (node (lf 16913465556) (lf 7453223274187839537166) (lf 16913465556) (lf 16913465556))) (node (node (lf 47830836387863) (lf 1116985077504344104) (lf 47830836387863) (lf 47830836387863)) (node (lf 8120639541) (lf 7822203200455068467230) (lf 8120639541) (lf 8120639541)) (node (lf 1827031) (lf 1044926379994693665) (lf 1827031) (lf 1827031)) (node (lf 3227907) (lf 1062960569982205972) (lf 3227907) (lf 3227907))) (node (node (lf 33537051025421) (lf 1135019267223158860) (lf 33537051025421) (lf 33537051025421)) (node (lf 17114325167) (lf 8043618180232095678508) (lf 17114325167) (lf 17114325167)) (node (lf 6376087639) (lf 8707538817509052563464) (lf 6376087639) (lf 6376087639)) (node (lf 3309863) (lf 747687701452734500) (lf 3309863) (lf 3309863))) (node (node (lf 8486285992611741450374) (lf 9371765723749927010320) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 99135754527527676485861384) (lf 9372026973210245202010) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1621361843598065704) (lf 738675003700232204) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3440993)))) (node (node (node (node (lf 1409392645) (lf 3441009) (lf 1409392645) (lf 1409392645)) (node (lf 128104447402121) (lf 8855139800492854706200) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560262142083443769480) (lf 1157532865501102088) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 62129722466349) (lf 107756703334412) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 96217938911371) (lf 1144003925751349272) (lf 96217938911371) (lf 96217938911371)) (node (lf 11879702701) (lf 8043591149838238384156) (lf 11879702701) (lf 11879702701)) (node (lf 7583965261) (lf 747686058896179222) (lf 7583965261) (lf 7583965261)) (node (lf 13872528070709319761976) (lf 8707754993589701623822) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 1253401) (lf 918829992434565166) (lf 1253401) (lf 1253401)) (node (lf 3959840795) (lf 8855274911780210950174) (lf 3959840795) (lf 3959840795)) (node (lf 14564384921) (lf 1157554859894734918) (lf 14564384921) (lf 14564384921)) (node (lf 3211535) (lf 8560036930209727168534) (lf 3211535) (lf 3211535))) (node (node (lf 86441664369572614550798358) (lf 1135043456478969976) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1515681) (lf 9371864822732938641460) (lf 1515681) (lf 1515681)) (node (lf 778333) (lf 8707610875103090622472) (lf 778333) (lf 778333)) (node (lf 3359035) (lf 882796790993535014) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13745036271621) (lf 3375485) (lf 13745036271621) (lf 13745036271621)) (node (lf 19998916654) (lf 9297870665461944008728) (lf 19998916654) (lf 19998916654)) (node (lf 1679437) (lf 84664610144268) (lf 1679437) (lf 1679437)) (node (lf 1135039063399170220) (lf 693632409685622798) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 82209907429036952849072136) (lf 1134996726765027356) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1482805) (lf 9371864809538799108124) (lf 1482805) (lf 1482805)) (node (lf 14698602709) (lf 88521021210650) (lf 14698602709) (lf 14698602709)) (node (lf 138554170359994) (lf 909811792090447892) (lf 138554170359994) (lf 138554170359994))) (node (node (lf 50029859676187) (lf 1144013272338382900) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685107381) (lf 9298140884738121613342) (lf 12685107381) (lf 12685107381)) (node (lf 14967070923) (lf 1062924286097981448) (lf 14967070923) (lf 14967070923)) (node (lf 3424537) (lf 6125057707475405668378) (lf 3424537) (lf 3424537))) (node (node (lf 1319069) (lf 6862891436130552741904) (lf 1319069) (lf 1319069)) (node (lf 13691846853) (lf 8855355991966666555450) (lf 13691846853) (lf 13691846853)) (node (lf 1810649) (lf 675618010907656204) (lf 1810649) (lf 1810649)) (node (lf 3162439) (lf 909834881834975282) (lf 3162439) (lf 3162439)))) (node (node (node (lf 900803498022609030) (lf 734173610343907344) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 129754184655012) (lf 9371864807339775852568) (lf 129754184655012) (lf 129754184655012)) (node (lf 990906280989769924) (lf 725162012908371982) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 132507057660081) (lf 8559964868217642598414) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 46731190542357) (lf 1144003926154002462) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416639143) (lf 7379472335485979164702) (lf 12416639143) (lf 12416639143)) (node (lf 1745093) (lf 1157554857613033508) (lf 1745093) (lf 1745093)) (node (lf 1056895) (lf 107756703334420) (lf 1056895) (lf 1056895))) (node (node (lf 102815008776339) (lf 927851485340483656) (lf 102815008776339) (lf 102815008776339)) (node (lf 4228309023) (lf 7896134297435675148328) (lf 4228309023) (lf 4228309023)) (node (lf 14832853205) (lf 74770146295816) (lf 14832853205) (lf 14832853205)) (node (lf 3490079) (lf 1044919782925025306) (lf 3490079) (lf 3490079))) (node (node (lf 98967322140834) (lf 7379454313390888255504) (lf 98967322140834) (lf 98967322140834)) (node (lf 1035945575462789254) (lf 8855365006862502707272) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 15638257831) (lf 108856348934156) (lf 15638257831) (lf 15638257831)) (node (lf 3359055) (lf 8707908146763358076998) (lf 3359055) (lf 3359055)))) (node (node (node (lf 9887652997286160605188) (lf 734173610880778264) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 104465417232550) (lf 9150296715071022415900) (lf 104465417232550) (lf 104465417232550)) (node (lf 114912858267791) (lf 90170758299668) (lf 114912858267791) (lf 114912858267791)) (node (lf 16913170612) (lf 7231871352502177021966) (lf 16913170612) (lf 16913170612))) (node (node (lf 1252047979033067543) (lf 810742501865848876) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12416639157) (lf 9297942726354516951070) (lf 12416639157) (lf 12416639157)) (node (lf 14967038151) (lf 107762944606258) (lf 14967038151) (lf 14967038151)) (node (lf 3318163) (lf 7231817313704694988822) (lf 3318163) (lf 3318163))) (node (node (lf 85837127663781805736280076) (lf 1080977171206242382) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516129) (lf 8043699245025388494892) (lf 516129) (lf 516129)) (node (lf 6376054863) (lf 7305604282303086018568) (lf 6376054863) (lf 6376054863)) (node (lf 3457321) (lf 8560036937906308562980) (lf 3457321) (lf 3457321))) (node (node (lf 26940786663461) (lf 7600977371862391160848) (lf 26940786663461) (lf 26940786663461)) (node (lf 110514274869385) (lf 10805583892) (lf 110514274869385) (lf 110514274869385)) (node (lf 128108608430249) (lf 891797393312530444) (lf 128108608430249) (lf 128108608430249)) (lf 3539297))))) (node (node (node (node (node (lf 1138823) (lf 3178861) (lf 1138823) (lf 1138823)) (node (lf 57727112224777) (lf 5829873772398985314328) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595147913) (lf 141296371073032) (lf 128106595147913) (lf 128106595147913)) (node (lf 1117024664621465800) (lf 882795691481792524) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 43432789811215) (lf 819744752580083736) (lf 43432789811215) (lf 43432789811215)) (node (lf 1450033) (lf 8043537106642709839900) (lf 1450033) (lf 1450033)) (node (lf 999913480378728646) (lf 107756703195156) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 16711999703) (lf 882783596854001678) (lf 16711999703) (lf 16711999703))) (node (node (lf 100615985504407) (lf 927836092177694764) (lf 100615985504407) (lf 100615985504407)) (node (lf 12416622745) (lf 7379517371482252951582) (lf 12416622745) (lf 12416622745)) (node (lf 8120901719) (lf 891820489163980868) (lf 8120901719) (lf 8120901719)) (node (lf 3482023) (lf 6125057705276382412822) (lf 3482023) (lf 3482023))) (node (node (lf 990895282853224602) (lf 981902377450422358) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 96718788214909369626001440) (lf 9371873825534146887724) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523603999) (lf 738665109035188232) (lf 8523603999) (lf 8523603999)) (node (lf 3244331) (lf 1044925280483164196) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630814725) (lf 3424627) (lf 4630814725) (lf 4630814725)) (node (lf 128104447385737) (lf 6346391613663047041048) (lf 128104447385737) (lf 128104447385737)) (node (lf 181424653697099) (lf 1044909887320236040) (lf 181424653697099) (lf 181424653697099)) (node (lf 1639378441399271468) (lf 891820483057057804) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 7600842263877932630150) (lf 810737553593761820) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11879686289) (lf 7379535384781250838556) (lf 11879686289) (lf 11879686289)) (node (lf 14027448525) (lf 909809593067249686) (lf 14027448525) (lf 14027448525)) (node (lf 16712016057) (lf 747680004065902612) (lf 16712016057) (lf 16712016057))) (node (node (lf 48932092846101) (lf 1116988376039227438) (lf 48932092846101) (lf 48932092846101)) (node (lf 1548349) (lf 7896107270340352737310) (lf 1548349) (lf 1548349)) (node (lf 14564270233) (lf 1157554862176436328) (lf 14564270233) (lf 14564270233)) (node (lf 3440913) (lf 1044917583901769750) (lf 3440913) (lf 3440913))) (node (node (lf 7010483411371519295630) (lf 6346364587667236257808) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 9445588753034933305504) (lf 9371846809433940754486) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 761889) (lf 1062924286098292744) (lf 761889) (lf 761889)) (node (lf 3408193) (lf 7305793449980110340134) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9740061028098951421956) (lf 3506557) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 3020201997) (lf 7600842268271616311320) (lf 3020201997) (lf 3020201997)) (node (lf 59928551710733) (lf 91270269943820) (lf 59928551710733) (lf 59928551710733)) (node (lf 201219084517454) (lf 891790796242714638) (lf 201219084517454) (lf 201219084517454))) (node (node (lf 114910844559497) (lf 810737553727979550) (lf 114910844559497) (lf 114910844559497)) (node (lf 31339638464533) (lf 9298140883638609985564) (lf 31339638464533) (lf 31339638464533)) (node (lf 14631469202) (lf 909811792090505242) (lf 14631469202) (lf 14631469202)) (node (lf 14020102025498287898684) (lf 882795691481792532) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 1270064576834273307) (lf 1080963977066709046) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 12685058205) (lf 7822203205952626606120) (lf 12685058205) (lf 12685058205)) (node (lf 14698504347) (lf 6124958618387998687240) (lf 14698504347) (lf 14698504347)) (node (lf 3277083) (lf 8560027925209495666714) (lf 3277083) (lf 3277083))) (node (node (lf 1351717) (lf 6346391609265000529936) (lf 1351717) (lf 1351717)) (node (lf 1468220762757857351) (lf 8855419042361449857082) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 2105561) (lf 882783596853706764) (lf 2105561) (lf 2105561)) (node (lf 3342663) (lf 1062958370958917682) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13624270987) (lf 819744752043212816) (lf 13624270987) (lf 13624270987)) (node (lf 3288719375) (lf 6420178592157042720796) (lf 3288719375) (lf 3288719375)) (node (lf 1695823) (lf 882783596853862414) (lf 1695823) (lf 1695823)) (node (lf 1153054011328954544) (lf 7305604285601620901902) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 46732801187861) (lf 837761900606865448) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515577) (lf 8855211861385427648542) (lf 1515577) (lf 1515577)) (node (lf 12617996333166656798742) (lf 882796795087323174) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 2105597) (lf 909834881834975252) (lf 2105597) (lf 2105597))) (node (node (lf 8043618172539944263826) (lf 1144024267454660680) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 12819325103) (lf 9372026945722454507560) (lf 12819325103) (lf 12819325103)) (node (lf 16980353237) (lf 1062924286098046984) (lf 16980353237) (lf 16980353237)) (node (lf 3260709) (lf 8707745992987516633114) (lf 3260709) (lf 3260709))) (node (node (lf 161631296618535) (lf 7600833256674315042832) (lf 161631296618535) (lf 161631296618535)) (node (lf 40136939708425) (lf 8855365009061525962828) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642313) (lf 738672804676943884) (lf 66528037642313) (lf 66528037642313)) (lf 3424599)))) (node (node (node (node (lf 1335435) (lf 3162479) (lf 1335435) (lf 1335435)) (node (lf 89464347826477860678565896) (lf 6715317487938654404632) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 119310502109321) (lf 725162012505718792) (lf 119310502109321) (lf 119310502109321)) (node (lf 1117024664621220008) (lf 1062939679260966924) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 1216014783430770703) (lf 927831143637172248) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 7583703087) (lf 8043555121041219354652) (lf 7583703087) (lf 7583703087)) (node (lf 999913480378695822) (lf 111061479538708) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 17114521783) (lf 1062927584633176078) (lf 17114521783) (lf 17114521783))) (node (node (lf 118209782210711) (lf 1080958479508570156) (lf 118209782210711) (lf 118209782210711)) (node (lf 16711622809) (lf 8043600158137004769310) (lf 16711622809) (lf 16711622809)) (node (lf 5973385241) (lf 1157552660737228868) (lf 5973385241) (lf 5973385241)) (node (lf 3178761) (lf 7453223278585886048278) (lf 3178761) (lf 3178761))) (node (node (lf 34636696870935) (lf 1144031964036055126) (lf 34636696870935) (lf 34636696870935)) (node (lf 1564833) (lf 7600959373956556062766) (lf 1564833) (lf 1564833)) (node (lf 14967070879) (lf 8560027915313891016712) (lf 14967070879) (lf 14967070879)) (node (lf 3391789) (lf 8560172045895129923620) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13355786375) (lf 3424633) (lf 13355786375) (lf 13355786375)) (node (lf 8560118005452542083208) (lf 7379409281792660979736) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 129206509478091) (lf 88520215609356) (lf 129206509478091) (lf 129206509478091)) (node (lf 139104396091565) (lf 909835981346619404) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1187857) (lf 918823944650850332) (lf 1187857) (lf 1187857)) (node (lf 16174686353) (lf 8043618171436002656284) (lf 16174686353) (lf 16174686353)) (node (lf 14027432137) (lf 1044917585579933718) (lf 14027432137) (lf 14027432137)) (node (lf 16980467931) (lf 909809593067159572) (lf 16980467931) (lf 16980467931))) (node (node (lf 828750302635278472) (lf 900818892459933748) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8389107771) (lf 8855355976573503766558) (lf 8389107771) (lf 8389107771)) (node (lf 1558297154291458122) (lf 738665108095467528) (lf 1558297154291458122) (lf 1558297154291458122)) (node (lf 3178773) (lf 8560172038198548529174) (lf 3178773) (lf 3178773))) (node (node (lf 8191210140627843072142) (lf 7600743184681767469072) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1459212463857270853) (lf 9371900852629469298742) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 663585) (lf 7453376393276635529224) (lf 663585) (lf 663585)) (node (lf 3522881) (lf 7453376409769309945894) (lf 3522881) (lf 3522881)))) (node (node (node (lf 92918464454791) (lf 3408255) (lf 92918464454791) (lf 92918464454791)) (node (lf 7315234829) (lf 7379535382582227583000) (lf 7315234829) (lf 7315234829)) (node (lf 114912724082885) (lf 111061479538700) (lf 114912724082885) (lf 114912724082885)) (node (lf 1648386740366983214) (lf 5682272792713718054926) (lf 1648386740366983214) (lf 1648386740366983214))) (node (node (lf 7674638256168252850312) (lf 918823944785068062) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12416622757) (lf 6715371534432717832222) (lf 12416622757) (lf 12416622757)) (node (lf 51132995510293) (lf 1157516374705487908) (lf 51132995510293) (lf 51132995510293)) (node (lf 2072765) (lf 1062939679260966932) (lf 2072765) (lf 2072765))) (node (node (lf 102815008792731) (lf 927843788759089210) (lf 102815008792731) (lf 102815008792731)) (node (lf 16980091037) (lf 8043618178033072422952) (lf 16980091037) (lf 16980091037)) (node (lf 6241869853) (lf 7453124191697502322696) (lf 6241869853) (lf 6241869853)) (node (lf 3473693) (lf 7305658335394219212826) (lf 3473693) (lf 3473693))) (node (node (lf 10773132750418941878276) (lf 7600770206279531741200) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 127007486189767) (lf 9150666026733141884986) (lf 127007486189767) (lf 127007486189767)) (node (lf 9445732885817342951584) (lf 1062927584632881164) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3162443) (lf 7453376426261984362564) (lf 3162443) (lf 3162443)))) (node (node (node (lf 24740152582149) (lf 927831143100301328) (lf 24740152582149) (lf 24740152582149)) (node (lf 516143) (lf 7379409283991684235292) (lf 516143) (lf 516143)) (node (lf 5302214727) (lf 909815644944941070) (lf 5302214727) (lf 5302214727)) (node (lf 16980582581) (lf 738668407570071566) (lf 16980582581) (lf 16980582581))) (node (node (lf 10182981059645553156100) (lf 963862690173468712) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 8120639543) (lf 6862972508620426952734) (lf 8120639543) (lf 8120639543)) (node (lf 14564384967) (lf 909818394999078950) (lf 14564384967) (lf 14564384967)) (node (lf 3187075) (lf 1044943972181000212) (lf 3187075) (lf 3187075))) (node (node (lf 15944730714125) (lf 981896879892283468) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819292319) (lf 8043564137036567134252) (lf 12819292319) (lf 12819292319)) (node (lf 16980353181) (lf 7305586267904576503816) (lf 16980353181) (lf 16980353181)) (node (lf 3211559) (lf 8560199061995336056858) (lf 3211559) (lf 3211559))) (node (node (lf 100617059360903) (lf 7600842263873569800208) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259970569) (lf 7896161339924160348238) (lf 57729259970569) (lf 57729259970569)) (node (lf 1621361844068098120) (lf 891795194289242124) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3318163)))) (node (node (node (node (lf 1409359877) (lf 3309935) (lf 1409359877) (lf 1409359877)) (node (lf 128104447402149) (lf 7600761203478323494936) (lf 128104447402149) (lf 128104447402149)) (node (lf 7969930299079227113608) (lf 74770146402312) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1941613) (lf 909818389160312844) (lf 1941613) (lf 1941613))) (node (node (lf 96217938927759) (lf 1080953530968047640) (lf 96217938927759) (lf 96217938927759)) (node (lf 3288670225) (lf 7600842270470639566876) (lf 3288670225) (lf 3288670225)) (node (lf 5436465225) (lf 141303082745876) (lf 5436465225) (lf 5436465225)) (node (lf 139653413519542) (lf 8707745986390446866446) (lf 139653413519542) (lf 139653413519542))) (node (node (lf 7896026202252887867526) (lf 819750800632234030) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 33539064487963) (lf 7822257243650597011486) (lf 33539064487963) (lf 33539064487963)) (node (lf 14564384981) (lf 909835987185123398) (lf 14564384981) (lf 14564384981)) (node (lf 3244301) (lf 7231871356900223533078) (lf 3244301) (lf 3244301))) (node (node (lf 52231030431771) (lf 1117024659922944112) (lf 52231030431771) (lf 52231030431771)) (node (lf 1548449) (lf 9372080992216517935150) (lf 1548449) (lf 1548449)) (node (lf 17114587343) (lf 7305658325498614562824) (lf 17114587343) (lf 17114587343)) (node (lf 3391797) (lf 8707755005684329529380) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13355901063) (lf 3539321) (lf 13355901063) (lf 13355901063)) (node (lf 163831125229612) (lf 7895918115857467949080) (lf 163831125229612) (lf 163831125229612)) (node (lf 1053955576194228362) (lf 82465586855948) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 1135039063399415980) (lf 1062960569982205964) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 26939175854089) (lf 981874339434151964) (lf 26939175854089) (lf 26939175854089)) (node (lf 3959857203) (lf 9371783744745506291740) (lf 3959857203) (lf 3959857203)) (node (lf 14027399313) (lf 738678859909857306) (lf 14027399313) (lf 14027399313)) (node (lf 139654890078426) (lf 84665750994964) (lf 139654890078426) (lf 139654890078426))) (node (node (lf 972878685320454280) (lf 981883685752750132) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4094009373) (lf 8043744273325080887326) (lf 4094009373) (lf 4094009373)) (node (lf 1810651) (lf 891787497707765768) (lf 1810651) (lf 1810651)) (node (lf 3277079) (lf 8560199059796312801302) (lf 3277079) (lf 3277079))) (node (node (lf 270361) (lf 6346382602065745772560) (lf 270361) (lf 270361)) (node (lf 1459212463857246212) (lf 9372080996614564446262) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 1827025) (lf 8707773004689676255240) (lf 1827025) (lf 1827025)) (node (lf 3227973) (lf 8707773021182350671910) (lf 3227973) (lf 3227973)))) (node (node (node (lf 110512261177481) (lf 3539327) (lf 110512261177481) (lf 110512261177481)) (node (lf 130304812884133) (lf 7896107267041817853976) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306960629963) (lf 129753177489420) (lf 130306960629963) (lf 130306960629963)) (node (lf 7584194641) (lf 7231799294908138962958) (lf 7584194641) (lf 7584194641))) (node (node (lf 1269907) (lf 1080953531370700830) (lf 1269907) (lf 1269907)) (node (lf 34638307680295) (lf 6420241643651337650206) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564368581) (lf 1157536165915082788) (lf 14564368581) (lf 14564368581)) (node (lf 2089183) (lf 909818389160312852) (lf 2089183) (lf 2089183))) (node (node (lf 102814874558603) (lf 1116994973108994106) (lf 102814874558603) (lf 102814874558603)) (node (lf 4228341791) (lf 9371846801737359360040) (lf 4228341791) (lf 4228341791)) (node (lf 8389369933) (lf 693629111150739464) (lf 8389369933) (lf 8389369933)) (node (lf 3408159) (lf 882790193923768346) (lf 3408159) (lf 3408159))) (node (node (lf 99517413531813) (lf 9297870661063897497616) (lf 99517413531813) (lf 99517413531813)) (node (lf 1035945575865450695) (lf 9150503904843137646664) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 15705358498) (lf 91262015406092) (lf 15705358498) (lf 15705358498)) (node (lf 3293515) (lf 8707773037675025088580) (lf 3293515) (lf 3293515)))) (node (node (node (lf 42334217707533) (lf 1116982327450206224) (lf 42334217707533) (lf 42334217707533)) (node (lf 97318524477583) (lf 7895918118056491204636) (lf 97318524477583) (lf 97318524477583)) (node (lf 5302181903) (lf 1157554856136638478) (lf 5302181903) (lf 5302181903)) (node (lf 16913465524) (lf 8560027918612425900046) (lf 16913465524) (lf 16913465524))) (node (node (lf 47832447000599) (lf 1134999476013858856) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825541145) (lf 8043564129339985739806) (lf 3825541145) (lf 3825541145)) (node (lf 1761479) (lf 1044926381672955942) (lf 1761479) (lf 1761479)) (node (lf 3252619) (lf 1062977062656868372) (lf 3252619) (lf 3252619))) (node (node (lf 51129237069837) (lf 1144026466477916236) (lf 51129237069837) (lf 51129237069837)) (node (lf 17114325151) (lf 8855274919476792344620) (lf 17114325151) (lf 17114325151)) (node (lf 6376087631) (lf 6051225685288554807304) (lf 6376087631) (lf 6376087631)) (node (lf 3326247) (lf 7231871364596804927524) (lf 3326247) (lf 3326247))) (node (node (lf 8486322021408760414342) (lf 8043618164838932889616) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114912455614661) (lf 9372063014101892137072) (lf 114912455614661) (lf 114912455614661)) (node (lf 136905372803303) (lf 747682203089190924) (lf 136905372803303) (lf 136905372803303)) (lf 3473761)))) (node (node (node (node (lf 2483134469) (lf 3457393) (lf 2483134469) (lf 2483134469)) (node (lf 97318121808009) (lf 9150287705672744402968) (lf 97318121808009) (lf 97318121808009)) (node (lf 8560262142083443753096) (lf 891801246032773128) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 68726792233005) (lf 108856349179916) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 113810124955787) (lf 734173611149213724) (lf 113810124955787) (lf 113810124955787)) (node (lf 11879702697) (lf 6863008536317934354460) (lf 11879702697) (lf 11879702697)) (node (lf 5436448785) (lf 88520752775190) (lf 5436448785) (lf 5436448785)) (node (lf 13872528070709319761976) (lf 8560199055398266290190) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 13745439023113) (lf 927837191689322542) (lf 13745439023113) (lf 13745439023113)) (node (lf 11584834534455804051482) (lf 9150422816960100646942) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 14564368585) (lf 1044946175029739594) (lf 14564368585) (lf 14564368585)) (node (lf 3244303) (lf 8707610882799672016918) (lf 3244303) (lf 3244303))) (node (node (lf 86441664369572614550798350) (lf 1144052854756982908) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 2105529) (lf 9372026952319524274228) (lf 2105529) (lf 2105529)) (node (lf 778329) (lf 882780298319118344) (lf 778329) (lf 778329)) (node (lf 3391803) (lf 891803990382493734) (lf 3391803) (lf 3391803)))) (node (node (node (lf 22541666230281) (lf 3391869) (lf 22541666230281) (lf 22541666230281)) (node (lf 1417261) (lf 6715371531134182948888) (lf 1417261) (lf 1417261)) (node (lf 44535388921925) (lf 88521021014028) (lf 44535388921925) (lf 44535388921925)) (node (lf 8523751503) (lf 738668406630416398) (lf 8523751503) (lf 8523751503))) (node (node (lf 82209907429036952849055752) (lf 1144003926019784732) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 31339638579221) (lf 9298086840443081441308) (lf 31339638579221) (lf 31339638579221)) (node (lf 14698586259) (lf 84671052791834) (lf 14698586259) (lf 14698586259)) (node (lf 139653681987770) (lf 1044919782924828692) (lf 139653681987770) (lf 139653681987770))) (node (node (lf 50031738724379) (lf 900819991971561526) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685107373) (lf 9371927861033094037534) (lf 12685107373) (lf 12685107373)) (node (lf 14967070875) (lf 639585915219591176) (lf 14967070875) (lf 14967070875)) (node (lf 3473689) (lf 738675004639838234) (lf 3473689) (lf 3473689))) (node (node (lf 1319065) (lf 7600761199080276983824) (lf 1319065) (lf 1319065)) (node (lf 14228717765) (lf 8855364999165921312826) (lf 14228717765) (lf 14228717765)) (node (lf 1810641) (lf 693632409685573644) (lf 1810641) (lf 1810641)) (node (lf 3211591) (lf 1044942872669356082) (lf 3211591) (lf 3211591)))) (node (node (node (lf 900812294115631238) (lf 756694357259911184) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 129754989985965) (lf 7896134288639582126104) (lf 129754989985965) (lf 129754989985965)) (node (lf 1062963875027697860) (lf 725164211931660302) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 132506789224625) (lf 8707538820807587446798) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 29138736029701) (lf 774711505823563816) (lf 29138736029701) (lf 29138736029701)) (node (lf 12416639127) (lf 7527046288075924013086) (lf 12416639127) (lf 12416639127)) (node (lf 1761367) (lf 91262820859937) (lf 1761367) (lf 1761367)) (node (lf 1056893) (lf 108856349179924) (lf 1056893) (lf 1056893))) (node (node (lf 102815008776331) (lf 963880282359513160) (lf 102815008776331) (lf 102815008776331)) (node (lf 8523341879) (lf 9371873823335123632168) (lf 8523341879) (lf 8523341879)) (node (lf 14832853197) (lf 882780298318872584) (lf 14832853197) (lf 14832853197)) (node (lf 3522847) (lf 1062934181702942746) (lf 3522847) (lf 3522847))) (node (node (lf 98967590576290) (lf 6420241635954756255760) (lf 98967590576290) (lf 98967590576290)) (node (lf 1035945575865442438) (lf 9150666034429723279432) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1892551) (lf 111055640625164) (lf 1892551) (lf 1892551)) (node (lf 3391829) (lf 8707908148962381332554) (lf 3391829) (lf 3391829)))) (node (node (node (lf 9887797121270329483268) (lf 756694357796782104) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 96768768655502) (lf 9297870667660967264284) (lf 96768768655502) (lf 96768768655502)) (node (lf 122609439695047) (lf 91270269943828) (lf 122609439695047) (lf 122609439695047)) (node (lf 138555109834932) (lf 7305658328797149446158) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 1252047979033116695) (lf 819749701120606252) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12416639145) (lf 9371729702649489375262) (lf 12416639145) (lf 12416639145)) (node (lf 14430036119) (lf 108856349179937) (lf 14430036119) (lf 14430036119)) (node (lf 3326211) (lf 7305604289999667413014) (lf 3326211) (lf 3326211))) (node (node (lf 85837127663781805736230924) (lf 1117005968225271886) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 499745) (lf 8855355984270085161004) (lf 499745) (lf 499745)) (node (lf 8523604055) (lf 7453178234893030866952) (lf 8523604055) (lf 8523604055)) (node (lf 3506473) (lf 8707610890496253411364) (lf 3506473) (lf 3506473))) (node (node (lf 31338833174565) (lf 9371864802941729341456) (lf 31338833174565) (lf 31338833174565)) (node (lf 128107132035271) (lf 88521021857818) (lf 128107132035271) (lf 128107132035271)) (node (lf 136905372803273) (lf 909811792090447884) (lf 136905372803273) (lf 136905372803273)) (lf 3178857))))) (node (node (node (node (node (lf 1204359) (lf 3244397) (lf 1204359) (lf 1204359)) (node (lf 57728185999369) (lf 6346382606463792283672) (lf 57728185999369) (lf 57728185999369)) (node (lf 128107132035269) (lf 725157614459142152) (lf 128107132035269) (lf 128107132035269)) (node (lf 1117024664621465768) (lf 891802890870751244) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 43433863553039) (lf 837759151089598488) (lf 43433863553039) (lf 43433863553039)) (node (lf 3288719405) (lf 6420241642551826022428) (lf 3288719405) (lf 3288719405)) (node (lf 8191291231262545068174) (lf 107762944606228) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16711868599) (lf 891790796242960398) (lf 16711868599) (lf 16711868599))) (node (node (lf 118208171548823) (lf 954857689941966892) (lf 118208171548823) (lf 118208171548823)) (node (lf 16711622837) (lf 7527091324072197799966) (lf 16711622837) (lf 16711622837)) (node (lf 5973401625) (lf 1157533969039278148) (lf 5973401625) (lf 5973401625)) (node (lf 3514795) (lf 738672805616582678) (lf 3514795) (lf 3514795))) (node (node (lf 120958896832669) (lf 1080981569252753494) (lf 120958896832669) (lf 120958896832669)) (node (lf 1564861) (lf 9372026947921477763116) (lf 1564861) (lf 1564861)) (node (lf 14967070935) (lf 7231862342004387381256) (lf 14967070935) (lf 14967070935)) (node (lf 3260715) (lf 1062939679261081636) (lf 3260715) (lf 3260715)))) (node (node (node (lf 9597689991) (lf 3252619) (lf 9597689991) (lf 9597689991)) (node (lf 6789194545579406164104) (lf 6420178589958019465240) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 181425459003467) (lf 1157552656710696968) (lf 181425459003467) (lf 181425459003467)) (node (lf 132507057873069) (lf 909834881834975244) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7600842271574581174410) (lf 819744752848519196) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 16174686381) (lf 7527109337371195686940) (lf 16174686381) (lf 16174686381)) (node (lf 14027448521) (lf 909815645481811990) (lf 14027448521) (lf 14027448521)) (node (lf 17114833131) (lf 82466727706644) (lf 17114833131) (lf 17114833131))) (node (node (lf 84628054252200188107210772) (lf 1135002774548742190) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4094124085) (lf 8043681222930297585694) (lf 4094124085) (lf 4094124085)) (node (lf 16711884953) (lf 639585914816921608) (lf 16711884953) (lf 16711884953)) (node (lf 3457297) (lf 1062931982679687190) (lf 3457297) (lf 3457297))) (node (node (lf 8191075032088930599054) (lf 6420151563962208682000) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1613893) (lf 9371864823832450269238) (lf 1613893) (lf 1613893)) (node (lf 729169) (lf 7305793433487435923464) (lf 729169) (lf 729169)) (node (lf 3440961) (lf 7453367402570055188518) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9740205152083120300036) (lf 3539325) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 7315234853) (lf 8855220865286147522584) (lf 7315234853) (lf 7315234853)) (node (lf 59929625468997) (lf 10804936716) (lf 59929625468997) (lf 59929625468997)) (node (lf 201219084517422) (lf 909805195020632078) (lf 201219084517422) (lf 201219084517422))) (node (node (lf 792721505079378056) (lf 819744752982736926) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 33538661720085) (lf 9371927859933582409756) (lf 33538661720085) (lf 33538661720085)) (node (lf 14631485586) (lf 909815645750247450) (lf 14631485586) (lf 14631485586)) (node (lf 14020102025498287898684) (lf 891802890870751252) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 1270064576834289691) (lf 1135007172595253302) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 16980091061) (lf 7896026211044618059816) (lf 16980091061) (lf 16980091061)) (node (lf 6241869909) (lf 639585917232857096) (lf 6241869909) (lf 6241869909)) (node (lf 3326235) (lf 8707601877799440515098) (lf 3326235) (lf 3326235))) (node (node (lf 29140078370853) (lf 6715326490739862650896) (lf 29140078370853) (lf 29140078370853)) (node (lf 179225630408775) (lf 9150566947541339553850) (lf 179225630408775) (lf 179225630408775)) (node (lf 1777825) (lf 891790796242665484) (lf 1777825) (lf 1777825)) (node (lf 3424585) (lf 1044946171204288562) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13624369291) (lf 837759150552727568) (lf 13624369291) (lf 13624369291)) (node (lf 3154436111) (lf 6641539521041959993372) (lf 3154436111) (lf 3154436111)) (node (lf 44535523139599) (lf 882794047180668942) (lf 44535523139599) (lf 44535523139599)) (node (lf 9445818463007429755056) (lf 7453178238191565750286) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10182836931263069331460) (lf 900812295390167080) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 3825655861) (lf 9297933719155262193694) (lf 3825655861) (lf 3825655861)) (node (lf 14564384967) (lf 1157532867514368038) (lf 14564384967) (lf 14564384967)) (node (lf 2105593) (lf 1044942872669356052) (lf 2105593) (lf 2105593))) (node (node (lf 8043618172539944263818) (lf 927853684363739212) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12819325087) (lf 9372062974519473537064) (lf 12819325087) (lf 12819325087)) (node (lf 14832803997) (lf 6051207670890045292552) (lf 14832803997) (lf 14832803997)) (node (lf 3309861) (lf 7453376403172240179226) (lf 3309861) (lf 3309861))) (node (node (lf 161631833489447) (lf 7822194185559232315408) (lf 161631833489447) (lf 161631833489447)) (node (lf 48933166964745) (lf 9372026965513663807564) (lf 48933166964745) (lf 48933166964745)) (node (lf 66528037642281) (lf 747680004065902604) (lf 66528037642281) (lf 66528037642281)) (lf 3359067)))) (node (node (node (node (lf 1335443) (lf 3211631) (lf 1335443) (lf 1335443)) (node (lf 97318121824421) (lf 6862891440528599253016) (lf 97318121824421) (lf 97318121824421)) (node (lf 128106595131529) (lf 725164211529007112) (lf 128106595131529) (lf 128106595131529)) (node (lf 1941739) (lf 91262820859916) (lf 1941739) (lf 1941739))) (node (node (lf 87420906365067) (lf 954852741401444376) (lf 87420906365067) (lf 87420906365067)) (node (lf 3288703017) (lf 9297933718055750565916) (lf 3288703017) (lf 3288703017)) (node (lf 999912930287337614) (lf 141300800765972) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 139654621610198) (lf 7305793436785970806798) (lf 139654621610198) (lf 139654621610198))) (node (node (lf 6715326495144419672198) (lf 1116987276527599660) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9150418326558640242840) (lf 7379535385880762466334) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 8120901705) (lf 1062957275004371012) (lf 8120901705) (lf 8120901705)) (node (lf 3211529) (lf 8560027923010472411158) (lf 3211529) (lf 3211529))) (node (node (lf 52228882915351) (lf 1080983768276009050) (lf 52228882915351) (lf 52228882915351)) (node (lf 2105535) (lf 9371864819434403758126) (lf 2105535) (lf 2105535)) (node (lf 14967038159) (lf 8707601867903835865096) (lf 14967038159) (lf 14967038159)) (node (lf 3506477) (lf 8707745998485074772004) (lf 3506477) (lf 3506477)))) (node (node (node (lf 10134610055) (lf 3449251) (lf 10134610055) (lf 10134610055)) (node (lf 8560118009301034123400) (lf 7526983234382605828120) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 129207314784459) (lf 2214756364) (lf 129207314784459) (lf 129207314784459)) (node (lf 132507057627309) (lf 1044943972181000204) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 9346855575561) (lf 927831143905607708) (lf 9346855575561) (lf 9346855575561)) (node (lf 8855234388183685070992) (lf 8855274910680699322396) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16174948557) (lf 1157552657650221078) (lf 16174948557) (lf 16174948557)) (node (lf 17114685659) (lf 1044917583901540372) (lf 17114685659) (lf 17114685659))) (node (node (lf 972865490711134344) (lf 927840490224205876) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4094074925) (lf 7822347315643144585246) (lf 4094074925) (lf 4094074925)) (node (lf 12765570287955624935450) (lf 747672307484426248) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3277077) (lf 7453376400973216923670) (lf 3277077) (lf 3277077))) (node (node (lf 1318945) (lf 7895891089861657165840) (lf 1318945) (lf 1318945)) (node (lf 11953868503918762827780) (lf 9371927874227233570870) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 106390194915959185433296928) (lf 8560181037701221892104) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3547567) (lf 8560181054193896308774) (lf 3547567) (lf 3547567)))) (node (node (node (lf 110510650499207) (lf 3441023) (lf 110510650499207) (lf 110510650499207)) (node (lf 59926403915789) (lf 8043618169236979400728) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323595) (lf 127554154201100) (lf 130306155323595) (lf 130306155323595)) (node (lf 201219084238894) (lf 6051207674188580175886) (lf 201219084238894) (lf 201219084238894))) (node (node (lf 936845490254913672) (lf 927831144039825438) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 12685058213) (lf 6862945487022662680606) (lf 12685058213) (lf 12685058213)) (node (lf 1531274456747122756) (lf 882795697723179044) (lf 1531274456747122756) (lf 1531274456747122756)) (node (lf 16980484285) (lf 91262820859924) (lf 16980484285) (lf 16980484285))) (node (node (lf 120407194837147) (lf 963872585778118714) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564735) (lf 8855274917277769089064) (lf 1564735) (lf 1564735)) (node (lf 6241820749) (lf 8559928836122088685576) (lf 6241820749) (lf 6241820749)) (node (lf 3490077) (lf 7453232287984164061210) (lf 3490077) (lf 3490077))) (node (node (lf 1315075283132653572) (lf 7895918111459421437968) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 113812943986823) (lf 9298239979323086733370) (lf 113812943986823) (lf 113812943986823)) (node (lf 1925351) (lf 82464848642060) (lf 1925351) (lf 1925351)) (node (lf 3195211) (lf 8560181070686570725444) (lf 3195211) (lf 3195211)))) (node (node (node (lf 42332338626565) (lf 963859940119330832) (lf 42332338626565) (lf 42332338626565)) (node (lf 385039) (lf 7526983236581629083676) (lf 385039) (lf 385039)) (node (lf 43435743043599) (lf 1044913185855119374) (lf 43435743043599) (lf 43435743043599)) (node (lf 16711852213) (lf 7231862345302922264590) (lf 16711852213) (lf 16711852213))) (node (node (lf 1237015) (lf 981877088682983464) (lf 1237015) (lf 1237015)) (node (lf 3825639465) (lf 7379481342685233922078) (lf 3825639465) (lf 3825639465)) (node (lf 14564384919) (lf 909818392851595302) (lf 14564384919) (lf 14564384919)) (node (lf 3195139) (lf 1062958370958917652) (lf 3195139) (lf 3195139))) (node (node (lf 33537051025429) (lf 1080976071694614604) (lf 33537051025429) (lf 33537051025429)) (node (lf 17114325175) (lf 9371765739143089799212) (lf 17114325175) (lf 17114325175)) (node (lf 9298154428528259072156) (lf 7453160220494521352200) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3227943) (lf 8707773014585280905242) (lf 3227943) (lf 3227943))) (node (node (lf 127005875364007) (lf 7822203192758487072784) (lf 127005875364007) (lf 127005875364007)) (node (lf 99135164195684672269221896) (lf 9372026969911710318676) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1621361844068098088) (lf 909809593067159564) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3375457)))) (node (node (node (node (lf 2483101701) (lf 3342703) (lf 2483101701) (lf 2483101701)) (node (lf 97318121824393) (lf 7895909108658213191704) (lf 97318121824393) (lf 97318121824393)) (node (lf 8560226109437932765320) (lf 74775448141832) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 68727060930637) (lf 1044926379994693644) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 113810124972175) (lf 1116982327987077144) (lf 113810124972175) (lf 113810124972175)) (node (lf 7583703081) (lf 9297942725255005323292) (lf 7583703081) (lf 7583703081)) (node (lf 5436465169) (lf 725164212468531222) (lf 5436465169) (lf 5436465169)) (node (lf 2039929) (lf 7453376396575170412558) (lf 2039929) (lf 2039929))) (node (node (lf 7896026205551489900678) (lf 837765199141748782) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4094124059) (lf 7896044219945569435678) (lf 4094124059) (lf 4094124059)) (node (lf 14564384969) (lf 1157536168196784198) (lf 14564384969) (lf 14564384969)) (node (lf 3293453) (lf 7305658333195195957270) (lf 3293453) (lf 3293453))) (node (node (lf 86440483642843358226989070) (lf 1135039058432458864) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 2105533) (lf 8043618184630142189620) (lf 2105533) (lf 2105533)) (node (lf 14966972575) (lf 7453232278088559411208) (lf 14966972575) (lf 14966972575)) (node (lf 3424565) (lf 8707773020082839044132) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13356032135) (lf 3187075) (lf 13356032135) (lf 13356032135)) (node (lf 19998818348) (lf 8043492068447412797464) (lf 19998818348) (lf 19998818348)) (node (lf 1053962173263995018) (lf 88520752545804) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 1080994218401956012) (lf 1062977062656868364) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 26939175837705) (lf 1080953531236483100) (lf 26939175837705) (lf 26939175837705)) (node (lf 3959873587) (lf 8043681221830785957916) (lf 3959873587) (lf 3959873587)) (node (lf 16174948497) (lf 747686059164614682) (lf 16174948497) (lf 16174948497)) (node (lf 139654890078394) (lf 882790193923571732) (lf 139654890078394) (lf 139654890078394))) (node (node (lf 1269787) (lf 1080962877555081268) (lf 1269787) (lf 1269787)) (node (lf 8389107757) (lf 8855419026968287068190) (lf 8389107757) (lf 8389107757)) (node (lf 14967070923) (lf 909801896485683208) (lf 14967070923) (lf 14967070923)) (node (lf 3375385) (lf 8707773012386257649686) (lf 3375385) (lf 3375385))) (node (node (lf 270353) (lf 6420169578360718196752) (lf 270353) (lf 270353)) (node (lf 117111747322053) (lf 8855337977568157040698) (lf 117111747322053) (lf 117111747322053)) (node (lf 2105567) (lf 8707908112678497615880) (lf 2105567) (lf 2105567)) (node (lf 3293509) (lf 8707908129171172032550) (lf 3293509) (lf 3293509)))) (node (node (node (lf 110512261243017) (lf 734170311808974864) (lf 110512261243017) (lf 110512261243017)) (node (lf 103365905588388) (lf 9298059816646293913624) (lf 103365905588388) (lf 103365905588388)) (node (lf 130306155323589) (lf 141303082745868) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584194609) (lf 7305586271203111387150) (lf 7584194609) (lf 7584194609))) (node (node (lf 15944596496389) (lf 1116982328389730334) (lf 15944596496389) (lf 15944596496389)) (node (lf 30239992635415) (lf 6641602572536254922782) (lf 30239992635415) (lf 30239992635415)) (node (lf 1777877) (lf 1157552658589745188) (lf 1777877) (lf 1777877)) (node (lf 2089151) (lf 1044926379994693652) (lf 2089151) (lf 2089151))) (node (node (lf 120407060603019) (lf 1135009371618508858) (lf 120407060603019) (lf 120407060603019)) (node (lf 8523341883) (lf 9371864816135868874792) (lf 8523341883) (lf 8523341883)) (node (lf 6241755165) (lf 738665108095533064) (lf 6241755165) (lf 6241755165)) (node (lf 3440927) (lf 891797393312727066) (lf 3440927) (lf 3440927))) (node (node (lf 810742502202319010) (lf 9371657637358869921808) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 963883583378350214) (lf 9298077857433082495048) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 1908967) (lf 3355607052) (lf 1908967) (lf 1908967)) (node (lf 3342667) (lf 8560199086184591867974) (lf 3342667) (lf 3342667)))) (node (node (node (lf 42333143932933) (lf 1134996725959720976) (lf 42333143932933) (lf 42333143932933)) (node (lf 105015105872015) (lf 8043492070646436053020) (lf 105015105872015) (lf 105015105872015)) (node (lf 100948774286038799349235726) (lf 88520752545812) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 138555109834932) (lf 8707601871202370748430) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 47832447049751) (lf 1144006675268616232) (lf 47832447049751) (lf 47832447049751)) (node (lf 8120639529) (lf 8855220868584682405918) (lf 8120639529) (lf 8120639529)) (node (lf 14430036119) (lf 1157552658723962918) (lf 14430036119) (lf 14430036119)) (node (lf 3260675) (lf 6051225692985136201750) (lf 3260675) (lf 3260675))) (node (node (lf 85835946946058649289785356) (lf 963883580894396494) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 516153) (lf 7527172396562072010796) (lf 516153) (lf 516153)) (node (lf 8523604059) (lf 693629112761401352) (lf 8523604059) (lf 8523604059)) (node (lf 3408169) (lf 7305658340891777351716) (lf 3408169) (lf 3408169))) (node (node (lf 8486322024707295297670) (lf 8855274904083629555728) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119310502125765) (lf 9372081028500401651824) (lf 119310502125765) (lf 119310502125765)) (node (lf 132506789404873) (lf 84665750994956) (lf 132506789404873) (lf 132506789404873)) (lf 3490145)))) (node (node (node (node (lf 4630618117) (lf 3482023) (lf 4630618117) (lf 4630618117)) (node (lf 128104984289445) (lf 9297861658262689251352) (lf 128104984289445) (lf 128104984289445)) (node (lf 1663051) (lf 1157533965012746248) (lf 1663051) (lf 1663051)) (node (lf 1639378441600868428) (lf 111055640870924) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 113811198828687) (lf 756694358065217564) (lf 113811198828687) (lf 113811198828687)) (node (lf 11879702673) (lf 7896026204447548293148) (lf 11879702673) (lf 11879702673)) (node (lf 7583965257) (lf 882787994900373526) (lf 7583965257) (lf 7583965257)) (node (lf 2040041) (lf 8707773007988211138574) (lf 2040041) (lf 2040041))) (node (node (lf 31337759301653) (lf 963865988708352046) (lf 31337759301653) (lf 31337759301653)) (node (lf 12685107355) (lf 9297996769550045495326) (lf 12685107355) (lf 12685107355)) (node (lf 16711885013) (lf 1157552661139882058) (lf 16711885013) (lf 16711885013)) (node (lf 3293455) (lf 882787994900512790) (lf 3293455) (lf 3293455))) (node (node (lf 86441664369572614550765582) (lf 5756068777307456864272) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1450145) (lf 8043618185729653817398) (lf 1450145) (lf 1450145)) (node (lf 778321) (lf 891787497708077064) (lf 778321) (lf 778321)) (node (lf 3473723) (lf 909818389160411174) (lf 3473723) (lf 3473723)))) (node (node (node (lf 40133852274697) (lf 3416479) (lf 40133852274697) (lf 40133852274697)) (node (lf 3288702989) (lf 7895963151853741735960) (lf 3288702989) (lf 3288702989)) (node (lf 51132458688581) (lf 90162369667084) (lf 51132458688581) (lf 51132458688581)) (node (lf 8523751471) (lf 747675606019375118) (lf 8523751471) (lf 8523751471))) (node (node (lf 97316511015049) (lf 756694358199435294) (lf 97316511015049) (lf 97316511015049)) (node (lf 33538661834789) (lf 8043735265026314502172) (lf 33538661834789) (lf 33538661834789)) (node (lf 14631485652) (lf 882790193923629082) (lf 14631485652) (lf 14631485652)) (node (lf 2072701) (lf 1062934181702746132) (lf 2072701) (lf 2072701))) (node (node (lf 50031738740763) (lf 918834390481076278) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685107357) (lf 9298239963929923944478) (lf 12685107357) (lf 12685107357)) (node (lf 1794251) (lf 5534662808028219293704) (lf 1794251) (lf 1794251)) (node (lf 3490073) (lf 7231862351899992031258) (lf 3490073) (lf 3490073))) (node (node (lf 1319057) (lf 8043483056850111528976) (lf 1319057) (lf 1319057)) (node (lf 14228750533) (lf 8043735281518988918842) (lf 14228750533) (lf 14228750533)) (node (lf 2105565) (lf 738668406630367244) (lf 2105565) (lf 2105565)) (node (lf 3227975) (lf 1062957271447273522) (lf 3227975) (lf 3227975)))) (node (node (node (lf 900812294652502150) (lf 774708755769425936) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 129754989961380) (lf 9372026936926361485336) (lf 129754989961380) (lf 129754989961380)) (node (lf 1062970472298815690) (lf 738678859104550926) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1153054011597586640) (lf 6051225688587089690638) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 46732801155093) (lf 783718705078321192) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819292327) (lf 7600833264370896437278) (lf 12819292327) (lf 12819292327)) (node (lf 48934106488855) (lf 91268122558502) (lf 48934106488855) (lf 48934106488855)) (node (lf 1056889) (lf 111055640870932) (lf 1056889) (lf 1056889))) (node (node (lf 120407194820747) (lf 1080973872671359048) (lf 120407194820747) (lf 120407194820747)) (node (lf 4228243487) (lf 9371900844932887904296) (lf 4228243487) (lf 4228243487)) (node (lf 16980353243) (lf 891787497707831304) (lf 16980353243) (lf 16980353243)) (node (lf 3178789) (lf 7305793443383040573466) (lf 3178789) (lf 3178789))) (node (node (lf 1368103) (lf 6641602564839673528336) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 9298239987019668127816) (lf 1646665) (lf 1646665)) (node (lf 1892519) (lf 127550328307724) (lf 1892519) (lf 1892519)) (lf 3424597))) (node (node (node (lf 9887797121271134789636) (lf 774708756306296856) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 104465417232526) (lf 9371657643955939688476) (lf 104465417232526) (lf 104465417232526)) (node (lf 113813078204559) (lf 3355713556) (lf 113813078204559) (lf 113813078204559)) (node (lf 17114800359) (lf 7453232281387094294542) (lf 17114800359) (lf 17114800359))) (node (node (lf 87421443301523) (lf 837764099630121004) (lf 87421443301523) (lf 87421443301523)) (node (lf 12416639129) (lf 6862999530218191224862) (lf 12416639129) (lf 12416639129)) (node (lf 1777753) (lf 127554154201138) (lf 1777753) (lf 1777753)) (node (lf 3350935) (lf 7453178242589612261398) (lf 3350935) (lf 3350935))) (node (node (lf 103364831715482) (lf 1135020366734786638) (lf 103364831715482) (lf 103364831715482)) (node (lf 466993) (lf 9371864818334892130348) (lf 466993) (lf 466993)) (node (lf 6376054815) (lf 8559982879317617229832) (lf 6376054815) (lf 6376054815)) (node (lf 3522857) (lf 882795691481907236) (lf 3522857) (lf 3522857))) (node (node (lf 22542605918217) (lf 7822347307946563190800) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912455614601) (lf 108862456733766) (lf 114912455614601) (lf 114912455614601)) (node (lf 136905372803241) (lf 1044919782924828684) (lf 136905372803241) (lf 136905372803241)) (lf 3211625))))) (node (node (node (node (node (lf 1335431) (lf 3309933) (lf 1335431) (lf 1335431)) (node (lf 89462576903014139050622984) (lf 6420169582758764707864) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 114912455598217) (lf 88519813005320) (lf 114912455598217) (lf 114912455598217)) (node (lf 1080992019110232232) (lf 909817289648668684) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 43433863667727) (lf 900809545872900120) (lf 43433863667727) (lf 43433863667727)) (node (lf 3288719401) (lf 6862963500321660567580) (lf 3288719401) (lf 3288719401)) (node (lf 936862535504150670) (lf 107760797122580) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 17114652887) (lf 909805195020877838) (lf 17114652887) (lf 17114652887))) (node (node (lf 118209782161559) (lf 963864889196724268) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416524441) (lf 7600878300367170224158) (lf 12416524441) (lf 12416524441)) (node (lf 5973385289) (lf 909834887673495620) (lf 5973385289) (lf 5973385289)) (node (lf 3547567) (lf 7231862349700968775702) (lf 3547567) (lf 3547567))) (node (node (lf 1302559) (lf 1117010366271782998) (lf 1302559) (lf 1302559)) (node (lf 1564857) (lf 8043618181331607306286) (lf 1564857) (lf 1564857)) (node (lf 14967070927) (lf 7305649318299359805448) (lf 14967070927) (lf 14967070927)) (node (lf 3309867) (lf 7305793448880598712356) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10134560903) (lf 3375481) (lf 10134560903) (lf 10134560903)) (node (lf 8560118009301034123428) (lf 6641539518842936737816) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 181425459019851) (lf 1157554855733985288) (lf 181425459019851) (lf 181425459019851)) (node (lf 139104127639725) (lf 1044942872669356044) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7600842271574581174406) (lf 837759151358033948) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 11879653521) (lf 7822257242551085383708) (lf 11879653521) (lf 11879653521)) (node (lf 16174948559) (lf 909809596758573078) (lf 16174948559) (lf 16174948559)) (node (lf 17114833115) (lf 882787994900283412) (lf 17114833115) (lf 17114833115))) (node (node (lf 84628054252200188107210760) (lf 1144009973803499566) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4094124077) (lf 7600977379558972555294) (lf 4094124077) (lf 4094124077)) (node (lf 1794139) (lf 74768132964360) (lf 1794139) (lf 1794139)) (node (lf 3490065) (lf 7305793441184017317910) (lf 3490065) (lf 3490065))) (node (node (lf 8191210140627843104918) (lf 6641512492847125954576) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 46734412161093) (lf 7896134305132256542774) (lf 46734412161093) (lf 46734412161093)) (node (lf 1056857) (lf 7453367386077380771848) (lf 1056857) (lf 1056857)) (node (lf 3473729) (lf 8560172046994641551398) (lf 3473729) (lf 3473729)))) (node (node (node (lf 9740205152083657170948) (lf 3359103) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 4094009357) (lf 7600878297068635340824) (lf 4094009357) (lf 4094009357)) (node (lf 59928551661581) (lf 107762944606220) (lf 59928551661581) (lf 59928551661581)) (node (lf 201218144714798) (lf 1044913185855012878) (lf 201218144714798) (lf 201218144714798))) (node (node (lf 936836693155233928) (lf 837759151492251678) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 11363464596172608782372) (lf 9372026939125384740892) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 1744981) (lf 1044923634571608090) (lf 1744981) (lf 1744981)) (node (lf 2072813) (lf 909817289648668692) (lf 2072813) (lf 2072813))) (node (node (lf 87421711769747) (lf 1144014371850010678) (lf 87421711769747) (lf 87421711769747)) (node (lf 12684992669) (lf 9297978760649094119464) (lf 12684992669) (lf 12684992669)) (node (lf 6241869901) (lf 7231763262812585050120) (lf 6241869901) (lf 6241869901)) (node (lf 3391773) (lf 747682203894595610) (lf 3391773) (lf 3391773))) (node (node (lf 24741763391493) (lf 6862900443329807499280) (lf 24741763391493) (lf 24741763391493)) (node (lf 179226167279687) (lf 9298140900131284402234) (lf 179226167279687) (lf 179226167279687)) (node (lf 2105553) (lf 909805195020582924) (lf 2105553) (lf 2105553)) (node (lf 3490121) (lf 1062960569982206002) (lf 3490121) (lf 3490121)))) (node (node (node (lf 111061010333835) (lf 900809545336029200) (lf 111061010333835) (lf 111061010333835)) (node (lf 385063) (lf 6715326497336932417564) (lf 385063) (lf 385063)) (node (lf 5436465223) (lf 882783600947789838) (lf 5436465223) (lf 5436465223)) (node (lf 3031090) (lf 8559982882616152113166) (lf 3031090) (lf 3031090))) (node (node (lf 10182981046451145187332) (lf 918826693899681832) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 3825655849) (lf 9371720695450234617886) (lf 3825655849) (lf 3825655849)) (node (lf 1777879) (lf 891803996489564198) (lf 1777879) (lf 1777879)) (node (lf 2105585) (lf 1062957271447273492) (lf 2105585) (lf 2105585))) (node (node (lf 8043618171440365453450) (lf 954875282128011340) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 17114325179) (lf 9372080988917983051816) (lf 17114325179) (lf 17114325179)) (node (lf 16980353229) (lf 6124994647185017716744) (lf 16980353229) (lf 16980353229)) (node (lf 3326245) (lf 8560181047596826542106) (lf 3326245) (lf 3326245))) (node (node (lf 161631833538599) (lf 8043555114444149587984) (lf 161631833538599) (lf 161631833538599)) (node (lf 57729259986953) (lf 9372062994310682837068) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129453998121) (lf 82466727706636) (lf 62129453998121) (lf 62129453998121)) (lf 3391835)))) (node (node (node (node (lf 89070240874630) (lf 3244399) (lf 89070240874630) (lf 89070240874630)) (node (lf 101716168335525) (lf 7379400274593406222360) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107132035209) (lf 747672307484598280) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726091) (lf 882796790993436684) (lf 15906726091) (lf 15906726091))) (node (node (lf 96216999387275) (lf 963859940656201752) (lf 96216999387275) (lf 96216999387275)) (node (lf 3288702993) (lf 6862972507520915324956) (lf 3288702993) (lf 3288702993)) (node (lf 1712209) (lf 127554154201108) (lf 1712209) (lf 1712209)) (node (lf 139654621610166) (lf 7453367389375915655182) (lf 139654621610166) (lf 139654621610166))) (node (node (lf 7895918115861830975622) (lf 1135001675037114412) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1531963) (lf 7527109338470707314718) (lf 1531963) (lf 1531963)) (node (lf 5973286937) (lf 1157554859760517188) (lf 5973286937) (lf 5973286937)) (node (lf 3293449) (lf 8707601875600417259542) (lf 3293449) (lf 3293449))) (node (node (lf 34636696870927) (lf 1117012565295038554) (lf 34636696870927) (lf 34636696870927)) (node (lf 1548473) (lf 7822347324439237607470) (lf 1548473) (lf 1548473)) (node (lf 17114587351) (lf 747672308289945608) (lf 17114587351) (lf 17114587351)) (node (lf 3277107) (lf 7453376408669798318116) (lf 3277107) (lf 3277107)))) (node (node (node (lf 11208351879) (lf 3473785) (lf 11208351879) (lf 11208351879)) (node (lf 8560118009301034107016) (lf 7600770210677578252312) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 129207314800843) (lf 10804690956) (lf 129207314800843) (lf 129207314800843)) (node (lf 139104127393965) (lf 1062958370958917644) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 26939175854093) (lf 954852741669879836) (lf 26939175854093) (lf 26939175854093)) (node (lf 32439284441139) (lf 9150422815860589019164) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027432081) (lf 1062938032812687382) (lf 14027432081) (lf 14027432081)) (node (lf 17114554555) (lf 738675003700232212) (lf 17114554555) (lf 17114554555))) (node (node (lf 972878685320454294) (lf 954862087988478004) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 4094074909) (lf 7896134291938117009438) (lf 4094074909) (lf 4094074909)) (node (lf 12765570287955624935450) (lf 74770146230280) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3293461) (lf 8560181045397803286550) (lf 3293461) (lf 3293461))) (node (node (lf 270367) (lf 9297843639466133225488) (lf 270367) (lf 270367)) (node (lf 1459208065542299652) (lf 9372026953419035902006) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 1827037) (lf 8707754990291166740488) (lf 1827037) (lf 1827037)) (node (lf 3178821) (lf 8707755006783841157158) (lf 3178821) (lf 3178821)))) (node (node (node (lf 92919001391241) (lf 3473791) (lf 92919001391241) (lf 92919001391241)) (node (lf 90673421238059478307602444) (lf 8855274908481676066840) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 121509793849541) (lf 141302814277644) (lf 121509793849541) (lf 121509793849541)) (node (lf 1974385) (lf 6124994650483552600078) (lf 1974385) (lf 1974385))) (node (node (lf 10403111059) (lf 963859941058854942) (lf 10403111059) (lf 10403111059)) (node (lf 103366442524836) (lf 7895963155152276619294) (lf 103366442524836) (lf 103366442524836)) (node (lf 1531274456747122708) (lf 909817289648668705) (lf 1531274456747122708) (lf 1531274456747122708)) (node (lf 2089087) (lf 882796790993436692) (lf 2089087) (lf 2089087))) (node (node (lf 102814874558611) (lf 981886984287633466) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228341815) (lf 7527172394363048755240) (lf 4228341815) (lf 4228341815)) (node (lf 8389369941) (lf 8707502788712033533960) (lf 8389369941) (lf 8389369941)) (node (lf 3522845) (lf 8560036932408750424090) (lf 3522845) (lf 3522845))) (node (node (lf 1315079681179164676) (lf 8043492064049366286352) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 127008023060679) (lf 9372026955618059157562) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892515) (lf 84664140333068) (lf 1892515) (lf 1892515)) (node (lf 3244363) (lf 8707755023276515573828) (lf 3244363) (lf 3244363)))) (node (node (node (lf 24740957921293) (lf 981874338628845584) (lf 24740957921293) (lf 24740957921293)) (node (lf 3154436111) (lf 7600770212876601507868) (lf 3154436111) (lf 3154436111)) (node (lf 5302214671) (lf 1044913187533422606) (lf 5302214671) (lf 5302214671)) (node (lf 16980287669) (lf 7305649321597894688782) (lf 16980287669) (lf 16980287669))) (node (node (lf 30238650343447) (lf 1080956280485314600) (lf 30238650343447) (lf 30238650343447)) (node (lf 3825639449) (lf 7600842271570151194654) (lf 3825639449) (lf 3825639449)) (node (lf 14967038151) (lf 1157536166049300518) (lf 14967038151) (lf 14967038151)) (node (lf 3219847) (lf 1044946171204288532) (lf 3219847) (lf 3219847))) (node (node (lf 51129237069845) (lf 1117004868713644108) (lf 51129237069845) (lf 51129237069845)) (node (lf 12819226783) (lf 7527109346167288709164) (lf 12819226783) (lf 12819226783)) (node (lf 1826911) (lf 8559964864919107715080) (lf 1826911) (lf 1826911)) (node (lf 3260711) (lf 8707908122574102265882) (lf 3260711) (lf 3260711))) (node (node (lf 8486322024707362447522) (lf 7896026197850478526480) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 99135754527527676485877768) (lf 9372026971011221946454) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1621357445551554600) (lf 1062931982679457804) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3408225)))) (node (node (node (node (lf 4630585349) (lf 3408241) (lf 4630585349) (lf 4630585349)) (node (lf 128105521160359) (lf 8043483061248158040088) (lf 128105521160359) (lf 128105521160359)) (node (lf 8560262138234951729288) (lf 882794046778015752) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 68727060930605) (lf 1062940778772611084) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 113811198713999) (lf 1134996726496591896) (lf 113811198713999) (lf 113811198713999)) (node (lf 7583703057) (lf 6862999529118679597084) (lf 7583703057) (lf 7583703057)) (node (lf 5436448841) (lf 738678859641421846) (lf 5436448841) (lf 5436448841)) (node (lf 1693423836756377656) (lf 8560181040999756775438) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 7896026205551422750854) (lf 900815593925050414) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4228341811) (lf 8043618172535514284062) (lf 4228341811) (lf 4228341811)) (node (lf 16711885015) (lf 1157552660871446598) (lf 16711885015) (lf 16711885015)) (node (lf 3326221) (lf 7453232285785140805654) (lf 3326221) (lf 3326221))) (node (node (lf 86441664234464075638292494) (lf 1144046257687216240) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1515697) (lf 8855274923874838855732) (lf 1515697) (lf 1515697)) (node (lf 17114587295) (lf 8560036922513145774088) (lf 17114587295) (lf 17114587295)) (node (lf 3359031) (lf 8707908128071660404772) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (node (lf 19998916652) (lf 8855148807692109463576) (lf 19998916652) (lf 19998916652)) (node (lf 1053962173398212746) (lf 141297310679052) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1135037413930401964) (lf 675618010907705358) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 82209907429036952849072140) (lf 1116982328255512604) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1378133375436881971) (lf 8043699236229295472668) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 8855378520966094717072) (lf 84665751052314) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 139654889947322) (lf 891797393312530452) (lf 139654889947322) (lf 139654889947322))) (node (node (lf 32437673631771) (lf 1116991674574110772) (lf 32437673631771) (lf 32437673631771)) (node (lf 8389107741) (lf 9150566932148176764958) (lf 8389107741) (lf 8389107741)) (node (lf 1827035) (lf 1044909887320064008) (lf 1827035) (lf 1827035)) (node (lf 3408153) (lf 8707908120375079010326) (lf 3408153) (lf 3408153))) (node (node (lf 1319071) (lf 6715317483540607893520) (lf 1319071) (lf 1319071)) (node (lf 116561924391109) (lf 8043699252721969889338) (lf 116561924391109) (lf 116561924391109)) (node (lf 1826977) (lf 78066667864076) (lf 1826977) (lf 1826977)) (node (lf 3342661) (lf 891820483057057842) (lf 3342661) (lf 3342661)))) (node (node (node (lf 756688309946753158) (lf 734172510832263184) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1062952877965025444) (lf 9371846792941266337816) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 8707854109071898132676) (lf 88520215658510) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 111225898279994892218925104) (lf 7453160223793056235534) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 29139004497941) (lf 1134996726899245086) (lf 29139004497941) (lf 29139004497941)) (node (lf 11437260579666835947542) (lf 6862963501421172195358) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 1810645) (lf 1062939679260966945) (lf 1810645) (lf 1810645)) (node (lf 2105473) (lf 1062940778772611092) (lf 2105473) (lf 2105473))) (node (node (lf 120409073885339) (lf 918844286085726280) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228309039) (lf 7822347321140702724136) (lf 4228309039) (lf 4228309039)) (node (lf 8389369885) (lf 747672307484491784) (lf 8389369885) (lf 8389369885)) (node (lf 3473695) (lf 909811792090644506) (lf 3473695) (lf 3473695))) (node (node (lf 94569275629730) (lf 6420223621556246741008) (lf 94569275629730) (lf 94569275629730)) (node (lf 1035941177416278150) (lf 9371864833728054919240) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 15638257863) (lf 107756703088652) (lf 15638257863) (lf 15638257863)) (node (lf 3490125) (lf 8707773038774536716358) (lf 3490125) (lf 3490125)))) (node (node (node (lf 42334217805837) (lf 734172511369134104) (lf 42334217805837) (lf 42334217805837)) (node (lf 855780697969049742) (lf 8855148809891132719132) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 114912858300559) (lf 88521021014036) (lf 114912858300559) (lf 114912858300559)) (node (lf 16644735156) (lf 747675606824828942) (lf 16644735156) (lf 16644735156))) (node (node (lf 1252030385236410391) (lf 783720904101576748) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 8120639513) (lf 9150368773764572102686) (lf 8120639513) (lf 8120639513)) (node (lf 1761431) (lf 1157554857747251238) (lf 1761431) (lf 1761431)) (node (lf 3293443) (lf 6125012669280108625942) (lf 3293443) (lf 3293443))) (node (node (lf 85837127663781805736280084) (lf 981897979403911246) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516145) (lf 9298059827641410191404) (lf 516145) (lf 516145)) (node (lf 6376087583) (lf 7231817306008113594376) (lf 6376087583) (lf 6376087583)) (node (lf 3424553) (lf 7453232293481722200100) (lf 3424553) (lf 3424553))) (node (node (lf 1384489) (lf 7600959357463881646096) (lf 1384489) (lf 1384489)) (node (lf 128106595147973) (lf 88519813898248) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789404841) (lf 882790193923571724) (lf 132506789404841) (lf 132506789404841)) (lf 3514795)))) (node (node (node (node (lf 2483200005) (lf 3506545) (lf 2483200005) (lf 2483200005)) (node (lf 101716168319113) (lf 9371648634557661675544) (lf 101716168319113) (lf 101716168319113)) (node (lf 50033081294923) (lf 909815644542287880) (lf 50033081294923) (lf 50033081294923)) (node (lf 1639378441600868396) (lf 127550328553484) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 6420178585566483398790) (lf 774708756574732316) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16174686383) (lf 8043600157037493141532) (lf 16174686383) (lf 16174686383)) (node (lf 5436416017) (lf 882794047717539862) (lf 5436416017) (lf 5436416017)) (node (lf 2040025) (lf 8707908115977032499214) (lf 2040025) (lf 2040025))) (node (node (lf 48929945346069) (lf 981880387217866798) (lf 48929945346069) (lf 48929945346069)) (node (lf 12819325083) (lf 9371783745845017919518) (lf 12819325083) (lf 12819325083)) (node (lf 14564368537) (lf 1062960573539254346) (lf 14564368537) (lf 14564368537)) (node (lf 3375377) (lf 891795194289471510) (lf 3375377) (lf 3375377))) (node (node (lf 87421577519247) (lf 5829855753602429288464) (lf 87421577519247) (lf 87421577519247)) (node (lf 2105521) (lf 8855274924974350483510) (lf 2105521) (lf 2105521)) (node (lf 778273) (lf 909801896485994504) (lf 778273) (lf 778273)) (node (lf 3350935) (lf 1044926379994791974) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40134926016521) (lf 3441021) (lf 40134926016521) (lf 40134926016521)) (node (lf 7315267629) (lf 9297915701458217795608) (lf 7315267629) (lf 7315267629)) (node (lf 59928551710789) (lf 90170758299660) (lf 59928551710789) (lf 59928551710789)) (node (lf 7583948847) (lf 78068681179150) (lf 7583948847) (lf 7583948847))) (node (node (lf 114908697059465) (lf 774708756708950046) (lf 114908697059465) (lf 114908697059465)) (node (lf 33538661834773) (lf 8855419025868775440412) (lf 33538661834773) (lf 33538661834773)) (node (lf 119861130461330) (lf 882794047985975322) (lf 119861130461330) (lf 119861130461330)) (node (lf 1711438235534458972) (lf 747687700647411732) (lf 1711438235534458972) (lf 1711438235534458972))) (node (node (lf 1270046982769180699) (lf 927841589735833654) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 16980091067) (lf 9372026940224896368670) (lf 16980091067) (lf 16980091067)) (node (lf 14698504347) (lf 5682236760618164142088) (lf 14698504347) (lf 14698504347)) (node (lf 3522841) (lf 7305649328194964455450) (lf 3522841) (lf 3522841))) (node (node (lf 1351843) (lf 9371648630159615164432) (lf 1351843) (lf 1351843)) (node (lf 1630279) (lf 8855392020763685584954) (lf 1630279) (lf 1630279)) (node (lf 1810593) (lf 747675606019325964) (lf 1810593) (lf 1810593)) (node (lf 3260743) (lf 909835981346619442) (lf 3260743) (lf 3260743)))) (node (node (node (lf 900812294652559497) (lf 783715955024183312) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1062952877965025444) (lf 6198817663272125448220) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1062970472097464516) (lf 747686058359308302) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1153054011597586608) (lf 693632411296284686) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 29139004465157) (lf 810740302842593320) (lf 29139004465157) (lf 29139004465157)) (node (lf 12282290327) (lf 7895981169550786134046) (lf 12282290327) (lf 12282290327)) (node (lf 52232641372183) (lf 882796790993436705) (lf 52232641372183) (lf 52232641372183)) (node (lf 1056881) (lf 127550328553492) (lf 1056881) (lf 1056881))) (node (node (lf 120409073901723) (lf 1117002669690388552) (lf 120409073901723) (lf 120409073901723)) (node (lf 8523341855) (lf 9298122875837170237480) (lf 8523341855) (lf 8523341855)) (node (lf 14832853149) (lf 909801896485748744) (lf 14832853149) (lf 14832853149)) (node (lf 3195173) (lf 7453367395972985421850) (lf 3195173) (lf 3195173))) (node (node (lf 30239724216359) (lf 6862963493724590800912) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535120453701) (lf 9372026963314640552008) (lf 44535120453701) (lf 44535120453701)) (node (lf 15503777959) (lf 129749619998732) (lf 15503777959) (lf 15503777959)) (lf 3539285))) (node (node (node (lf 1171471) (lf 783715955561054232) (lf 1171471) (lf 1171471)) (node (lf 855780697969049742) (lf 6420223628153316507676) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 122609439694991) (lf 10804936724) (lf 122609439694991) (lf 122609439694991)) (node (lf 17114800343) (lf 8560036925811680657422) (lf 17114800343) (lf 17114800343))) (node (node (lf 100615582834835) (lf 900814494413422636) (lf 100615582834835) (lf 100615582834835)) (node (lf 16711622839) (lf 8043591150937750011934) (lf 16711622839) (lf 16711622839)) (node (lf 5973401685) (lf 129749620244513) (lf 5973401685) (lf 5973401685)) (node (lf 3416479) (lf 8559982887014198624278) (lf 3416479) (lf 3416479))) (node (node (lf 120957017759898) (lf 1144027565989544014) (lf 120957017759898) (lf 120957017759898)) (node (lf 466977) (lf 8855364991469339918380) (lf 466977) (lf 466977)) (node (lf 8523604047) (lf 8707556831907562078216) (lf 8523604047) (lf 8523604047)) (node (lf 3162411) (lf 891802890870865956) (lf 3162411) (lf 3162411))) (node (node (lf 57727112241189) (lf 9371900831738748370960) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107668906183) (lf 88519812939784) (lf 128107668906183) (lf 128107668906183)) (node (lf 132506789159081) (lf 1062934181702746124) (lf 132506789159081) (lf 132506789159081)) (lf 3309929))))))
set_option maxRecDepth 524288 in
private def p30593 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17945a481cb0dc60e7c1ca825f21f3074c33d50f78dc61b845d986e503961b9c5d7839f072a315430b867b16da43c60e9825e9a33072c37086e7175e1b8c5d985c70b7a346430a8ba521e643c423050f58dc21b945d885c307420e6c17b90f902662922879c6e50dc619c268cc1cb0dc21b945d886e7175e1b5c6138d23081a43cc87a88190e0220ac87c8d191756142434d4d198dc21b945d881cb184e43e46918403081a1b9c5d790f321ea206438087771a1e34641ee84c721ee140c2888a4900aa2d24105802321ff0f1c87ec3b121f7402c3dc50f985ea0bdc5a48055149143de0e58c271a46103437086e7175e43cc87a88190e0220ac3728bb10dae1a6a87ac1cb0dc21b9c5d786d70b8e16f432b849908c22e92879c295052e2d2402989f0a1e3072c37086e7175e1b8c5d983b5174a1854613840d1a4543be14b84a10cad43b619886c4a1d7061455050e3907a20ea0e5c1cb038640920e5c6e10dce2ebc0e58b49052a1b945d882f521c6184c36b85c307420e6c875869b0b4a144432b8a49103204cc38080370eee082a814d0290c0943ae37086e7175e0a543728bb105ea438c30986d70b8e0e841cf882b105e1c0438188190ef2195c10584a1006e03344f850df8046437c1d950e9857219ca86fc7b7207e07420e5c6e70dc6437c31884390c6608ec87186e1128e1b940fb86710ce6174c26384d90572074c2ea81ca8ecf415c0f241cb99aa342c648801f0ece072a828c7650f6b1fac3da47678ece41441d950e3a1be1b843728bb10dce2ebc4a386e30b8e170c2f085e50bc62d245d186330c6219c487183b50821439e03f827ca1cb1c1c39f50e38dca1b8c1cf839b0ba619cc2ef90e183a6089a86fc6e50b9a1b843474cd998aa090c66c50dd8b860e841cd812f004e04ca86dc5bd07420e540c250d98236435e00080470e161ba2822c7690e1720d438547738ee641141e350d589ea0f6a869c0d300c2003a868c6e10b26172a867c55f02aa060a866c36502b606a2851d0a121452a36866832b064e2a32866ca87066a2ac2865c6dd0a0615c42d650c987061a6484087a4a16b12ac85a50c7871a16d40d450c582a6053c00750c389d6122a860c6d90a8a1c2285fc343037205440c041658372157c0b250bd86d20a6c0f48276908f211c4248838a17706e419e83610745426e1b4909a9fbb0e5c1c38fdca17302140418a24a16f0ce419050b5876a104a858c1d3059d05962c385ca82c705940048162a13f12942c390b1213e172c214851b077942ce1da856108b119963738664a16315642ad83bca15f28bc0408a42a15b1e8c1c150ab8ca2191a3c4c789208a0f12854c0f5148d429e13281e2a13f129484f85ca971703b401b812a964310a422e4aed964202140418aec96432c840408b8aa14b146428f84c0a147089411785d903e942860df81c10449427e1fa8484a13b1c1c3fc509b83d20b825b2c6d90dba2d92840c70110551fd62d68747107a1fba0bad08102e91f5e0dc856903051e3641e87da8e0b1c143fa85ac8e1316b43f68709108e1b42224c5530c36093c224878d0fee1f5a84cc849108d1e4e41e8792a12f1bfc41486968e8320943a050958c1a18da849c60d212317742e9508f8c1a18d2620cc41187e0e8a846c2a10682074c12a4795905a1e52845c5d90ba542262ef85d2825706ec09541a3836e068a843c60d0ba542162e686baa10711bc21350818e9a0e0c38287a8a0ff0d84190507d89b2130a83dc4390849405e2119017046d04c60dd81308e331c6441b87cca0f31db483bc8250e3541d61e290738f761bbc3e684228f3321243cc50718db6155c1c1817b0f4641be41e8746a0db0e0c40d881d0f4d1f8642487e08fb321243ec506b8efe200e41a8802a0d3405c212506784ca407c3c08234a0cb08d43bf86eb1006188a831c6eb100618725c9c5db0d212e463b7873390221cca5c6c6e70dc61b845c98b910c2a2e32820d04107891f063f587c0a0c3408c213505fa09e08e2378c6f1000141761328238a0b70094050505983c6073c82bc75d0ed1415600c81430002414e81087408dfb1bf43c450518dfa1eda827c7870df3000437bc6f90ded413621390170471412e21390110789412637e8772a08f1dcc1e490458dfa1f0a821c8370e3141063e087eb0ee11f3e41287ce8f07008c0e846f38f0607343798760a07f1bf43b3503d848a40ee0e890398eba1dfa81bc16b003201f27fdc0011ff60742395c8350e55050e0b58142a06b009c007503384ce08d2818c4db0d1940be13781e6a05b1b94370839b071a1a3434784f705c140ae0b5801901d540a637386e50b8e170c2eb84130c15409e26c86708ebb20d43ae50258dca1b8c1cd8395059e19ca388c8350e211e3e408878ea04700043e79021904a1bc280fcfe303c5407601181cca0371f4c2135019a01a0eba80bc7870fa71fac3e95015884e404e1e490119fe61f32807c425076640363e5900b906a1eba804c6e50dc213cc346500789b20ef2802c4b90ce1400e1da8456a00300b40074fff839e3ff60008ffb8eba20d43744ff9887e0eca7fbcfe504711dae377876b03cd3fd63c382389fe720dc3dd4ff1904a1e0a7f7c1e70de61db27f6c4f509893fae1338fe99fbe3f9e0f38fe58f023f8e41b876a9fc311ac1e44fdf84ce08e27eec1c104ed) (ReplayFast.packedGroup 6 0x14f430886b28f4704bc52e44498dc21b9c1c685b5016603b41d081a7167e03c425c8bee85d70cdc2ab86c1032b425c41d41818baa174a059c0b30dfe20ec37186e10dce2fd419b85570dae1b0207ec4d908c102ce37186e10dce2fd419b81b10dca2fcc36b85c70b860e841cf8737105202cc5cd80fd14ba144417b8127024a00dc06c80cd17da280401d803d16c62f7c0c081c303a62e14037819516aa106a0cac28f074a0ed4138849b0891060636b839f07362d5411740fd8b860e841cd812f10521b8437286e717e61b5c2e383a1073e06045f7850301fa28040668947009e2d8c17a869881fb1b8437286e717e606045f780b317362e8c0ca82f501fa2d8a0cac6e10dce06045f788290dc21b943738bf30a062e6207ec3a10736170c099803721ba1b8437286e717e6140c3f787210dc62fd42ab81b1132e1b5c02a8bdf093e16b486580b90afa2fc403f8b3f01fa431c0ae800e83031b8437387a30dc62fd419b81b10dca2fcc36b8105020e2cfc0c082eb06b20e0c37086e701662e6c3a981b10dca2fcc2e385c307420e7c1cd813316da2e8c500804f0192251c305807f1922313c0b5819497471b9c3708293051e2d8c8468b8496db1b9c370805100aa28041498b6281671e8c3a987370dc61b843738bf5066e06c43728bf30dae171c1d0839f05e22db452e8ba30b36140c2868bef17be2ae40828107167e06041ac8383033a01fc0648a0101661b9c37085c307360ddc14980af16c6067402a8b3f020a04c2059c6e10dce1b945f98ba30a1a2f7c2818bef0b361cdc5b68a5d05e21e8c3a986e317ea0cdc0d886d7186e04140838b3f03020d641c1819d052602cc5b1805518052e8e37086e70dca2fcc178882917331b5c34b4947809e01444a34b6d85e206c428880d7024920763f88b6c8ef320743bc4b8d8dca1b8c8134739905a1ce23d2c7a507052df62eb85d28f171e2c41e872096db154c2d64b558bc21a625a9c1b3025202ec5a4c739105a1c8a3cbc8490f2d2ae62e183a1073604ba550c7f502f12966418873d8fee1cf240dc063103527c668b846b1a39206e017800e83c3206c0f08d0507ce342a4a3c6e70dc2251c2f189f0928f1b9c370894717bd1c963a887ec8e071c0c392475190921d42524c21103b127ee4fd86e50dc2176c34749fb8dca1b841cd838d05c2176c27d868c903707841f5881a93e317a45b141d9837e07624a3c5e516a520ae2d6869b21021fc240dc3e31a2d205e37386e50b8e170c1cf839b044a104c2ec86028fb710341dc47af8dce1b942ec82190c090f36383872884e30e7c13886e1079a1b8c5f486e717ca0e5412f8b7d0c2e33623bec02705c11bae35a86b30cf71504190429187061e94380882b0d2d09c61e6839f072a096c37086e517ce1b9c5f282710bc62f5c2f28b55052227ec1e686e317d216f41d0839516fa185c62a806f030a2ae2148c5c707420e7c02980cc84e319ec37786e103861b945f386e70b7a0e841ca818515720a445aa860b05ea1b843718be9072a16f41d0818515720cdc2ab81b10b860e6c37589fb04e200dc01d813314b109c637386e117ca128414a86e317d21b5c1cf838d04161dd43bb86ff0e0220ec39187a50d8a02e41c1807f04e209fc5c646eb8dce1b845f282950dca2f9c36b85c707420e7c066803700a2082c52c87790a221c0c417869a85231b843758b990cf60f343718be90dce2f942e383a1073e074c1118b7d019a0a444fd46ef8dce1b942ec82130c091bae37286e321d119ee1ca83cd073e1b843738be50dc62fa4691861704b62df2215c3af20a207321e6c6e30dce183431843ad8e06206a148c61700de31520f0cc1d18320f8461241cb8e0e1df20c0c6e10dce2ebc3728bb103c22e8c2f1850d093a1b8c5d989470dae170c2de83a107360e5433981cb16da0a4430b83350cae205c40c86ff0e0220ec41586c50d36155c2a482f715422eb45248181217e04cc09781552069072e0e586e50dc61b9c0f086730c160e6c1ca90b083971b843738baf0dca2ec40f08ba30bc61b8c5d981cb1a46185c5b6839f072a096a0f0c6e103c22e9433d80370b8e0e841cf80cd21ee27c20f0c67b006e1b9c37285c70b86078487983b52052106a0f0c67b006e072c37085c70b8616f41d0839b072a1f6c0f085e108360ed45d58c271925078687981cb0fb6348c2fc81f7087219ec01b83dd0dc2251c2e385c30b7a0e841cd84c7076a42d46878457002e0eb43d787b10dd61bbc3b4870d03c2324c0998a490236174c658842b21a9078633d83dd03961b840188035079a01146398cf7175202140f047db8396171c2de84610dc21b8c5d990f50cf600dc3728bb10dae170c2de83a107360e541d283b5175614242a78b490bc21a6c41486ff0fb61344613c133149203648754b498dc61b845d983b50dca1b9c5d7867b006e185c5b6839f073643e4117467b83961b843728bb10dce2ebc3718bb30b8e170c1cf839b1a3217842f28b4921b6309c20d822f0c2e18545b68ba503a60ed433d50db8dc21b9c5d786e5176234642f28b4900a627c486d8ba521ef1b843738baf0dc62ecc30a81cb073e0e5462a807304b62db286dc6e10dce2ebc3728bb11a3217945a4805313e2072c2e385bd08c20ed487b910116da01bc86d8aa0a207019400751018dc21b9c5d786e51762)) (q (ReplayFast.packedGroup 6 0x446600f8ecea22f1d748365115a1d60eba889c0130de9444625386608c3f1af430f510f8ca217ba886c6eb0f0d1c5e38b87b6a21740642115109853a09e2883c6fd046944161fc83baa2030fcc1eb506d83fa41b287ec26d046943e625183b8878711ac1e150f7802a1be287ac03100663932879c759070543be2938426a1db42044264fe79fce08d2806d00d084543ae8058000a1d3149c21250dd848a074286dc265046943561f383c6a19f07dc0eb50cd83ee07ca865c3eb1af1431e10881d4a02711b480984229493292410882cd03e207cc1b483a2a1831ccc37a50b980261bea18ec31d217142fe165820f03b142e618f83a2a16b15ac1a58184a167438c36050b1841a07c2857c0130df1427621f8017075d41c61229070a1370f8c1e350979aca005c7834bd797ae0f5a838c20320db00540e65069a0520732820c1f503e609840fb9040a0a7098411a50418de608d281ac0ad00221bc4389807aa05b08d4814c1f704c207c25ccc35d1731400635e864f0c392f7e12584430c452f5e2318422975b01840679000970b108c562c3dd08720ee2424c6ed1fe60f1a41ec1bf0ba520de1fc883580560162416c4430845209623683c882eb06c40ba482386aa4302408c49f17bd0bae36d82ea900b0bec84d47fd836241c23fdd0b9215d1fde2858ac48d371b7434d47eb83662e123e3c6db17591eb636e90ec8d331b7434c4179836205e20bbc1b102ed1b4636c86d08d2f1b7434b40bb836a02ea05bc1b5016d195e36f8656825306cc094412583660492093c1b3024d1b0636d86c08d7f1b6c35f46c38db61b0a3a7c7ad0e9d1e7e3fb87c68eb31fdc3ac46fb8f3e1bea3a2c79f0e891c5e3cf87168e5f1fac39747158fd61c52387c7eb0e1d199e41686668fc720b43f147dd905a1f723e2c82d0f891f9e41e87e68f3720f43cd47e590921f923a1c8110e851cb6408872c8ff320944024713904a1c4a3f9c8370ff91c3641b870c8fe320d43fd46679046199a2d6c7f90b591fbe3f985ac8fdb1fc42d647a98fde16b23d3c7ed0b590e0e3d483828dd31e9c1c140018dd2000237dc6fb00011bb63768000832f06bc0cb4199835e06620cdc1af033502e60da80b8833b06bc0ce449d893a2f5a5e4c1bd17912ec60de8bb096c706ec5b146c586621b12559c1b51565409e36f90eea04300cc86a50098372433a7f7c1b721993fb625590b2819b06f406640c7837a031a062c1bd018903260de80c882ff06e40bf417d837205f20c1c1b9030506ae0db81aa834f06dc0d346638dce198a330c6e70cc1197e373865e8cbb1b9c32e4133837604ca096c1bb025904be0dd812e83e307040f841f3838207ca0fac1c103e907be0e081ee83af06fc0eb41d5837e07520edc1bf03b506960db81a4835306dc0d440cb837a032a5d4c1bb17511f5e1a387d68eef20b43bb4d198d7a1ae23d5c3830b5a42743d547a187060c6c3cc87a0891b1e841c1448787061eb43d54281891a16cc243427b84f60e2414048178dde19ec37386e50c0a1ebc40b4d179fe61d7a37ac6f50001336687e83c499ab008c1d84cb187ce2d5238ec67b20591bae3f5871c871b1b8c3708395071a1baa648c20103c931ce01183b298ab0f24627cff30f0130de1e48647184f203c3de4c25a082079a407c825101d30760f386f780021bdc3b8467b871a1b842e686e30d6a1acc1ca867a98333fbc4074c0387921eee00087bb106e1bb2406c83710192fd682381e697e72a1c03889de97e30f841d74befa0d208da059c6410c7e02ca4fcc9e913f2021c4e44bed8bba09fa5f4c3cb07712bb65ea8b750c2e2f424fbcaed13ed2f9e0c48be581161c6e00090210e352b160d880d905e604a239fcac50e7d2f7e01e828f00de2d4a5ebc6df052a179c32b4bc98546032220bc64708461f4c40940cb896a0aac0654415882a170420b4bb38956156c2e54bb1896603220c2c1b903092ebe151825a975b0cdc3614bab8ea21cd25d4c10705fa2d8a5d2c5af0b6611725d1c5150b1a12942e54b9b8bf617f402d4b99835e124404387258b5a1c940ce4b858a0a03c4092417b836a01c42aa817a96db0e4c1c884af01991b1636d854f0d8904fe0009053027d2d8e28c812e96ab1dcc0f24b3f85ea082a563c5db20111ca63948ac58f5a1f2255cc81f0e4f1fdc3934ab3852e128405b4a5d971a104a500c6e50dc217543464947971a10423d1c24519a91d6e27a810e8e9b0fe41dc469b83660bdc288812514b21a6a3a3c8430e0f1fdc3a6470187f201721d0c3a1158a2acc09e8a7c87430e8458f813917911bfe1da84608daf03447f645098e0e1d6a224d06d0cad0e8609d8137167506561fc805881671b8437383a10b7a0e540598185158d02ce41d86e30dc21b9c5fa83370aae1b945f986d70b8e16f40598a5d0a220bdc2248271032a1172224c1b10dc61b843738bf50aae0cdc2848bed08921bfc0bc839f072a01dc5c2825b0dc21b9c3718bf50aae0cdc0598a5d0dca2fcc28882f70dae065630981950d891bfe3a386ff10521b8437380b314ba1b945f9851105ee2e62059c0b301da2ae2224c0b301da1b9c37085c30b6a0e841cd838d026a069c59f813917e211243d14509816603b437186e10dce2fd419b85570dca2fcc36b85c307420e6c28486c1107e1c043ee84cf01b21e8a41dc6e30dc2) (ReplayFast.packedGroup 6 0xeba8ddc11b008d446e88d85f08c03180411751b98a7a13128dbc219231946d628a89f0a34b156c22c517185f645c28c9c36b021616440d5517185420cec1d15155842617643045131992e302c896c1bd037600a41088056a043176c810511783fa078c88b8768946706f40db81bb14b626b40418a32a2371f043ff50bb8bbe0f5a84fc5cd0c6e18cc25686629a4712c432e4d218b22069268ec5131a2b16342e54d0b8a7a10d267bc43f084533d61b2858b02be069a677c2d5232533960318cd38c2210d2665c5a10b4e16a41aa9170991b034427b84c097c70d3c17290ac976f438c3614bb38aae01dc30d81790e8e1b0a5d1c103025d2e3617886969703149418581328beb14940974115822a174c2fa8662822b189433041118222001408a4b7f8b9e1812594c53d086a00242614ae18ab615842614ac7842e0b640f940b38166455255bc0b3226129260598a4894bb02cc8964a0b8166446a18ec0b3063927c60598bb2928f02cc5d1483b8166427a0b2c0b302c9205e05990ba8b9702cc2e543a3874602ce41d80b28f4704e4558471d8eba0732377c5ef22ae1882373c47d086d1b9647988ef0c2e236a371c58306be1c22370c63b0c7a441a33dc58306be1eaa2e3ca7301de28522e1ca6701e2282a2decab7165204dc5db45b581a615040b0439f96de2a2409b8ada87372984570813b15ad0e560418081220d0e362e886b302be1ad2138c17915661c0c3a541e1866e155c0bc870710861b02059cac70166077438e40b38166171c2da848281671b841cd8cf503c219ec059838d0dc2348c37786e70b8e16f422b8d0b087e09c4883863d17c502ce33d81e1071a1b8469186ef0dce1b8c1cf83950b86095c5c08b7f0c2a02cc883467b8dc227c22e1c38d073e0e542e1825b234d170e1c685c70b8616f420c845d07710786370823b0f46469c5c685c70b8610641c686e11a461bbc2de84571a1607844a3439b8dde19ec37386e50b8e170c3028603102e0e6c1118a5c885711ac83a439b871a33dc373867b0dca180c1ee860503ee0e7c1cd8ccb044a0914206842b19c9205e5c68816984307dc0f14a0187ba0f124fdc5270d6d1ebe83680151ff91bbe4fd8ac70dc234743d786e70cf61b94301838d18421bbc669801507ba18140fb8d21048a07343b287b5191927ee677826719de19ec37386e513f634543708d1d0c0a180c0fb83dd03c61dc43e08a00978f2f1c09b8ac2a063200c3e5442b887e10aa394c72907dd409601183ae9a1f42043f64d098e0a20c434b4d0580460f741d847a3871a1e8c6914c939fe60f125f0c7f90c412f7601290d297b707f45aa4bd98052003a5eac18917a708e4886808a97a300f45a94b7784da441a370cb8d071a1b8481286e50dc6343c3388c9316eb131c5a8c021169f43ac1d84947887e251a370d0250bc20e3437386e30b8e170c2de86e1171a115c20889470c32186c5ee49478dce1b8c5e8861717a91b862f085c70b86251c81286e70dca1b8c5a886e117c22d3c5ee46e18dca40943708b75169e18546848bd296eb0e3437385c70b7a2e3422b8d05087e2f425a8d0250dc21b9c2e385b517b62d3c235848317b12d3e81286e50dc619cc1c6839f072a17945a78b7721e22d425a7c6e50dc619cc1c6839f072a18546848b7521e22d3a684c38d0b8e16f45c6845697b71b9c372865117b51b8668a90251a1219ec37286e1206134263dc900b191b1b943718b8d0ce2323468484c7234946ce30d8234a36300d41ec51af86be1b42859d0b30f51409656385e107ba19ec37286e10d1e1a3438e8b8d204a07845d491ad8052084402e4aa183620ccc03b8aa0a35707fc0f151a9844e016a8d3c21103ad469601083b0a3470ebc805877e8857008c215438d8c1a0e328d0d0491001441e8838422a33f00bc0f9519d8312022a8cdc1ff03c9466601583d8a32f00ac0074927924e18ec49051958212069a55cd02715722aca80dd01b0f0d464e37b81e494030f1c26d8a00989f313c11a5031a0620f1a8c8c2112319463e306883c9707183435940b381661b9c3708b7f0c7a2e0a8c6c02903e1462e1f083af231343ec1e251878c1e10ca8c2c8430d85460e2b29181867a060a8bfc063001d45f61a3825aa2f70a7c33051798a82034c26147bb8f760f128bbc3dd0c0d45d62358422a2e7164c2414cad995a32a41d151718d8245be87190aca2db10fc1d9842522d7131c29384c2a2d3413c11b516782d601f48b2c7130de1458e11184032272075c1eb82a5222145861b28320a2bf131c260515d898e12f28adc4db22b3150406984c4a2af08ec867515586820a641d151538cde1ae28a8d04f0469453e2568664a29b110c21f8e18a29700048058ff8a2930a94330513f8bb244fa8a3ce8307c635128a2c18701f5450e11d81d6a2830f8c6be513f842607c284ec3eb21390886110913d8596076289dc4af179101ee125807aa273088c2018606a20f441c3ea51378dfa205289ac40d077544c627a902107b2129489851338766131c261513187b213141ff911aa25f1bc488a87cf17ad44b626184c109ca446a895cffd03992e162368b84a25312f426d83bb07ba0f1a5c2cb850789449e0108ec0a0f7149c83d512589b20eea891c4c7224343ac1d94bd787ba2f5a88fc52709b6131288ec1ff1a6d446e29985370b95))) (q (q (ReplayFast.packedGroup 6 0x5ec2d385a10a16143c2888b31164a2cdc12f84d10b7a121c149829715a226f459a45bd836e0bbc3368afe89a306dc42286691505097e0db81b9069e0d545858681074105ee0db8291026e06f44e78329249e06b40dc817b15a200ec14982f309a20e841898b350dbe12842de834f16161a0459b85e504be484405d425f85e60a4c01d81b703720e4c1ce806f02d60e6c094825f0e76070c3bc8b3e8b7b0bcc149803b07060c9c393879689a3493c17981bd036e04dc4e7829300760ca40d685c9073a1b641aa8327070605ac39380bb094216f20bdc1b7052204dc0de89cf249e06b40dc85f902f60dd417482f705de2c2c59b8aff249a2cd4250868107421a14599857b0da22144382866b24a105ee1488137036e23440dc817b06a20d3c1aa8af316160e842688b39036e1a041758b3695330e741c5827889a307a41cc839d0d4a0b5c113868910790c4e2e4839d0cc105ee1488137037a06dc4e785c9073a05ec14b85bc82f70a4409b81b702f62bfc92781bd139e06b42fc83290f4a1ce41c1872711661c1c24387df108a2a643378b310aa200e20bdc1ad052204dc2fc83290f4a1ce492780d7062604a201cc0d9025205ec268803922292a661488329026e06dc9288a838d822ce24dec5c9073a17fc33248b3807a127c094879782d602ea2fcc1b70dbe1b7459a924d166d0c4e0db8291026e17241ce83130dbe16f63308b3486270a440db8137249e06f44e7803d164a00dc06b88d1065217140d681b90b9216fc24383830fbe1c1c0bd85bd06262cc41da841b08ae17e4300c6110ba50c4e2e485bf0aa211841d284d08523493c1cc81bd036e06b40dc839d14ea26f41a9829115860c4c335866915322af419282ef01ba142c5fc83271506493455f82970f4a1ce43ca8129059200dc01e81c30c022ad2193c03b05264854094431383720a4456181b714ea0d4c92785c9073a2b0417b85110f2e199455f88b3064e0c941898a8b15322a7c54185e519f92a7e1c9839d21e122ce0dc81bd137a0a5c28882f70dba06b4243883323ed1e5e0dc8ac10dba0e4c0db8a7506a606f44de88b3035a17241ce85e10d3219844198abf052e121c193832515162a6416b86bb0b9a43c430242d78d4a0602148c1b7037229d41a9924f06560b5c56082f70a220a42246c51123ed0a4636d81b9037a26f40d685c90522178434c8833090e0a3c14b8a8b22922afa148c6db037206f44de81ad0b920e743328291157d0b5e35e86b706561b6c0db81b914ea0d4c0de89bd249e06b42e4839d0d022a7c07782e90cc22afc14b8319091a1e5c16b525b8fda1f8c2705259835a342258dc1bd036e271c14b8b18955f06dc0dc8b1b02722aba3d1c1b703721e8a92bc1b7037206ec50681391451494e19b82f70a220a5c92983cd21ca121c0c7818b24ab2acc0b5812485230a5c148525390661a5a928c1370aae2ce2927c1b7037206ec51a8137142d20ae36e82f70a2220aa926c5c9073a17f4332524b8e061ba2879c0ef05d243cc0ce47a38f462c72924ccc5248f30ec2218cc8a0e7034400282190bb207cc02e860905fa17d21e1c46b07760ef41ee843920e60f0a5f6c37117d9491612181cca3c348f48f04a6b836206d40d789b100a229aa678c3031847147c0994c0f99e2308c0ff8c0e99e307f41018cf0a48709b43235241821616440d3523f8546033291ec3d9094a0f6a81dd03b046d48ee1a082cea473183435d5237886a128c21b52358c1a1b1c35c52338ab611723afc7f30ebd48c62538662a3330fe48cc51bd802e46f2917c46f20c148b612c8900a3af156c1dd84ab23ad48ae33883050cf145c61b081db22e2076268ec4a315c2131468e84c2a057134c1dd4763848640ac0e8872d0ec548a62eb83f70c0d489e1098606a44b0704911c00704f2027a910c1bd036e0e741c580a5014200bc13c521f836e06ec51780f3165d48760fb8608a0b706f40db905aa43706f40dd805688fb06f40db803108fa028290cc3dd00b10f4e27983d2a0af415c0e6475b836e06ec068875aa42f1a7433952158e721e92909c3370d81484634c90810e45483e06b82b6a41b06f40dd81f70076017c5ff520b88c60282904c5dd03e5481e2ea869d0c11481616a8c44a4070bf40f940978952025a053c30105f207ca052c0a50006029a4e6c40300560f5a4d6c05700ba12cc5e4425d939a03bc4d6425984b20e4412e520185f207628ffc05d00ae145425985ca96930bdc2888127169202e28fec08106ba06728fdc43b087a1fb28fcc2fb053607a411651f785ee1a5a8fac597035547ce0138116a3e3146c28983d8a3df16bc2dd848884a3094c12883a2a3db10fc20b51eb8c1e20f285dc5df006a42ec1ed851508351dd68718774a3d3046c07251e7842200a42ec913f03b2469c8f2c1f306d20be405951e38052478c18181d8a3c7015c5d891aca3c3106c1ec51dba3b6477e23784731f7d47761b985970351476e742846b1d0d025e14e80970191476614f8664a3af16142e585150a260eea8dac585236947563288620a3a71104806d00d076547462b28184a39f076c18081d6a39b087c0ec47458e8a1f5285dc0352175472e2588662a39308448e151c79f820f8c7dd51c58ac2172a8e1c1d7068207628e0c21303ad46fe01a83da88bf128c244445b88be16ec22d51bd87c6) (ReplayFast.packedGroup 6 0x2cec31d84270f96200c5ef8c3a827709840de81b708c604ea0b7c16d036e06e40b18039199205bc0bd86cf031a09840c786bd0c921ae440988150c221f4c37e8cc52366108a0c6c1b7031a0c4c57a418d836e0e4c2e4839d0cc2063458c418f999206dc0de85c9073a19844e886cf0c86202c401861d00e230ea0bdc16f007206dc0dc81630d761adc30886bd02f50636118825b15c505ee6628cc92492108c83187ca82df05b401c81b70372058c2e485bf073a05ec0c686bb0cc218440b78b34831b17241ce866108c606f40db89d1167a1a940c68af50277029409d418d836e06f44e88b350d9e332413084630c8a202c401861d087201c420f84311bf505ee01c81b70372058c2e485bf073a1af43308b350d7218440b7ccc5083e1174595416d836e06e42e4839d02da198453b416d836e06e40b18039199217242df816d14f6185453686b90c2211720b6c1b70372058c01c8cc90ca2331c0de89b109420a5c0dd8a0314ea29a444d8bfb035a0b5c53e83550aea04f4532866b0cde29e45388511104504f619282ef05661e8209dc08518b500e60db81b902da00e409e813b062629dc0dd8a03113605bc2e6817b0d0e0604344811114e6299c0798caf0ca232a20bdd08502df05bc0dc816d007204f40de81b7027626c41898a7709420a5c36f81bb140606b40bd8a7b0a920cac36088430e0a142c282851114e229cc53c866d0cfe29941d082ef199505ee0b781b902da00e409e81bd036e04ec4d8831314ee128414b86df0376280c44d81ad02f619ac3378a7914e2174c17b85110a8a1a9438283a106aa0c541c1417b8b7e0e4c0dc816d007204f40de81b7027626c41898a77052e1b7c0dd8a03035a17241ce838b14ca0c94177817b07421aec1aa861107061c9c31e8a6304fa01fc559845d04b629b4039839a82f706e40db889b02e71a942e9416f82da00e409e81b9036e04ec44d85710aea15cc53983a102e629ba01cc1bd036e17241ce816f138e00e4250818c807306dc0b7816d24ae06e45348039155e14440c7854b035a05ec1d0857503231c1441891f682f705b492b8039155e144417b818f036e06e40b78a690a9606b4684816d036e05bc2b88573162a2c440db88c702e71a1c30085b70b9213cc2414039831e06dc0b7816d037205ec0b980390ae215d458a867f0741063e0db816f0b920e7436f818d8cc22c620b9c1b702de06e4534816d24ae142c282850f16262c54586867f074205cc58d818d0cda1a143348afd16021e8c19880d705de0d6c3fe418d836e06f44e381b914d217242df80710dfe2c3a0b9c5c9073a05ca0bdc1b7037a271c2e4839d0942127c58c8b0d02e717ec332403982da06dc0dc816f14d2152c0de89c724ae06b42e4839d0e0a1ea42d6884320de1e341e690e500722c64332924d0bf62b34586829305e622ca01cc16d036e06e40b78a690a9606f44e39257052e06dc0de89c7037229a49098b1d0cd219ac5898afd05de0cbc459803882df05b492b81bd036e06b40dc81390aee26e40b783a10db20c4c55684a102e605ec55786690cd62a9c54b85450a1603740c5c7a90f1a133a0bdc5bf02de1aec30885cd037a06e40b6813913720c4c55684a1036e0e8436c857724ae172417b8511031a063c2f18aa3031606e40b68139062605ec556418f835a346c34c85291a1d063634a81bd037226e455684a1035a17242df85e10c061a6441887050317151c2a28aa520062a9a0b9c16f0d6d05c617b85110d3105be0dc816d027217241ce816f0cc22ab20b7c16d027206e40b78a8f037a26e42bb925702e62abc288817b0a922ac4352817123ee1a1c344882715522a6c3a880f523f905be0b7816d0aee04e492b81b9073a05cc557851102f6152455886a502e247dc3438bed0d12209c554807f15361d4407a819c82f705b492b851105ee06f40dc81391372128436f857724b105ce1c581b90272495c1cc81b707260e740dd86810cfe2a6c08880ef195e194434e8cac82e306e445385d282df06f40dc816d027226e492b81b706ee0d7c0c7818b06ba0d641d08a8f15360c4c3408aad155e12845a4803b150207a454c416d82f617241ce8291037605ec526825f178a144417b84d103722aac0de89f3036e2c5c0d68393073a0a5c2509253178e05cc0b7832f066605b40b88b9516e22d4c01d90f1169505ce4a781bb149a06f44f981b7162e06e41af818f03160d741ac83a116922e1c5ce82d7006e00ec8fc8b4a82df063425082970f560e0c0b781730e4e1cf455981890249063614b8193032206341c187270e7a495212fc4d102f606ec52681b9037a27cc0db8b170b42097c17982e905de2d2c5ce8b95249a1a045e183a10942160c0dd8a4d03722aac0db8b17035a19b43358bbd178e154428590b289a305ec2e4839d0dbe0a463308bc284bf05ec2d385a104be06ec52681b9155606f44f981b7162e06b41c190ad0e7a438c2688b4b00761fdc1488bbc89a305ec2d385a104be06f44f9924d09a212845e145a7836e2c5c0dc835f06b20e843408b9c8b4306e40bd8aab036e2c5c1978337172a19ac5e344d1837629340dc8aab036e2c5c0d68383215a1cf48718291177a154428580d90f56063409242918cd22f1c2ab86c084bf06f44f98293052e2d2c9268bc282f706f40db81ad249e0a4409b8329139e)) (q (ReplayFast.packedGroup 6 0x2f9a59fc023224d2cf601180211d7d2cee239826d17a92ce600f82c1039d2cde00a82c105aa2cd60fe8b338ece073a598c24516570c648b44ae987c62ba2594c26118492c9635e8a98963f0f8488a4ac1802a2b0258ec319048a40ea58dc01f05823fea58bc0ab00b52c5612287650f0e2c4e816901c953f0b0454f4b11898e300c26d84bc961f135425e4b0d8df21e1c86d4b0b88e630da580c24521b52bfe37d881524852bf62398c0295f7007c16090dc95f30be43484af785aa466a57ac6cf0c992bce1228aeb863208da574d18923792b9e1f08d8a95cb07dc02b47618ec21882571c3e307892b561f387ba95a30f9c42445bd8b7a016a566c5af0b76120a563caa700ad2b0e5f087b28aa30f848c48550892b191c24a91aa95833ff48384abf853a0e8a55ec015003e356a55bc621156b1be44034ab384ce4542558d0eb0bed2abe1b781a6955b07dc8874aab848a44aa554c3e121d6154421c843308c61eea553c12b025e148c02d4aa5887e44ba551c00508060172550c3e110912a7e1228ffa95370c0c28c813093cb0f844f2467b835e19ea54cc1d10c461d863fc8760952f136c3484a8f87c21eea545c3e322292a1e0ab91809507282c25e4a8186c20e8a53ac437246e3452534c02903e52996732846b1cc5293672883191c95292617e812e948311ac74e49f389ca0ffc30e49e78f6e0eca4f2c3e31a99277e28c805c93bb43340e749d5843201724e9c267235527461f083c6939f14f44e6c7571a3a10da4e5c02b08060f624e3ce87087e3a2a4dec43918e526e614f827693670f7488a467b8db219ea459c1b321e506560da8194831b06cc0c6417b836a05ea3b1c0190ec5045614f81148dc706bc37148a78aaa2a82428c5d722c520c62eb8ab6905700a4524439b869e0e6a411c1b31055204610891e290170c945f147fd8a1e20422a2c4a30a891fde00d92448fd30bec90047c7837e48b23d1c335176505be2ea816e82db17540b647a18aae484a115c51f025d08a6115839704511026204902a8f2f0bf45d1475b8baa2b1a3abc6111a151d3e12582348e77184459447018bae44e237fc02b0e011b862ab87c68cab0dac920465380661d6a23ec06308f919262eb89cc8c8b0dcc8fa461d8bbe46c22fcd12d23cd17d618585f48bef005c1f583b08b7b0c1c09745a7895203222d0c1c1211115461f090248a8b12941dc44d188e609bc5fa44cf87120e5c1704495901e1db2224c50d0bc61a621e6c1b305de42b21d0c2a90bee48c21cdc32505ca1ba2194ce9708d63a6a193c39707220b3a18ac5db237d0bce33e85d285af07a413c42918e0a46120cac297094211220c9c1c1212500e691a8038827b0b84349413b89e61312091c39d071609f2090c5c9073a0e2c33185d904f102be3a38178807302bc01c81b70372058c66481bd072617242df839d1876096c125812108ba49244f04121836e06e40b18039015e0e741c9825b199230ec12581bd13be279c4d983290a9604f42bb81bb13461074308852f0fd21d3c0bb80d701b227748a989e4815f00e40db81b902c604f466481bd037602bc9238cc50246000c03181211876316c606824b088e02040418059197e08d41ee81950f02324c66041238872334a090c063187602b462d40af836e06e40b18039199202bc1258c3a815f17242df80af08ba0e4c1ce825b036e06e40b18039027a30ec0918121046e2a1c3c380690df1048e61d81b9151601a4091813b22a1048e0dc8a8b00d2316c0409150824304f42bb8353083a06dc0dc8163007233240908c5b03361d4c3f3812320ca04ee03181bd036e098404f802f04ce32d2091c5490a5d048601c81b70372058c09e8cc9010208d43bf88030c46184468c40b18446075a057c039036e06e40b1813d19922fec0d68393073a06ec61d825b151229045bc8b6f00d2152c2bb8353065204846628ce50a5e316c3f487e7015e02c43a784870f52048c0bb412197f606b41ca819b0ea61d5c3a8906f0e0605dc0c7849502761e9c11a81210efe02e440182970c41063e811842282f70bcc193416f8d3a180a0b6c69d0c0904f601c81b70372058c0b7813d02da1a941c98cc9036e0e743288cc70baa0b5c41e8cb304ae091445f416d82da05ec0b781b70372058c01c8cc90d7218440c781930c2a0a42189c261013d0a460db83930b9216fc1ce845d04b62b6a12fc46f16ed064e0db8393073a096c572418f865206f40db839d0716185c118824b1672274c57c854b21ce09c20c6c2f70a2243220bdc1b7118e04f40b781b902c600e466485c90b7e194466381810c221a9458e861508ba2c3a09ec16f02da00e40db81b902c61aec35b8611027a2c7c31e818d15d504f60db81b902c600e4664816f0ca2331c1c986bb0c221adc0b681bd073a0e2c194817b0a9604f44ea818f04fa01fc138806f04b62b9a0c7c1b707260e7457d826d04ce08c462d8cb515ce00bc89f8256827b152c66486510caa194c5fd81b7035a06ec1aa85750c7a0634512813d15d219ac4158af6831b18ec66281bd036e063c4e58c3b249206320c7c39d071609e46648651198e0e4c2e6864f0b6e06dc2e48483031e0fdc9148603042619ac63b8cb304ae32e4160824515a9063e6628cc9037a06dc2e485bf197e115c21f89c91876063603786e082f7332466286bd036e) (ReplayFast.packedGroup 6 0xf6491e83dd0046091458e82c117c2322c3da87f31fd538ee86680d3027e3ae471d87b7207e2bea866c5db2199462637d846f1925433621f813f004643323b0c761039945760fe87678ece2ce2888c26723611ece3db87d50f653fae8ae83b09c77034c09f8023000a003427983d9247a174c1ee83b1075e131c21f84bd198a1fca6a8c189173b2e7437a41458312051437a4b2585722c92685c69d02de18241549110991f007437c4b9d8e6603ea552c611086d029e89680a690a714244294a838d3a19da428c6fb10011f2e00e8b9c8903099c11a915703c50eae111840307562a8a1ffc31924250eae2fa8608827f176c0068601027d029e8e491910422469c0f981d905320da405383a2827f0eac240813f1a16034c7578613000a21446a9801707fd0eae09f80d10902184c00283ab19823aac756843f0f9621446a847cb800a005c89743ab827e12043098005154a005c1d58ec11dbe21446ac43ab954a005c09f8613000a0eac3e58851180e345460c8d568f97355427989ca875704fc2408c8f1dde358421f800509e610041ec83db247a0f7423184230f96402c54183aa954b04fc0028e3b154a3b7271dc005154a04fc24086131c763b1a68cc69d0d191ece21f87b29a2b44fc10981d923ca075a09fc5db0dde008409f83ff89020ffc21f924487ff034c0028d15198a175c1ff413f8902346409f40b3814e02ca68cc5db0042184c7f59249000a3f146108d191f39435e1b682e09fd7008430992491c7534661098d189c7700342e98005074a3fac71d8d1904260844279922d23c13fae0688005194a0ffc8fa4e3b983233ac279924087ff0ffc279869d247a1a343699162827f176c0108005027e2a947c04ded859a076a68cc1d7238607c414c825a998f00342e94bd782360fac86b47b397ae0eba240c4810f63176c377c00d0c0112063d884811dba1bbc76044818f620e943d984810ddf176c32886ee8fe748b450546ef89e610fc00283d907b60f7423184230f9a1f2c3f988030ddd120621f848098330c6416a8fea890300140068c790bb613cc2e983db247a48b423191630ca2105c240826d1c751ece7638cc70bc200140068c8b0bb613cc2e983d907b648f4916865108c6106c60c87b31da51ec62ed92490f623e042ed8d189843099c55986ed04763f8c61081d69a33008400284f307b20f743289247088e38723d8cd190bb61ec2415c46f23111ec692487b08f6742fc41547b18bb61ec401087b29833099c16a8c190c8d20ae8d39191053220aa57fc2670ff30b5460e47b3801a174c00280d309e633141ed923d245a118c8b184810ca22bfc73247b18bb6008400284f307b20f746f68447075e1ec43d987f30ff219443774ded81a237b400284f307b6118c91e800d0ba60084625922d2312458c2408dc6a4830f6c231923d2312490473e4a83898e2a0a924c43f00424332923c3af0f621ecc3f987f90ddd34660108005027e343c21f8d18827f008409f843f004249160028d198bb644ba09fc005001a346466885db09e60c642e9923d24263ddc09f8e71248344ac8b1922d89aa1a7c25e92298d5619c2909d04f1fbd48462798314a41f0344754520181a2034c77d51fd887e403a85cc5f721721eda8fcc1ff224d3ff67fe8b38a3ef0c64827905ca3eb03447994d199a320b0458e51e78df21dc484451e3a086022a8dfc651082d397e0698e5ea37b005c1f591149feb1be41368ff4827f062437a87330df21e443c38005063208e409f826103ea0b4490780f6a0d741ac31051b383120c645e951b1848a08d23a4c7c50e91466e231918984da2f9a8c2c3eb23751d7e3af910ea2c7172c50584d70979454e1018b38899310fc2645139890211e42e5512b89f212041ed51278dee429a879c2b5207513263da87d317ae40921f4c3e909920ec2878c6510ec12ab655681f0a0a709948d546cf8476414a21ac5430869192e367864a95871bdc8d543b395860eca873c24521cb09b48a841458e86051286ec46301154336002912ea1930c647ef440189d610041ec50ad86d209da849c26d0471422616a902ea10b0914011800500021bc43ae8ff116250ffe1ff906f89d60f62023c3e70236080402350658402078a831c0d11e49415e0688f22a05b0344790502b88da4182811c0d11d4940760d78704a02b11b480a500389b62092787c0d301a23bd277fc0d31e853be60688f069c9703447534dcd81a23a8a68ec0d11d59346e0688ef88bdb1b7c36e85ec8e131ce409446438e12190a68cc0d11e1534560698f6a9a1f034c7a04d0b81a63aea684c0d301a23bfa67ec57924b5334e0d881b301c9332e0b88a59024d331e0688eaa998303447504cb981a63af265ac0d301a23c02659c0d11e1d324e3ea842298ef1f548ba4c3785aa3aaa612c023003a381a58fc01d163d30365e38e02976700745d94bfb849601f25fcc24b046d1c5e38b807c97db006c1218ffa97c73fec5f0c78705670acc11b4bdf81a237323b4caf703fe1da43ae8b3897ab034c6fa4bc7803600647614bc583fe415c8d54bbd84c21d3a57acaf50d252ece0108dd0974707141034b9d888e44825cacb95003a00647534b959bd200846e64b8780ae2ec402e4b79888e445258bc3dd162d2dde1048821839620825b8cf3d003e3ad25b7cf7d003e3b625a5c47304de)))) (q (q (q (ReplayFast.packedGroup 6 0xdac0d981ad145a05f41d18149009a03dc14e829b00ad28a60d18a23029e012c1cb838f05f62e1c5148a2d829605f2514c057144f024c04681b3144b013407bc0f7001d068e511814f00960dac0d981b50052009c01281ab034616cc0a582e1072e42b406489a9934a268c11889a89447053c025836b035a0d1c4108a230efa4a9a511c029254d20861cb91cd04a91fa610481cb1065053e025814f0fd205241b582fd02064aba33ac51f0ce9205e25684588fd3012c1b581030fcb069c2d7817e8f2f2b5c66b824318a11dd604992b085ff07041704153820616c4524414f82060dac0a387970b62069a07bc87d046221fa026c885001d012e0da81af03660bfc4cf887901ee01340e1814f14460d1c5d782a30c261f940d981af05fe01343f481b5133e053c51182a3035a0d1c1d1836d102e2ebc43c80f70096054491c414f836a06bc0d982ff133e21e407b814f009643145148a2d256d053e11d81d7009b06d40d781b305fe267c43c80f7029e054c5118ad710420cf41a18a29144e08c45128a2d144207143ba8cd7145601340a89234945b42f45d688048eeb07dc0e28774904303dc17f81af0366053c0a98a2315ae06d44cf8879035a208440b8a81218a0bec513804d144207143ba8a2a904303dc17f81af0366053c0a98a2315ae06d44cf8879035a28a41188a250a560be417d8a27144207143f2c775145601348698bb08eeb06bc0d98a21036a267c01b83dd0eea017451b8025250d054e1a38254829f06d40d781b305fe267c1c4839705460a745118a25046228a407b8153029e06bc0d982ff10f243145ec877c8eeb0e041bf85e7093a2084105452b86d22afa25fc2a304a90bfe5d4915901ed05560e28ad7040e1dd4361415182aa054400740f7a56a009407b82ff097e0bf40d7817d02fe0d1c2dc88bf255512fe17f81b3035e4af451142ff85fe0d0c0be42ff82fe159425f92b5036606d40d7899f144e02f49518a29046228941b4809705fe05fc2b28569146228b40d781b3069628e430d86c510721f940bf81af036628bc2d1859f0abe28d420f852a85ff06b40c183a30aca15ac17f867481ef4ad40d981b5035e03dc95f899f011e28941188a29067a05f256bc245049630f2398c83f0f2a0b2207bc1b5035e03dc95e89c281ef4ad40d680bd01ee0d1c12a900903061fa42b5881707460db435b40f7a56a024405e81b3035e288c17e804f00a2205c07b856902fd03de0d78ad715b22b740d98a23256a018c01282d115b630e418c80f71866041c56f83d5078233ea07bc1af15ba06c48608c2d01ee1cc43a08141083e075c6674c399872330c22083b9197930ce6198ca308820ee464e4c2d8036007c61652c1918e003a955d2ab025d4ad695a92bf82fe159425f52bd868e05f295ac1b3036a06bc4cf92b5068e2f242dd8182a56b06d40d781b3133e288c9518a2904624ad451252bb853a09f295cc33d06414ade1188a24a56b0a741b4827ca56742045c651cd85f24732958c2e10bba07c2957cbd905c14ab617e82e0a50f12d494352ab81fe003a25fcba905fa05fc2dc855f025e03fc25f52a98212003a953c34707460a84950517d854245f2952c14b25470cf483f52a18546015a860d0c101ed4a7e2ef80a6a53b13dc8ac529b89ae130a94cc023151d4a5e1ae819aa52b00643764a8185f22a02949c26703c54a4601785dd216309cc858506ba0d608d2947cc91040241148c25059802a07f482c528d9f663e942238e12a51713c4262479d875a1e72944c4b50cc54a1e15580c8a50b001493284c0a5070da414f83a2a503046c00980e8a4ff136426049cd8b9a273293ec5590a2616142e5527b8ce20d141675265a4ca0eea93cc00d098149de2208424a4eb003426252738c12180c15490a0a4e348dc8688436a4df19cc348834305f20b3a936c2f905fe19ca935c00d098549a68da844f128e10da933c58f0d7549961de91b50985498e2c385caa4c3173c18083050c1147161dd83b90a26471292fc92111ee185c4924bd983822f6292ec243161949660328df097b70f8c5ed4d0b8baa342a459c35911652e662c08b98808f004c02341958dbe065208ac4b102291b8e36c86e2906300cc418509183824242053c029014d04062eb8100a377004c8dd4d1b81a6346a4e7c611139d275601489d490230e5c40851d7a3ae0ef213ac5dd04e944ae018912a8803176c2004bc7803a2f1a21ac0650869272e2eb89caa4af18342d0525586760c82929c6c70d65039e39680e6a29312c48a452518bb207043004a698bb20864534524f84460762926c5d50c92100c685481b8382206a842d08522ed42563639094a49310a431a4c27a156309c1e252478d8e18ca8bbcff31fc60f148bb81e2a13f08ec84f5241888e490221ac6110869491636a86b4a48319441d9427585ba09d40fa40f7835e06cc07b522d82de1824909c2a90cc147d600e86fa9a2b176468a51e58d3a19c28c8c6c70c61407e80f86ec8f1718343088fc6849f1e2c127517783ee45da8c2c0212309433602e8059054e089a842c64f0c8d38ee37b902e95471b1c33c43ab823603e2080c3ab1396088c0808aa29bdf1f8427147f3801a421a377c4411bdd04fe2ed86ef0fe604fc0118be1848a2aca3f9c5db219a1fcc7ce9085027d1fce71d800d0ba6433409f800509e6) (ReplayFast.packedGroup 6 0x3561ce838b04f206e40dd826d19122a4c52180d521c926fe23987c91a2526be0db81bb021a0b4486d89a99fca40ba417c1bd036e16dc2e48483073a0e2c13c80a5105e317a4d3c1b703722a4c0408a6e93430f743dd42738b6e17244ce848324420e741c5827904762684139839d071609e40de81b90f92269c62f8c2b04ce2a4c03889ea934f0e741c58279037a06e40dd826d046a2a4c52189eb0f0201c47f98fe3188631240f18a01241926862db85c9090606e40dd8d1319d631ac239826f161a2a4c52180d5191526762ed8728904306dc0dc85b48e530e7439483931041211e62f8c6118b6306462c482f98ae099c11a87811fc61e1c0de81bb215e4a4c5728c049043463c12d47e5836e487c58347c988d611bc634479f8bae421a3cbd01b04691df630681808ef709945e24779861e45a23bac05704321042394c39d07260952344c473079116ae2db85c90bae122a2d1c1610641167e004853d086d165619080388ac7008400e8c2e8a5f184484843f1802e0084603437b88e60f8c0de81b713ed0de612f8c5884e709cc12f8c6884e7097c62f821d84ce11ac88342158ad60612105c02522fd08261838b6283d3110480741cba14a04ba0d1c21d254202c20bec1f5005208ba0aec1f3053607d20adc21504e646320acce7d08d639ea0a9c1d30cf1053e28985630b9505261c38385059d04261b58113034902f60d381a9005a044a04dc57b0da2211c36040998a1a00fc2f487290171013620f85470f521f9c297404b809a0bf405e836b02060b8402680bd02060dac084802505fa012c02787748097013405e810305fa04240128aa7009a02f408182fd06d60bfc0848025009607a4051859521a6069a025c04d017a040c1b58109009606c40da80990136018404689b51376069c2cb8641137d02f60848025009a012c0d881b5035e00dc4d88a6b1136013c02880bd017e052404b808f14de003c0a781dd03da06c40d78a5f0b5616a41c0837f02a629dc33185e10c120824342877b14e61e7c0aac3c107dd054e0d881af0b520e041bf85e704121de4417863b0d3229f43408a78829f03fc1b492ac829306c402581af009a06d44d8804f14be042405f80bd14d600dc0a48a7702b2054c41f81af0362012c01b804d0212009453581b5136202fc0278a5f029229dc531889b05fa16ac2d485a307020dfc1bd815514de024400780ff045629c40a783f1074a0e9c5368a490b72118430986290d8629ea0aac04b036206bc531804d036a26c40278a5f14d616ac2d4838106fe00dc0aa882f0d3229e40ad814f8f92072c0a7415b87de0f043428a7282ab1de40a74153835e06c40258037009a04240128a6b036a26c405f804f14be052453b80bd0b520dfc840815514de054c53e868114f217a434c4155836206bc44d81b51362024400780ff02aa05662f0866282ab42040d881af0b520dfc34c85f514f1054e02581b1035e19045314149836206bc53185ab0b520e041bf85e70292053e13382088293179c44d877b0f3e0fbc31f83bf14de18f453e91730d121802084c04d009616ac1c081b1036a06bc01b8109136229ac027928714be29dc2f3814914de169c04b82a314c629840a787771032195c136824b1851053e1c0837f0412082c1328243185105260da81af036226c431d8a7d06da18fc95d8a62821301341b5810302a606aa026c04b036606c40d78a0306d6013408481ab0c8a16540d881b31426287c0da899d250e18ec50c4109809601340d881b3035e280c8c98a1506d621dc0da899d004e04240078149140a0a8c06485a7176216cc2578a1307aa283c0d48a11078201940ae8d11083e285a0a4c027036606c40258877035e280c084804d001e06d44ce8149096603241c8829d140e08c4506815b20fd052601381b30362012c43b81af14060424026800f036a267402e82a7217a281c1188a0d1fde16cc064404d836206cc0258877036a26740d78a03004a023495481b10366012c0da899d035e280c0498a07009a28141188a0d06d602f40d6814907460ce419f8cf5011a009443b82e1218e1e5c0078159034e165c5c14149836206cc02581b5133a06bc5018093140e01345028231141a02340128877071e41fc0ac800e81ef1b1c339404d809a0e3c410404d836206cc02581af14060dac0da899d017a06b41d1834114120d2450e8093004a16a42d1837b06f2167c17092b10422096430986c3107220fc84c90810da22e3450f86811435012e025836b009a04240a387e4809b012c1b5804d068606b417c83a302aa02f40be81490a560a8c952814f036603dc512417d835216bc0c1415580964a941b58343035a0be41d1814f036606d407b92a700ae0a6c4d440f780521df2026c14f0b460e041bf837b036606d401b8a2302fa0774863804d0696068c0aa80f7009a0cf451341a381ee013419e817d0346288c0a7804b036606d40f48a31135103de026833d0722288c0d1814f00960dac0d981b5134242f407b49a1829e2e1a0aac9a7134626840aa89ae82fb012c1b58a29145a28d40be819f05c128d651681a31446053c02581b3036a0cf45138855135202640074a278346288c0a78a27009528c60468a24945b068c511814f00960dac0d981b5009a0e4419e90ad01ef26a406485b303520524512404d809628a40d18a23029e)) (q (ReplayFast.packedGroup 6 0xe840de90951a1a110c4f08395141231922b1c41b04964254686441b8ac6281420d470b83ee1fda2d5c0630ead106e20d85ab187616ac06a8c4b22f2131c84a914b18a516ae2d58441088e347c06a90948b57106c0de81b70e16035437d86f10faa3fc45048cc5084642542318cc9177a02921d0c5ab07411c2e38580d5212a03543788ff100021c443bc8d1f049608d403d808107411de606a86fb0faa108c21284630a4e1ca401c8261061e417a3bac4c722f11c2e63580d50df61f5421290950a4e31c401c824b0ef116ae0de81b7037216ac536806f139116ae0de81b7037201dc03989b08b2b1a0c338441b8836035484a80d5037216546458d1f02d6111c1258a888b2b47d43ea813507260e2c93b847d8a4e165220dc41b01aa312c3788ff10472098437d87d5037a06dc23e8c2b014a118c67b909518a511f6415804488370c6462243cb80c648821d0c1bd036e06e456d8a6100e2270a03ac1bd036e06ec0438085133d01b60de81b900ea01b44db437b898e403a1bcc24b1655048e0228c45187630ac624812186322cea022c12107e2011421c80d5194a30d42219095195d048609080450872136439d412187e20e840318c590016000c61a8045193e111c657860f08720e4c1ce85d302460484394825503860de489885df0eea0dec650437987e230d41bc8c21193104861d0806300160fc461a8045193e111c657860f0b6e1724090848a87430fc461a8045193e111c657860f037a06dc1ce838b074231641e592250ba50f2e1f8847d194230d40228439143e118c1bc83f1037a06dc0dd86fb0f860f141ee83e107c632a460585d9004a017c64c809f03ee28421d0c3f1186a011421c8c9f143e16dc2e4807f091601fc022843907e230d464f8447195e183c50f81bd03720e741c585a10242326413f826f114201c442f41218b42174c2d583cb106901161f88121194a1844022431381a62862022c3f10626316413683a107e20c4c62c8c35024232940de839d071606ec4d08ca1008a114441b8c0b015a09f44f4404587e230d41bc831318b2268465086f120ee0004805870b193e26cc60580ad206a022411d8463083627641ee9025008a433c64b49d98bae0f5c00385d2883717142e490bb083620d641a89d893670fc461a8379037a06ec01589b300b126861bc83f1037a06ec23986f90df61bc43b887c320ee0f1404483dd015a302c02f81f703c63264014805887430fc461a8caf07421e1c3a743a187e230d41bc86f886270fc40de81b7062604846528063005e027c050846304c230d41bc86fb0df220543c386470e9e08e411a864f195e0c3c11d924900710c4e1f88121194a11f46508063186a0de40de81b7073a0e2c911831286f30fc400c8c74862706f40dd8313004a416c4d0805886270fc464c81bd036e302c1bc8463014a098480f820106250de61f88ad50627060465441218626048420e83f106f10c4e090841d0b6e172418980030062288a189c3f1193606f40db83a10072149c2128bef0faa0c6437e8c95046a018418943a1837a06dc1c9838b061e0c8480b8061241504861f88c35083a03540de81b70b9216fc121824b192e32bc0df860d0d8e31d43198637003211642e9882502420e840528c5908de2872412c0d503ad08b62db8399037a06dc2e4839d071606ec11688371049288e2419220943f0fc42208447194a461c657471b8e36022250ec3f108a21bec6498ca4943701bc5494a19836e06e429f806502c1285e1ee83ba9343118c4d04a15863208ca509c3f1197e31940a28c9e93b306f40dd805f07e20e641c9839d0716302c64c8cad186a31645098201015a2762509c3f107320e4c1ce838b181632b41f58c9e906b0e640de839d037620d41164a1184c2407a3b9c77303cd27e627b84c48e5306f40db81b90e5227e45088b6900de2a42508c081010a2c9a507c0210df526a64d4905c839f008c0e74a0587260e2c29e8039064228144104a0980c220823bac5c5037a17240dd8775082528161c9838b00ca0c82500cc07002230ba4cec01503fa3ffa329c1bd0376015c02c81f707ba2d52139c1bd0376015c02c840d04e50fc64ce81b70376034432983f11402306a1f8c0d1133a06dc0dd83f1191a136460b8a0189ee009c08743f181a226740db81bb09ee043c262802d004e149c60283f1237240ac60f49e389b621224cec037133a03440db81bb09ee3234087802d098e49fc26285272372278c6838c8518ca004c81549e3806e0fc41f18b4e933b194c06881b7037613dc8dc927f021e13146898d03005a149c1f8899c93b7136464649a7802600645ff4729837a06dc39489a713c601dc4e1808713b5278e0de81b7037226d404389b0934f06dc0dc8073010601c453047298e5201c44d34729837a06e44f180771375035606a85dd0e5127de4fb8ba101e22c0a4fbc0f301de2c8a4f5cc1f0236322a4d7c5b70b9212140db89bf14662e9c0778b2e86f30de4652499da45e31a2417c2130bb207ba412c48304f20292139c399037a0e740dd81f7045a48645aa40d584e6267411d8003105e00240db81bb01aa043c4d784db19d6339c412826d189d03560de81b70b6e1724241839d071609e40528003105e26fc06a826d000606f40db81bb046a290c4f58aef0f023fcc1e283c907ba00f407880591815) (ReplayFast.packedGroup 6 0x144c2749179034d270e26a84c0937f090c00d9150936f126c2a980b713671b0c8718720935f038c06e8876934f06fc181927a9347173c25584ad0c05268647788f10bc623924b3c00700b206fc44a888710f617a46c5803f10a9251e15090a091430d243394109821206a2423c37309ee069a41dcecb049637423a3c74702ed20de309824d08861f1a410c567104120d60118ff8906306fc19d8254904b18b412c48218ac219e2315c349037e18ac15282568fef070414c82788fcb090c70b455d801a2b842ae45cb9f7a11047e345c9837e0914701843f1c0d15b618c8e208abb15742e585c90a6615b22e4c5cb0abe49aa2aec55d0b911f2612182451bfd1eae02a90a08ef3259c06c88888e5301bc03889008de7008c54c46538ba206fc12c8631054a0952026c573092201322e5c5590b93003494d45c7837e090c7c684411f2917160df83268b7f0d9485b45b785ea179434c45ab81a6059a14bc29701710c562ef8315247a161c08e41238b0e15642698313023a048c87c4045821e045c28f80448b3f0b540f38b9101f515ae2b5834b030514ae25184050771134626c8038890b1bcc11b447d880600ac02d446584ca2f4a01cc039098110be82381e2885b255c2e9403980724992059c0390165109601c852a884700e48e2414f8072053a20dc03925050fc601c927087ab00e453a43cb80724a121d1c03913990e8601c927c873b00e45404399807249a21c5c0391a290c7601c9162862700e489c427f8072273a128c03904a109a601c91fe848f00e48da423d8072475a116c03922e106f601c8830837700e452e41b98072282a0dbc039063906b601c89f082c700e44a34123807220ea08fc03921a1047601c85ca81ff00e41d140e187c2412a06aca6913aa03fc17e822a80eb075c0ec83b9077618b4336860a80db00e42ed855909e648f493183da808b0bf40994043807203441fc84f507aa0f645f483bb0dae2b8425184d324c500e601c839900c2019406a831301c201b402281bd037608b403a8c6b023a344c41b8c1f13d602b44d186ed04861c34668804303ee209208ec03907320194030822d00ea31ac2e4831301c216dc0dc839d07160efc378848520ee09f44df826d21ca286c044407581c200e41cc80610df61f5437c878700da09fc03280d5062610e40de81b7037206ec21284230a4e058c18782370472091c121823d00ea31740ed8825057207dc08e8c05106e1f2208ec0e10dda1c3437a872d0626011408d812300de010a03ac57300da01140de81b7035a06e40dd846508da09a4043808500ea26c408e811b023e152c3d58bfd106e2fda116c27f00720e640328061087203846458c570df61f5411684228733208401c431380720c4c625827f08720384504918918550e562378422872713cc8ac43798b8e2a72139c6110b3e46e2091c0e123d2011201cca0507e20e641c5812305c201b41c98321007211f41de83bb08720f7413985db09e61a4c26086ad198d09ce1c9838b064200e429380e10df61f0c3ea827309b60f1c2128d1284e70fc41cc838b05c216dc0de81b70b920e7413c8483014a09cc423427fa00e01b2091c1c10bba174c0708393073a0e2c190803904fe183c216842f04b60f2c908827d02461ca462d8c7106f2318213fc06d038217242ee85d30c1a0e4c1c58321007248cc8034273937e16dc2e48489008a06ec3f289af01ea03c4523425d87ba10aa116c46f19150386070822d04ba006400d8c7884bb08b420d8c3e845b08b44d38a00845b01b40de81bb081a088c02f40e180da01140de81bb0742038413980190022301c41b912d191231ec11684db04ba315c13f80ef09a1097663d81bb00da06f441b8c89008a009432982d518fd08b600c8011180e44b463d81bb00da06f441b8c89037e01140db825d072a03c413f802500b208b41ee80090142027c2318b28845b01b4012921b041608b213fcc890b6e06f40db85c9073a0e2c0dd8c5704fe122c23987fb13550e5600c8011180e44b41f8839907160b840de81b9153a01a44f7425d808a06f40db81b9037603d42e3806904b909ce1398c49037601b40de883717fe004c6174273985e313407083a1038601142e4839d00262ffc896827301e203d433183948ac71f4c8ba4395988606f40dc839d071606ec13c8267148a26945038fe709420a5c3288333049f093c05d42738742004c5ff912d188603840368045036e06e41ca82730006009461581890b6a30ea1cac3a100262ffc8968c43240a0112070c0e1224a01b2070c3a1072a038423ec4d900d9038602283f1073206dc0dc838b185e004c5ff912d1886311417082d514ce03845844395808a17140de81b70372172400c801108fa158c20c912d18fe0e5463d456380da06f40dd8837180d11f61f8839907160b848968c0687430e8400d841b803e30ba1d0c39907260e741c58c41003231e2072c11b22261cb4072439f8a7a130a1cac2d514ce01a44e2406d8b7e17240368a0508b101b620d8c47072a10d41c9838b08fa011420d8395086a32fc1cf8c6503120fc41cc81b7071633e41d0801b0022333460b912d19c20b8416a806d16090e8620d839f072a10d465f831914250e7e2d5839581aa106c6238cf9037a06dc0dc83930716158c1ca8cbf06420c645f9839e872b106c6838c470ac6))) (q (q (ReplayFast.packedGroup 6 0xdd45e1849b093e0e3c28e852301721c9c0da86db0cfe2f3c3428b9f05ca0d6c1c14375893e06d436d8323059315248594191893e06d45e686db0946047428f851d149e2f2c1648bc30a920642164c4a3023a10a42698458849f15a42b785990abe2eec251811d0a3a144c2468bcb178220fc3d685710c260dd45e14129978215f458c40dd86460cf41a58bcd040e2ed41a38b73045e0d0c5cb80dd049e293a06ec2ef007a0374094873721c61e4c362824d0591093e19e834716e608bc0398bb90ad205fc1a58bcd0a9e081c5da849f036a1b6c29687050ade1c241278bbb1782128c28c811c8a5b0cf41a58bcd06862e5c2a7834716e608bc0398bb9040e2ed424f828f036a1b6c1c7832310861b14309852d17822ea42d28b628a5b15a40bf8135036a093c3d487ef0b5a1e343f387030a1219d45e1852d099a10741d2845a8ceb15a40bf8135029a2c641ba8bbb010602e45c5819686eb128c590424f8afa15c433a422f867a081c5da849f068e2dcc14781b506962f3436d8343172e08bc39087230e4e1c0c871908110520dd45df854f0d8a1fbc30d856f177215a44238bbb094604741278a4f0a4a2e345e5424f81ba093a423c56f0af216042bf870917822c644238bce90530e3c19184fd0a02143c5e08a4f025e2ea42d2c105173e2c64172835907050dd611787230e721c848718703067a081c5da834b179a0d0c5cb83470646169441485491786053458c83750a3e144c5278bc105de00f4402c0f1024d0dd619e85a506962f34191834706862e5c1038bb5045e1c8c381872121c620a42a48bc3029a2c642a98bb90b3204d43bb871f0ea22dcc147838f070a148c0b28bbb0106066c0cb929706ea0d640768b89173e20141708b4d03ba2e8a414c565093e2dcc0da8bcd0db61fbc2b787091776123408e84a317721e5630d86c2891b420428f851d149e12345e547098b0215cc33acb19029a2f0a2d2c56502fd157e2bc8573178212e45e14523806e00f40998a4e858f154c5dc424f893e0bbc5e8422f867a0d0c1a5822f040e2ed424f834716e60a3c05d803d149e00dc1c78675026508be19e8207176a127c1a38b73051e02ec01e8a4f006e2e02103c347067a2dcc1a58bcd06460e141638bb90c72154c30d822f0b4a081c2d984a509662eec4fa828f00e62edc39080b70936093c5e1449b80fe020c58c814d0351093e5dd8bb90a4e107c71986110861081e19e822f14ce2f0416385a5040e13f41a588290b0a163c35b422f867a0d2c5e6834716e60b1c5dc861b0aa60d0c5cb83230f2a157c5dd84a5045e04744148565006e093c5df8a4f0d8a0bbc06e8709107d08be19185230a42146c5278bcb177e0bbc06e87ad0936438c11782c890530cf41a58bcd068e2dcc5dc861b0c720d0c5cb838f072204742b280cd02662efc4fa8a4f00e603746ef455f8f2a0cf41a58bcd068e2dcc1638bb90c36154c36d83230922081c41486c30922210442187030e0a15e42c0857f0ae62f0458c8bcf178614542af814d023a4774259807f13ea0a3c03980b690530cf41c781b3149e148c0994795867a0d2c1638bb90f2a0cf41a58bcd068e2dcc1638bb90c36154c19186c28f2b15bc5e685530db6438c3ca8bc30b16161c58c8bbb035e12443d44795979a1b6c2a9884313f616c42b785b30b5e047c2cb8bbb1632124480e422f85e220a434c85e1071e0e440e181c5169a08bc02a8a4f01ba0e3c1c888290e6e1a6409485e1006e08ba24dc79310521232163c34b068619e41a3834b0ad20ed425584611fda183c3194207867a0d0c5cb8323068e2dcc5dc834b179a186c1278a4f05de06cc01b85530db625441c78391070a126c4fa8053169a0a340e286c3107e21143bb8795090e081c16382c903ba0b4c06e8b9f177e2ec4170856513672eb40bf449b8c36154c1478073136602ea127c03700aa01445a689f5051a071424d824e94cf0d1c19e8b7306962f341a18b97071e0c8c27e85a50a0214145da8a4f026604bc02a8051006e2d344fa828d038a299c5dc861b049f01cc1274a6789fe2efc2b28501176a13f426d84ab023a034426285351fd90596251816494c30ce41b180fe8ec319443b040b386d202ca52fc4d302391d7e101875f20e12976235826720990f2e26c83ca94931484252811c943b281450e8854948f0a54146890a8c7b246c4bc863d12fd2896006800700162892522c93f03be246a4eac9d51105290e00380570966017251cc87f0076217a51bc08502b128d61ac8198821b216c003805711d221ec470800d0016043445e80a101de020c69e4a3389521294518c85b145b00f44724a2991ce23bc42d85d111b618d403986191a71289e0e081bf1ade35940ff8d669447080c78c4a1f92b212cc4354a1d807e221a50dcebf04023b2250cc1ff1b1127ae0df89ea942700f442d4a119b360f846ce4a0b83fe36441f08d92941307fc6ab4a079b0e2b9c6c249eb93d6360a502c03b0082219a500c58f0d6527ae0e089ea93e3471c4f7c3e707d63eda4f5cd8f03fe36824f4c9e9128203bc46749e981e203cc46249e19e4e3cbc1f58d6a93b322a445883c1115922be06e80d7115d275643d81df10fd273e1608f98862f0c5c2c1831910a7066442986d0939b15f42c1898a939306fc16749c5848a441a0a4c5c5038206fc0a4827889d3) (ReplayFast.packedGroup 6 0x1ad433e86708f93112c08e47c58d3a17340b78609055208923c4c60d24a5048e81084fb0bb6323436b81230f111eb6031827e8f3713641de83bb0ce214840d64327864e0e723cac43921291e4e25284b301411e361f083ed13a114ae1ec83d70a5615ba3c4c03323e247840dec0d103791dde0dc84bc8eb3034493f4737a386096a39ac2d506323fa2398c4e5023909d60f981d903e202cc0eb415d8bba00bc13a815d01fd1c8e01782748e3f17748c741ef8bba083c16c81ee8e1311cc613470588d610fc83a46e78dce1bbe010801d002e349a373c6c51ab600446eb46c58032004c69846998f821f4c5c2408f8432023a33dc18709b6045a33ac0630dcd18e62ed85ff89e613142d4c4c10b4f0f6c91e85870ab247c408e45a5864a0abc405879b0635166e17480f302490e7619c839c8aeb161c251811c81c71b1407187308adf16342114569939644d43a686490a2615842c6852b023915960df908a8abf175468c429787ba41ca06ac3dd2375023e2ec918d0052103489a87db01aa016c2578bd9011e0a5a1c2c385072209da296c4470496188a0f6c1db03ae0ae40fb92812376131c50b41eba1fa11cc3c440b383d607b405945238956106228ec6a105b61a42250c4f72371126e24d83e12281126e8658f66891b10fc37744758a4e403a1f6c4db22be0ec21e6c52722650dee260852706f50e860ff81ce870713cc27b8f2c87030f6c91e811e820f0dcc083437f8fd60d4c2be80f10e6a1d440cc41ab820606aa1bec2a905f603fa1bbc25b231e09521bad0e30f410d6e24f8190868f17943f485b68617127401f85e716ed0c262ba835b0da243b434c42c98aae0cdc0bc42c7807a0ba4287812684fb0e141c8827c852f0a74064428d8b0e1222142ceb71df63cfc7b38f550ed23d2a127c49f0a1e00f417780d716a508be18480fe840f0aa42ff91ca83ab162c0d4419d8f9237c41258f448323020414480b882cb03bc174812682a30c2c2928130828f0d940d541298206041e2cb81a681bb12bc91f40cd819a037451e80f51475037607780f1168903365678a2101e62b2a04bc4a1052d02360258f9304963812025c245048638ba024c34b068e0cf45e68b73040e03744fa80490096184c30d8bb90ad212bc1dd846080970cf41a18b9706962f341a38b73040e2ed406e89f500922efc2a785070db60c8c1c886c5107e210c42290e30eee02342b484af16da032402580971776124c382870902fd025e04b809517122c641ae8285090e0f341768a4f009e2d32025c037035e06cc1bf838100962c645278b9f0126013c5c48b4d03be2e8a046cbcd177e1b1441f87dd176a153c2838bb9074e1332024c33d068e2dcc046828517120df41c0810701ba27d41038bb506962f3436d8391070a012404b8a4f1776124c2af80cd1632024c06480c5095e05445dc87391039033619e80dd13ea0d1c5b9808d050a2e2404b8bbb0abe081c5da84930702041c1a58bcd0db60c8c0668bc103aa0e841648bc2819b0cf42b280dd13ea0d1c5b9808d050a2e2404b8bbb0abe0124527837d06ee041c1a58bcd06460e44078816510860b1c07880c9019a01fc01b819d17562012046c565067a03744fa8391011a15bc2af8bbb0952169c08e80950a2604a2046c1070aca0cf406e89f5040e2ed41a38b7306962f341a18b970092293c0468b19051a0642046c33d01ba27d41c8834b179a0d1c5b98565020e0124527822f01920234066802512a205fc0a3800e845f06cc0eac22f10860dd20a8c5b3006e02fc09380ed035501262b2833d01ba27d41a38b7306962f344a88343172e0e3c1c8851f026604bc0bf8049049e013c06781510b4e03245a681d522062f0c5dd84af038a2ee431c861b083e3e520c8c843035e1b6c191839105de0e0c1ae8b89012e2eec1ba80cd006e06421bac323058f12bc5dc85530f29064619181911782201407883c11bde1cd2146c1af020e159419e80dd13ea081c5da834b179a25441a18b97071e0c8c1c8873d045e03240668037049e293c177880503222f02127c5650a3e26cc097422f8db6123c25782c70e090646289811d074216342c78bc317762f3c2a484930cf5041e2b2833d01ba27d41038bb506962f3436d834716e60d0c5cb838f09fa166c2d485010a1e2f045278b63020e04cc0768105173e013c58c8359169a0a34414816582fe1d6409a819881bb0cf41038bb506962f3436d834716e60d0c5cb838f036a0a3c1178073177215a406e859b0a02143c5e08a4f16c6041c414817f01da04145cf8759026a28d458c40dd867a0d1c5b9822f00e62ee40358207176a127c14781b506962f3436d8343172e0e3c19180dd177e093c28e8191059216c45dc849f178616140b2858b17822eec58c83c1010602e438f87230fb21f141f64191871e0cf41038bb501ba2efc28e838506862e5c1a58bcd045e0d1c5b980731772093c2b4828f032211d45dd8bcb06ea2f0c24d848c8a3b00f4291851f149d123624f80b925661c8a23ac385067a0d1c1a58343172e081c5da822f16e601ac0398bb90ad203745df8bcd049e06445dd828f06ea2f0c24d849f071e147429180b90e3e1c8c3ec87c5091a2f041e083ed88ea403c1f6448d870a0cf4191834706960d0c5cb8207176a08bc5b98073177215a406e8bbf179a093c0c88bbb051e)) (q (ReplayFast.packedGroup 6 0x1a4c1b08007001a1a8417f810f0a4a0cec2ae857507b60bb42ab81b101c61b6407683b5235e0dd442543b5919e23341af88c885db12ac0d6853b0a720c8492a833905da10441da867885db12ac2e885fb0c6648ca071c5cf000e15742e886b30d1a003434986a10d6a0d8417f810f0a4a0cec2ba83db01da262c46c899b12fe15f40d786db0b360c8492a839106460ce419e8911127222ec2ab835f12c612ac3d588f505da071424980e313020ed42af84108927184c30b89970bf6453a1afc5010782124c1af459b8db615742ba897f0a76055c0d6811d1176258c24785570a020f041afcdef0f4d0cee2e786930d1a1a842e886b506c20bfc07686b3063e166c1c88321026a055c31e833b06be244445d87a3133518f6465897306bf27341af88528be7186430d89948b7707040df88ef12ba242c51d89348b37173c34985d10d6a0d840e082790d1a1a84359831f0c6e001c00682ff021e14940df81b90d3a089c32f8b810b0e1294254805a8b0f18f449386410c7e265a2aac975119a25fc28086e2867722fc46b87a311350c7e19d8652860b154c2aa88b885e707040df80370452054450e8a3310f503ce36f86dd132503360df81c11412033410181fd1f4d03360e081bf028a36a2052c6c715461834338830505e60d0418f82a501fe1fec1b38789014a161c25380cd0ba6157451a40cd8be648c2052c31f15460bcc15286c70ce20c141a080ff0ff60e741b280cd014a479494440cd85e61b1c338831f054a17ec8e540a58d8e183455182f3068219c4182831f054a03fc1db80f3105202943fd83670f120d34316823b0c26198c2dd848f2122438439c83770d062a1c42680cd022226c42cd89a5136a1ea4368864110391ea65b08b6713661ea24dacb4114fe01c44eb49a59b72419c6f2482995460bcc1a086c70ce20c7c15285f306ed1fee30686c724890ede1b883630d6903ce363867115460c141798341139203ca0a2ca0b140d03ce05281f705e60c7c31683b715460d043638671060a0a9407f88290c1a174c2f986630b76424436a85db0d061ad43c4830f0a4e2a1c426805f02221b9c56780f3157605143fd8e451b6e1104720414583ee017c2e1814513ee269424d8d76934b01044fb431f8d8e479418f484d8bea2e04013805a8caf162c1b2815f03510a5614a86568fb31ae42c486b48faf128c2ba811f0f111ce60d781b513811afe69b816b1af90de650e8a26863f1b1c306863108722a8c17983410ce20c14848869f06f21f6407f86d50d6a1e24187831f073a29841b285270ab615d43eb90e1134a06b408e8c8d07a60eec1bb84af0d0617d402f80f30ff61b9c55d85c3028a27dc24d8eb48b37212c42690e30e721afc5af8a95147e166c5a349b196ba2d0c3208b56934b2a8c363867105e60d0418287d901fe1b5429b87888ff70294088830f047603cc5f78e4486f31134229811d0a722b62079c0a501e60de42e187fb137603644d289b481e7029407989ed136229940ac816b1b8e29746e249ed93da296c8548a2e93db292406c8bea9377170c3fd80d914de26ec0408a92936b298c04189b49363170c06c87fa934b170c3fd8087010a03644d844e393f6138c50d47d98d8e19c430689a50d6a1f6451e47a989fe1ea24d2d179134926ae0c384db13d203d444146bf8a9e1afa3d4c6db0a9e1ea24d2c2f3071249523d4c7a921c61afa4cfc1b50a02293a2cdc4ff0b3520a630686c7054a06dc92280fe8a43156c2c2811c8823148420847fb8ff620a45968081171d20a6041808515e11fee4fe882913d9170e3fd89ab133e021c4d243799cae393c52e8e5481e70de42e180f501e6280a55dcea31d5229747554a9595762b243208a9494b31b4c51a4a4981b22922179d0950c1a1b1c31984ad0ce22a8c18282f30ab62b6c08e853b0b121ad419c8a59231e0b3a56dc6c70d3e19c2179c3050c1a1e2491a8367067203fc2e282f295b31b4c3c44a598be6198c1c4832082e327fc6d481ff1b2104960b8851114b2049256bd1e5200205ba1e9c5db07a50b6616e82d901fd0fb6002801707c61bec42487b707d92b3e308853d08612b2e6de824b1ce90c0e181822a8e1309b43844abf87c62abe23587ba954f120c0544a9d80423a8a54ccb3d22323dca548c3e1221d0da616a928e85af0a6c1b482d681cb004c0724a8181fe0a940b64a7d8d3a17542af90d70d2101d6111840d00e913ee27d8b9294f74a4c53ccfe5206529de36386c908b929d60098ad48a570fdc2954a738df22c52538c7570c2214f421c843708c6462a536c0a1155e028a535c00909a1299e13690fd226e42aa271c1fd04063b52089c84d0fc6138a067c1110226033c0d44a4f893e1ea2524c0f101e62c22314c3c113c105f60be822688af159c3148456947b19fc2604a3b838a2822518c669098128160e081bf140a27ea497c0d701b224ba086c1191462043251ac69f023928861548226942f19a493c4a0993fe281c1f583e31f2127fe6c28f8b04023dca4fdcd61141235524facd2b1a6e34c40ff83e11a5a168469949b38af215ec5ad48479ee63de41f08f74907f0f846b448298c8227fa2cdc0d90b3520762bd8b58901738cc1228e06900b0ac487947eb886614e452447e9835a14e45d247e78a2a12ac27891e50ace04723eec4ad02391f6630686c70fe6) (ReplayFast.packedGroup 6 0x3ba0ccc05d01c60d9c08b8161032f07042e78279099e1a420b0c0070016027c25480a8826f070413d80990a0605842b8805d0ba2002c07186af246e0d9c35481170b9e001c91e848f0382065c0cc84a3095612b44d181370a921a4426782ff05f60e7417182fd1486063443d89a11045066628186dd0ae225c446589190a9206bc1ae82810e4a021c4b241978132140c36e816100ba174400580e30d5e48dc1b381170b9e001c91e85470d220a0417f82fb05fa0d1c52180ef117a23a45cc88dc82c3038c35783670d5201742478099001a002c468898f132206bc2be86dd0a060bb44b585530b5a1fb42849081171a24cc19c8321026a05840cc81970a720d741ac807f05f23f7448942ed81c61abc02e8367094612b40c882ec822f003408b84c4867701cc198c03f13e90c9e281850112bd0bb64bb898d0c7e247a09bc97d132a18fc492411781c61abc353800d000e045c08782fd0d0203b402e809922b246e4646813705da0c9c44d88b9035e15f445b86dd0b8216cc2478007038206fc27087e1104e2e343d388a30aa633c42e288ab035a12bc4d191a8864f06fc2e7926e85db1574281817f116d04de07685cf000e48f424782ed064e15f409b835303321d4c3aa90e30fc6138428187a113310c9e0d8848f11aa235c36e85030aae496c2bc88cd0946129c25284a90502232c46988c910b201fc30a85e300e22ae2176c1b1118e254c4aa857d0dba140c2ab925a857b174425184a70c610a760408a4c84ef0a7413b4191800e0704005827904f60a74050405d81c6157452c805c824b001c0e081bf2199017602e837481df070451382bd0321030e4d589e910f1017604c80e30aba003400381c106da030c1cb82e30d420bec17c82fd021e1b4c08e82790b9e0174092860880bb13f4003866301de0634092805c831b0704176818d144e0af60fe8a22831b070460780f3064a0a1c133826b064e03c446a88c311a617947cf82bd03190c9e07981c11102225444985e50b6e3e7c41982bd090d0c9646080f110fd0bb60e081bf03220c9407888d511820bb44694325838206fc44a889310fe0bb62f282671ef106460e081bf144e3c0c1008f0c81df07040df88bd10f6237407880ef04ce3c0a077c87b11be23c407789a1024b146c33b40ef9e460b0409240c381c60db42ae800d000e0704170810f0da61a0408e851f05d90266071855d01de1b4c04c833b02390266071800d000e03bc08b810f05fa030c467836d03821a044c38099123a0d7424786dd035e001c00581bf066203fc112832311d60bd419286e9090e1c0c419834703222614193844908221e4c4ad4191a512472c436895b007e06421a3c5cf0c1212c45bf4331923a0cc41a388eb070a104432d8b7e882309b41bec1c1037e0df410082031cd10e16003800b0182027a1bec1c1037e39cc0fe8e7e868f0e4448e88cf000e070400585d1037e0df415382a104522614436809f120e268c04089690c6a18640398dca86630e4448e85cf000e48f416888cf0382002c0df833103ee0df4153822910da027c301808107ba350c5aa8d48866324742e78007247a233c0e0800b037e23ac193865b0cb2348c25384ad12b625d405483b9028a021c6a6432791d6261c0e085cf130a18142f282671b2d026624782d1000e0704005826104f60b5c13c829d053e01fc3c980a111d60a0c436898512b6118c17a80990a1a00fc5fa8346862309b40e083108187038c0e0800d000e03bc08b836d04c6247406182f104da0c461338e7685e3001c005859883370c9c33940c3919e038c006800701de045c1b6810f05fa098c48e835d0d02261c0df80c3129a1aa435783271312260c4988549066215dc1c282f10335030e01b848f130e1b7446781af037e0d4c1888231120e48ec49882f1114203fc14180c30dd221b4381819084c707042aa827881df233c071855d0b9e10444a682630da61b5417f89410d2214ec077888f0a4a054408e82b5000e0704005857b0afe09e448e826d1cee166605f809e8aff0704003800b0186155404f891d04da39da2bdc1c10afe09e42bd457f8aaa15ee133891c8aab030c00381c1001609ec14d879300b514ee13180e30daa0bfc4a088cf082225341a981c1037e14ec7828f1104ce247413c87f705360a7414f890711d621b44c2824504820b9c0ff81948a7710444a6826301c61b5417f82b5128114e60df8343059d098e2e786a104c62be4498432583820a1c13c891c84c7098c44786a1130e1b741cb8387119e10444a6835303820c9424982fb11d609e448e8287031a17842f285e9130a472c4ad44938d420dd62e7869084c71a842e782fd0d21066e36d81af03821b0441c88450ea2121c0cd828300fe098c1ba441181c60ed63579274870b04d409c8321067a22c21bac0ff070a247219dc00d000e043c28f852505db269c33b40e38b9e1a3450b80e2822718bc12c40e38b9e1a3435086930aba003400385d10d6a1acc1b082ff01da043c292833b0aea0f6c071815705da0ed4208837512c2262446b897d0a020f0408991ae8823226c45883b513b222a48d785010225055e0ab92b8876b16641da437581c6173c003855d0ba21acc346800d0d261a8435a836105fe043c292833b0aea0f6c2ab82ed06ea0ed62ce857b0afe15544ad43758b9e1a342e886b50d66))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8c62e88631037e09643948231019f243c067897c8463174431881bf04b20704138807f04f6477409a87a31206021447b40f18ba218c40df825910d2259445587c70e52033e046809d88d6202a027c5d10d72030c2e78007247a015402784a309520af4067807f013a03c41798949123208c43e342f3837e09640d582f3113e2a3445c807305150bce0df82590e5209c448789550be615b40ce4271837e09643948305066e0a2c48588fd04e218542b6428b851e17cc4db41ab837e096442f886504622172078c055009e173c003923d0ba21ae406782bd037e12a412c86910186067c07881ab0bea0162138c90b113e1ca413841ab837e173c34886a1038229f4114410d90ba00f443e40f18952128c00385cf0c0e016c1798a28819f47742a18280809f173c34886a1018601541b985b3000e174407884af0c62043432280cf01da013c47788eb11ce23a4472889d0dbe15e418281b106bd013e0e081bf054e013c112410d8b9e001c91e81bf018202fc8508259053903c62e78007247a01541b980c30516002c05191dd026a015400385cf247a0dcc061828b0d221a840e081bf0356016c078869d044d03c6003805b0b9e48f42e8828305421714319810d036a03c408b86db052207842ab87a100de438c483831191fe15e44cf4291837e227c4ec808c851707042e882790fee0a6c319829c8357173c34886a100aa0dcc00385c10b66002c0bec0a30c8a04cc0674117837e2624487811712c1017619b805c818701541b985cf000e17042d9800b094e12d414580a30c8a05f417881ab0d22033c06181328357002c25a84a7000e0dcc14580a30b661a040d5829085e3173c28e42ed8ba2173c47f842d11521e8c4b0417d801612d42538007014612b425883b90ba210cc2e7923d054a1964154865b02aa04dc14e82db11fe10b44ac817d122d0b6e0e085d1037e00fc0668a09141627d46d68db51b2e36c4126844704390a7e0e081bf0bd228241228db4853b06fc47588db11d2045c4724291800e12d42588059095a174407f90a1068e197c3668637068219ca145c1c1053e09e2131c373000e0704005839705b609e40518644832f052c35c418d92161854487417d80e602142e48dca82ab06fc436885d10d6219c08bc3c1011904362e8863310da218c438887510d62194433885d10c20f0430b82af1f8503c649f8979129624b436f80e3869e169204cc95b064e25644ab88a911fe15e4453408185a6492a02ec7a10aae1d1a02ac0f10d42045c2e7800700ba48f404c80e303821b543408055032e04340aa808102cb0a6c13c408189521294251848f001a001c00585d102c20a0491b84350d4e1abc318808111a6232c46b92c10c2a3c9418c8f0081030634131817d122a02040b2417d8afa06bc5268081122e24644928501065605f2131c951053a24820c6c57d035e21a4433887510ca1404195887102fb154c36f8615052105960e0817c82ab07040c8816102aa233448d89790dbe0a2c0b2886b010205f61338e4e82cb24fc48d8357035e001c0df80ab054e287c85180ff0a0200dc027832311160594174921482ab06440b0848f000e06fc2e7818d02a212cc15390a302fa00dc02785e104c6021c489891710fe14040aa873f02c9098e460863f11a505460a888c1010a21620c6c1c10016174472a8e4f078211ac1338e57122e12ac2194151810e020c42f410d822e03c402e80990b9e001c91e80e30d02015436a8197021a17d4521410d8b9e054408684b3095e12a430383b901de239431488e8821b001c0e0800b0ba204343c984a5095609ec219826305da063401d8a3910d618fc438418d83820632176c1c113aa170c7274263838209ec0ccc8ef11d218fc46e410d8b9e181c1bc887b10b62394086803d094635bc6b583b9107d065e0e0800b0ba2129c25684b50962064421980c302a203d40868a1d031b359c6b58d6d08d62912086c10d10f503d635081c1037e065a061c4b50d42001c0e081bf026e2e6c510405581c603c434086d50d42045c2e7800700ba48f404c81c1037e030c0a8803704c60bc40c68055009e03d40cbc5fd144103d607a88c110b2234c0cb863f1199065e144848f001a001c00585d109460a0446592370d4e1abc46b92c10aa6185419586c310821c0c13680b881eb123c00585d1035e15f407a8913128624ec43186df0a020d6c38187ef0c7e24fc2518281127a48dc2a986a7128906361788007033204dc0c680f51226250c176805b0952065a176c4a5032f18fc49f418d8382002c2e888c51182077c0c684b3094a12ac42c88cd086628da0c6c8d30382173c46486070bce09b473f4137800e12d4258805a81e3045c2e7800700ba48f404c80e3038204dc0cb86d50d2209ec17f82fb05c60be417e8347064a290c17680f10a0a22f40c684a7096a12c44668a1d10b223241e080851a910bb65218347038221ec44a8503031a129c25684b50962222c1dc8a1d12ce221c1e08a0b1b59065e08b805d032e038a0ccc8e101ea22f209bc11700ba038c09b819782c20dc40cb4137838209ec09b811700ba026407185cf0daa1a4417f82fb05c60be417e8347148603bc45e887b11c6237c46e81c1037e0c44118831906fe0b0406d8f03161a393209bc11700ba038c2e78367033204dc34882ff05f60bf41a388f11486) (ReplayFast.packedGroup 6 0xdac17f810302aa044c14886b50d660b5c0ab831f094a06ac0928305045203c443d4291942e013a089c0550076013c35081490bc205542e7869306d60bfc0818007247a128c255812505ae19ac33486cb01fe044c1dd81c10bc206fc11485bb055a09ec0cf856b053a0a4427185e7125e221a16bc0070382002c2e886b50d66057c32b916101460e4413c41558ba20b5c0a6414980aa00ec2e8814902aa0b5e92381658ba218bc35a86b306ca057c92a4155829212ac25180550076173c003923d037e09640aa816505ae0a4403782f39222242c31d890282cb0bcc0b2858685e706fc12c80070382173c303805b053a382469b81fd1c29052601d85cf02921a4a0d5c3110356240215ec1bf05790b5e2ae85d10296060c365833d0d6905260df8149053f09640a6c5d12321052e2e8814d02961aea0a4c04f0d4201541b582ff0076003400381c1001617440a4829f0146067c13c839120fe28c435a429f829200ec138c1c104c709ec2c3414980aa0dac2e78007247a16cc0a48281086a06a20a4c055009e1a841b582ff020600ec23b855f000e129402c85d10c6a07040df8229025228740a48d8b1a6e20dc6da4129800e1294254805b025221ea027c03b009d06761218a7a82fb07041b7910882cb07041b78164826704cc4c985e712bd04ce2f285e912b9013e2e7868c8077013c340803b22b204ca0a4c1c1037e36c450c8d94826715740c18343069619ca094c4a301e328cc51440ab96fe174405584b3095e12a450f83b90c6a25ec47489030187010414f404d91e2216c43d88e711da144402640998c7e23a201dc04f0d020b4406185cf000e48f402a81c10016174404c803b13460d1c301840f05f60b5c2528405128e10cc051863523ba045c0788149031a06ac187819b1352385a08bc00d001604ca01dc099018601541b9800d000e002c2e881bf025200ec3fb825908aa18c41dc86a70d5212940b380a323b900ee0948099009e030c02a83730b9e001c91e848f038206fc01d84a30956112c22a82630522055417f810300b208a414e8a47143a06748ee807f01721c84871817d0f42045a0cec04f00aa0dcc04c826305fe03b4061800d001604d413881338d4e1aa40b3403b8d020dcc247800d000e070400585d1077218d4252840704c60bfc01d8279014647740db81670d4e052201dc10301da07040df8229077a0a0c1c882ad04f601fc0cf907f02661a9c337819d12de21a4473888900762d220cec1c1037e08a42e88635035608c416484e3033a0bae44f88f901ae21f20cec5d1001610cc0df819d0646202c30c841f12f10b26477861911b508c66ff828b0ada238a099c5d1001610cc31a80f1031a06ac118828b10b504a604c804f00aa0dcc2e78007247a002c09484a5082a098c17f810314860b5c051813283570c44164889e83373a7474984411b9505262e8800b086603c411881aa825302640278681018601541b9800d000e07042e881bf22b246e4262810723ba04a435386af05e201fc02c82290ce648ec0a4863308b60bcc4b788e71156255c4b882f50a1a0baa04cc04f0d02030c02a819b0d4e19cc2e884af095218c42e78007247a12cc1dc860301e60dcc24781c1037e0be417f811704b203b40818291024a06c42ab8229053a0c9404c832709c605ac14589f5031a0104444432792b6257c4ac850319f902661dc85cf000e48f4247809909360332192c19f0b8a03120cdc04f0d0217440df832503361ae2192c00d00aa0dcc00586a902ce041c8ee82f101821b2c07f432392d6253c4c686190ad90c46191806f06210c8e42b807311550af641d8243048a377a0cbc863055e2192026c1b50099044e0df811282ff36bc3288dac809f013c0bec6a724e9013e02a804f019e15740bf40cf8ba205340cb40bd9fb20f8c6da404f8b9e1a440618055037e013c0be825900aa030c2e78691009e0af40be81f7017a12942548607019e0c143948311859221a2182c00703ee016c2e78607077217440df828b031a2bb41988868831b17cc0c6428b838206fc70b8e0b03fa34e2067c00703ee016c1dc85d1037e215c44f88ab067622a205ec0550186173c348804f057a002c0be8007247a17440df8433017a0f7425980f1019e215c44f88ad117202340398335101611b414540cf8ba2002c21980f1037e0b2406785d1001610cc07882c9037e0c14046880b0c36382c23581c70f750c162e8800b086603c442e890b120608c430a86af1c66107c48442c98e5201dc42e40bd80aa030c2e78691009e0af425b80bd017e04ce8ac91dc817b003402a85cf0d221a842e083730b6604cc8ac80bc857b05f40fb86a10b9e001c91e85c1091e128c25584af00b60af452381550522045c36d85570f4221048718703059201bc05d813314390b26483831112050af60df825882fb07dc3508373000e17042d9800b0ba20af43188633095612bc3fb805b02f9013e1da804e84e3173c003923d091e06fc12c829102aa06c408b86db0aae09c4483890311fe15e41af4271837e023403782711015045e0df8259022e25f2138c06f05921d2c3838703108602dc370846d0c2e25e2027c5cf0d22030c02a8373000e48f42ae81c10016174435c804f0966129425587eb0c6203c4118885b02ca06aa118c5d10c6206fc12c8231113e22b404680730139)) (q (ReplayFast.packedGroup 6 0x964309807111020b94197808106ee20c41c786cd110a089444b834f10f61b6c370829322dd020614182a105320a9443d89d50616224a038c1bf0682171412a406f910e215424f8877000e01640d9806f00e2028c43d8a1d05ce0202051c1c1037e0c042e2822480e3215443b806f051e08ec443849f000e01640d98881015e287443d807121420e1c1c786a10352458444a807f110a1b7405b8703073501c61c8829b22c2289201ec00700aa016402681c1037e04d403886a1012e00f4441885510ee2204172832f014608ec147806f015e287443d80f5044a08a414d88930bc221fc36f835702ea0654078866902a9028e01e8071037e21f408582590d8e0e3201ec05500e2025c01d800700b2013401e810b071a19a407881c1037e1b1c34e82590452281446d4097807619ac33f838c807b16442ae8517023a123c350800700b206cc01e892b1252228c430829d05d201bc040cc01010100f63508135007a025c454806f10cd025e2c8855d0a2e047411d81ab094612b424781b30a1e025c03788ad116a19fc31d88ba812f0cb409a885710e221ac06b86df03c2065c0af886f0a9615cc3fa8176807b0cb4177800700b207040df80a3033e02bc020803d10b6215c11280d70506025a057c1bf030a34ac1608d2681470cb417781c1127622a443380d7051e025e61881e11ba60b4c0ba4071826a001c02a8059009a07040df85cf012e03bc03882ad04520aa41c783010bc20ddc0b280a312be221c49d88a910ce24ac03780d703c202bc6e940a3809a015409a809701de01c40038059055a0c040e081bf0452178415485cf071e0ddc0b280a3112a21cc45b8127126e0a3c12740a3809a001c02a8059026a025c0778071055a0b8c18081c1037e08a42f082a90b9e0e3c1bb8165033e06cc36e850d02fa095c42a81b511020a3c071888502be22441848899022e028a12bc1c1037e00f442b886101ae07840578dd304863afa0f0c1bf1baa090c760419f9106218c452892901ae1ff20bec19f030a143436e81b302fa215443b849f0101067e0e081bf1b02090c6964185837e360c1218d2e82fb0b546654165800e01640e088fb121a23fc175887d021a355c6ac80af85aa1a6a038c00700b206cc0df88f111c2239443d885b113a1b7417b803d093e020446d807104b102060e08333051e01bc05d8d2d010234ba038c6130c5618b447988e70aa60cdc3708071015d03be04b800700aa01642e881bf0b9e07dc50e8609009e03bc09385e91152219c038806f085a209447f4127837e21cc45b807100de25bc412890c81df001c02a80590b9e07dc3048a1d009e025c327804d037e362c12180ef10c6229447d8071104a24f2077c00700aa01642e781f70c1228740e08d9713d6013401d84db05aa077c1bc84fb033e36b45858d4c812f001c02a8059009a00ec0c384db038206fc2e7860301de052c309817d143a04cc4f5804f1b2e362c0fd824303c2049c24e8097103222548408448824f07046cb804d127623fc0ef8165030a245a04bc50f093a025c40f88630e7a0b5409341e18382365c02689431216077c0b28921030b0dcc3fb40978a1e127440f87270e7a025c09382650b3d05f60e0800700b206fc2e7860304522384472887b10b62684477803d204e365c6d0881f05aa1cf4163414b8382001c02c81bf0b9e180c11482590296239443d88db10b6268444e803d00de34da0a5c1bf04b2173c301800700b228744f5804f026636d412588fb1b16092c00d8804809f07040df804e81df07040038059037e173c30182290ba210d41dc814d04b203bc0d5814b143a0a2c4fa8d2b048a23fa0a5c8e5142628a2085c67f0075040e33f86b480ab015427b803a81df06fc12c887d10f62224094885480ab06fc02a8391072e0b3c01d859100aa0e240d380ef0cfe0e34334917881e3040c07888a281df00ec2c8855d00aa0e240d3839101de0614085412980e61724145410b801600342a0816681df01342e7868f0d5219ca051c89703c221da02ac03b0b2215740b180070016174402a80a3034a19140a385410d7501560e0836f04f1013601d85910aba001c0e0800b0216464c1b584cf009a058c28a811d096609e4051404d8076195408581c10d16052c1b582e105fa0be4003859105f61574134838f0d0a04d4267800d001606fc2e7860900aa047413f854122f203dc26c825708b6013425384a9025206ac077404d809a12d40be8586809b173c30481ab01de23a45b2804c81df07040df80ef143a138c4f58d371a5a1da469542d7800e173c23c83d680ab144c33b403b8076157402a811d001a270a156c1c1037e173c85082290552180a14ec037008200f446f8861054e42820dac87710fa01bc42a41b3836a06cc42a41a18696033a09ec00700160a8c14c80a282270aac94440f1820624bc440405581e201540e085d10b9e162c2cb81130d660d9419f8321034204f2148ca1d10b628b443d40f181e20e3c0abc55d03090556449887d0c2e225a0a4c2c911cd03c61c7838700aa03c48b0811305e2069a089c5d10b16165c35d4103935e22bc44640f189260be435085cf0d1a045c339404f9a5a4474695403b809e129c25a803b00aa0a442e886b506ca0b5a027c03b00aa013c0be84a90b0d013e02a803b009e1a840e085d1037e173c0a485e10d26) (ReplayFast.packedGroup 6 0x2c01e8261000e0374054826d017a013c2e785b3010201a425684ab095e181c02d8055013101a600585d1086601bc0e080c10772101c202809504ce0f74034875f1d0103761368261009e00f401d855d001a002c0b1858d023a02040b084a3077209fc06040bd807602f413080f7001a002c13f803d017a09842ae811d02c2013c040803b01ba058c25183b904da030603780c1048624040cd8443088e3a3a06ec0dd007a02f4130855d023a058402780ef07ba12ac060863f1206287c039896481df037401e80bd04c2157408e8161009e020400385cf07ae03bc07880f50c32040c130804d010e12bc46540f1817a09b401e804f017a157408e808101ba03bc1308161038203c425789650c32099c74040f180760374078864f02dd03c600381c1037e08a402c84f7041103be31f890281bb00f405e82610aba04740b0804f010207dc01d80070382173c0778105020e081c25384b507720f5c026806f01ba240c133815881bb03c44b280dd10d5041e130816103ee1574469890b12da041c0b184a9077203744384107800e07040df85cf12f2021c03780f107ae0fec1fe8228820b09840b080070b9e117c25684ab095e25e448583d7009a040e078806e81df0034005827e817b0034005827f017a00ec07780f78b6616342c2858f0f12484c2c340ef809e02f447b803d0aba001c2e7811d0102058407784b3095e12d425489191242246c1eb861901eb03d4239846f1fad03d60df80f11ce903be0b088f7000e06fc2e780ef08be12ac48d804d07ae03c4738846b1cdd03c607882451d3103c61228a4081df217c47b81f7038206fc48c80dd0772101c202822881bb01cc0e081bf0b92372c7058e171c52429c01186f6817b00f42ae80070382002c2e881bf04f60a6c05e8279070e0d8c1db8227015e1b1c08e8793017e342c05040d98632417a06bc01f00423032063c03d007600340058585018d033e049833f015d031e2d180ae8183070413682671b7d02f60e081bf053608941c3827880df07040df806e816f1454259811c815f00ec2e8858524cd02ae16a89a88147070413d409f84ce39e204bc2671cf502560e082671a8501de09989a080df099c73440698382099c73f40558382002c00380a104f606fc026837d008235040ff8d42809f013c0df82590c5e015401d800700d201bc06e89df00ed01be034804f037e09643178055012600f401d855d000e002c2e880950946025c21486b30d720d9c3fb809f00dd01a68468068812b0704005803d000e028413d804f037e096431780550c5a0254052866d00d1015601d851500a901be251806e812b001c02d8b7f0016027c02680950331026604c88ee812f108c22c409582660102049c03b0ba216145004077837e0964027862f0aba174415184af10621f6408e4069809e06fc12c862f0076174407b80690149015601d855d0ba212ac1238a010239013e0df8259009e18ac15288310ba2015435c406fa186047202ac03b09720292027c1bf053d01360a8826d123501061be8d4c807b00ec020803d0a8213dc690403d800e157401d8591007a010402684a9023a146402a404d8076013402084f70c8901362e8803b0b22157435d804d023a00f40208365009e12d42c340558192031c1538268809f070413b404d808200ec2e886bb0b2213b40a3404180760104026859106e613a2026c5cf0076010428b804d0d1d010601e8093012a00ec2c8855d023a12d42c3803d007616442ae811d0966024c16b80bf018213dc0e081bf007a00ec2c8855d023a12cc25a85cf06e619fc3018229009a041c8bc854100aa010409680af061901060df838f097e04d425984af0076045c1768041153619ca020c4b5095e174431a81c1037e12cc2e7860304520ee4020804f00de2274473807711b501be2e78603026602f4066404f838206fc25984b50b9e180c11484af02aa063492f80ab0c7e25b2020c1c1037e173c301822900de05543728041009d01be0e081bf0b9e180c114828b134238d202ac00d001603fc0db81a102cd00f601d8055007a0414104803b0a32001c02d812c807b00ec2e8803d00de02bc05180970cd616fc08140af868615740c1866f019d028e02685cf0d1e003426186a70ce101c62e7926124e501be01e806f0696055a037c03d007617440678673020615748c04069897201c201ec03d00de16fc02a800700b2028c034823b009a00ec2c8800b0ba2173c04080af0cd619bc0a58609077617148a786650356129c15e8231086617243bc88aa815f00ec01e806f0b7e174435a86b90cfe4012037c03d0076174403784b9015e19cc36591610d7613dc08340af8076174425c866900e319fc359406f80d203c405282bc80d300f401d8591037e01a412c807107120a940d4813d00de144c052406f8aba0474251814c80d301bc01e800700aa0164026803b0b2223ec47f885d113e04342878081015e028c46d82b911fe173c03480d9120a19b4304890d0bd21afa034c1bf1aa6349c6ac8d551ac601a458e40af913e07040df82eb11f2349c6ab8d591aaa3024197806905a60abc0bd8484810300ec2ae85d10d8e029484a86330a261f72038c5d1037e173c12c807106ee20c436686b5007619fc07b406f807a001c02a80590366013401d8591038206fc2e78883110e215443b806f10fa))) (q (q (ReplayFast.packedGroup 6 0xe648924229800e2df2113c44f0f910896003879e842f0984037421589b20292107cc8d09ee131c23a84c4841345d48088fe082af1f540ab420789e60dec09d409d8bbe130404e84c483df177409d84f3013a13020f0c0650a7e0e8a0e7c01d002e34a20d5c023002e35920b8c17113fe06ac1018fa68363007422381b0838310e48de41bf84962baa066c535019906de229844d023906d675f801b1ba506ce00e8717075d06c68d1874e835f00745bc41ab83fa27fa0d4c2010bdd06860fe81ce833f0b045f64199841a083c07f4197848640fc37e8b1283232a0c59291e4831b0a84117409d806a02720c2c4db2371060e26b811c82fb0ac40f2417b88e63154849417780ca034c13f4175a4fe41f426d8527202905be137908902cf41e48ce41658a8204ea0a0c1af036205020b0c4c30a4e49da0afc02302bb1bc437d87cf02af1edc8b6415586c609f419041518a0e13fc529414d8b9a085c35186050ba247040f7811522a9052e33c8637098e26f2043cb9d0df61f0c1e4808718390526125906a828f110c0b5801917f504f609e85cd0baa3e2c00484d9200e14f40a2c3bb073212f209ec13d0baa3bfa09ec5d501a23c3476480210f623e442e680090a7a177421b92371ef22d2c739847f026e047418e84d70d92165209bc4d50267139c25e412b824a04aa096c70b03e104a68868088824f0fd48374125860e480a08bc26d236504360ff801f1ff9042e00f904e820f00546b441058036370a081d069236103de1228a6681eb11bc53340f393a63f9488840f185a22bd2077c2c10ec50376889872d2501033e10090a6813f09b404f40cd8a620472065c43f1ff20ebc26383dd15ad031e26380a48187005459a40c186d6465205fc2d902b902762ac91f1013902f634e85d502da18242588412816f02dc2b783d6816f151488040af87021a4a04dc32b0135028e00b8a8a814327bc508409d806a0c5204ac01d23a5024e2ec92268107160c8d7408180421b12021c02b008501de01790b080e700841f440718ab615d2037c5d9236d01a62ed912a80ab00ac200404f802e2ac2026c69d0ce20d14541404186320ada01ec5370d561e6a01dc005001b175c295400b85f21a3a003c03b008213ac006800b008217042d8800704fe120a003c03b0082145c02785b1010214542e084230a32157400385cf07ae0154034803d04d209b42e7860911ee248c43f89170186237201ec03b007a013c02085b10102145c28986770ce21b2c02685150b8207040df85cf06020a9c11392130c0501a602a807f0145015601d803d009e01042d880810a2e144c33b86710d7a1b2c02685150b9e170428c922d0572108c26d855d000e01541348301024901562e7800707ae070400581bf04520154054826123b203cc03b80691b6a3ed482c8f9680d307040df82290b9e001c1eb806911b623fc48280cd14120e9c3794069837e173c00383d7038209147c88d8b1ef23e2c124823f07c623244ac88870ee616044594055838206fc11480cb012a01dc74f82451ce5013628a85cf000e0f5c2d885c10846146428b81c1001606fc050805900e208a41488055009a02546a782451a8101560df8fdd059d0106027803d000e002c2e881bf0b9e02f4020806900aa01bc219909500e612d409b84b107ae0ee404e808d0126020c2e3880b051611b4474408392ca232c04188688127092c049409d917e240c041885c812717440058433037e02342e4880b08da2592039c04f00de425402a8069008201fc01e855d023a02bc039804d05561982039c1c1018101be02a8069008201fc05e803d007615740e0800b0ba2173c2568521023a0f542c78093015e1e2422b865d00de032c060804c80df44d420686690c110156034804100fe00ec2ae81c100aa04742c7826280ab01a42d9805480d3010403f8069017a013c01d855d000e07040b1858d023a020425484a70946016c13d88dd11ee2464490885f0c3201cc145404180d202f4027803b0aba01bc0b1858d023a02042e784a70c0e001c254805b0382027413d88dd1242245c2f38040813b128c1dc85cf094e181c00384a900b6157423b8313013a236c47f82db10b902762e78607000e016c0df808d016e027447788e510b6239c51483e700e62ae204ec3b90516171c04e40b78772173c303800700b6052404e81290c3221c204ec3b90ba2173c21682db10d101be01e803b000e002c06380550b1e02bc13880a906c6064202ac069017a013c01e803b0aba001c0e0800b0b9e0474040806f095612bc02d86070142015413d88dc80df001c005806f015202843c982d7032202fc1b882f3077217440058433013a23a44bc89650c32171c145409d877202744b6863b12e502760df808d0b9e181c04e82c90c3217244ae8447019902760df85c7013901be2e8800b0866157400381c10b9e09ec47b891b1232248430c80f522020f5c1fe80b700dd031e03480bd009e00f42ae80070382002c2e880c7023a020425a8137096212b405083b9086609ec03740c780d2013c01e803b000e002c0df85b30b0a163c3c4917b11ee02a404c40c186c626e204ccacb048609146e54095838206fc46d88ff00820df40a2406f91ba23dc48c812910bd01a613080dd00761574034811d0b1e161c01d858f0b0a1e2406780930cc20e2410a80c680d3) (ReplayFast.packedGroup 6 0x40e48364209800e00e4843818104120b1c122819116e22aca0c8c245004610fc8918190808f13dc02342c79ec63da4011846b04ce0af6376823d901a4212104c69d1e7a3d1479f843f047a0b4454b82088303001c0c0869d037a13cc2af86910daa1a9493682e0855b19442358267092902de0fe80b68493099c9498fe5236106ee26c82490375091e2208b1e847b11ac67b82670ed61f320f2c031048e0f62093c2450439046601984f50dae03442d440b78dee4a4a04dc5db07f200ac05b83d88123001c2ea869d03021f1430482fb06021a3c0b99216807b088c324870108fa02449434039813600f401c84d9224a102c20387768137046401e809b1e9a03062ee80a681373d7c75c81271eca026c7b583e101822dd405240c19ebe0ab404dc119007a00e42fc85d5057a011e068823c807b001c01c80470bba026c2e9803d04c5026e01c80470bba06b477e8d7b024e3d947af83e303ca105475c811b1ed6424416384bd09821ab429b86ab0d621a4c34680c10bea28ac5298a5114ae295452583530996026a163c4c7009d079601c80470232049c10982d2835b001c2ee80d105be131434986ad0ba5011e6bd8f57024e3d947a681e51d720b1c77e82d5035a3dac0239045192106b601c81ac858f35ec0f280390eb1079675c8f4d05923bf47af8f570072049c16381e485933d7c01c80d1191a13142638eb9034642e47b542b1800e060202fd24f226a0c0c11187db081a01d45d28279095e017a11ec1a3098906b62048263224a401c2af8589035903ee3ad80fa8347001c0c086ad0abd03e61f18cd4807313dc77e81271eca139c01c85dd023203e426d80a71af6061c7b590d50f7e1ccc1d58eb8830f17740538213017a060e1e5838a82333d046fd8f57033e3ae208ac16d0c12106c2078183009903e601c82d101f204541088029241104560938f651af603e4168803909b6139c08a8f6b21aa1ee43f881191ebe13648038523077504660938f650072177407c82d11eae136c15a871f1eda2a440bd81f7233e399208ac0070bba084c41791c10d3a182408a816c81f303e47af8f4105a23d5c01c84db024e3d941e584d91d72007c16083bb07ba0f1c3dc85dd0eba277207dc04d059e2a0a07ccf4101f23dac0938f6507c2008c4f140f99e820b4401c8a69074a3d5c09384e7017a07dc07c82c11d7103e60118ffe810f131c87f403985623d7c26d8f4d010e3dac0d18f5705923d040938f65079613645359007047a0eec01c912907ba145425580d10f7e2d543b984191dfa1ccc0fb826103ae03ec07c81870232015c2788aa722750b260ff87671d710ac60438f6b024e3d9426d89d10f86283c75c41a39e9a068c7ab4087810e3d320d1c2d509ee3bf20d0d09b1a2e0682043c5d5010e3d7c26c83bd0fce0eea043c4db05923d047ab84f71dfa0b5434e84f109ce049c16b8223010e182426b82b0810f001c1648f41024e136c2738f5709ee3bf416a82d70162174c7b2804d23ca2a0c1658eb916c600840438e65004a189c0d1825a85af0e947b28d7b017a0f8c0fb8b548593136c27b84e709e23bf47ab82d505923d7c26c91351d7245746bd42c98d3a049c7b2802317b635ec16484d71d7204743b3840f24390b2634e91e515060ae459981f70c121b24158c40f0239049e2ed82b11ebe01c627983cb04c6401c093807107b50ac615883a505920b5c2ef803509e6187494f91e10a36130409f80a51ed90b5e1588f4d0bb60a7415642c98bb63d5c7a082b11ed613cc16b8f4d09e60a747b68eb9027e1da426084c51dfa00cc2d34247848e0f5a158c2b11e820b247a682db806a0e2a164c1dd05623d040de84f305910ac627982b11ebe00ec93f42b1939635ec0de8efd05620b5e04e813f24ae3db20f2c3a505aa32447b5803703ca07dc169c0070302157c05e86ad026d0b262eb82bd8d3a157c348836d04420b82158ceb91e9a0af415882c7a15e1dc215ec2d51ead0ac60fe81e4855b3db47b5865104ce37ec223814883530fac0d442ab83e245ec0b642a1800e1df214dc533253508fe205823e81ab001c2ee80d51ae60a747a282a10c023d0414d82a99d5e11ac1528f3d04bb136480383bb08720972152c021151d0a8600381ef1e7e177414e8f450c023d0423582a109b6082421c843f200e3cf2150c4c524fe149c0708f3c853f1a4c35684c4853b001c843429b9e7e13cc8cc813f1e790a661ee91248403004c86c40d5806e3cec14c8f3905363abc00980d51dea3c3c0918c8d237249fc79f84c71e823cf41f3846b19b10356757820105aa0da46488f3d0ee2449438780d48537080426d84f709e63bd479f82d519610a6614c84db09e63cfc86a8ff31d5e4a546f84299800e1774757801305321fcc3008f451e821bec3ea87b7213a3cf4131907b200d0a660f784c5237249fc79f85271e823cf423580e08527090c00d903a80b316f402c4291865211cc2378fd4851f090c00d9168848f11e4123410f848a090c71041098212043a08fc4a5023d025e031826d012d0a2e00491b88507176c262868d000a0e0213cc56114bd09de1688a68835319440d442718ca2099c0a442698682096a131c4d90979095e152860a83c3034c0f0424f895e1d320d4d065234206a2124c3f30775091e27c8730847f101c08e423186ce4952117ca6b200e)) (q (ReplayFast.packedGroup 6 0x38e0bb83270046025c14b82290046038c72f830281c7008c0718bd5060508a60118229052f0a5c1888dba852f49748f38de0845308a47318dbb04860b8416985d71ccd08a629e822917aa04ec6fc4229852e18441148f54864f14f4190c0d113f10b1e7418d9b058e3ef2124cfc3049236720fdcb0d08e609140cac267161a0c8437d91270dda47e471d824106b220540fd904324860654044423385623d62071c01b0df21e1c3b8824304ca449c817823303f2038c5f6432584864392114c2291eb10c861328be4861b2ecc606417b88e605ec33d8464819f39b400e8dbc80d70c941808321012e3e0c7358e011efa033c132847300d61e1c409874f21fa490c7c2823b0c9e114484740cf812e1be43b886ed208611cc1378b4b224e033c3dd80891e0a07dc1868d8280d711cc13287c10dd60f14044806b14f640cc2f38781101a490a192c3010642025c7c18e6b1c020f8400e832388e61eea09ec13d198d0c8604b827b1efd0c7e21c80a2862b008c55e414fa35646c47e440978616053c0318313012e386413f80d1183237a20a7c301029e0c4c6e48dc1021a36da189c01b06231be412187872065053e1808097029e0c2e308830a829f0c4470c83190a7a26a40a784c505aa13dc6f4431184ca006c14b82430df23eec3c38a14861b009c58b430b8a7a069207ec44b0ac2114407e4309a13643ec07c43079622448204bc023074a025c181814f8a7a1844004814f198d0c0e8dc839f09b6131c601912108c610e456743018c220ac213dc5db05c10956011801b1c4d02ae18c80aa845f3f0c1228b0d1d09078e7e091f91d0906de74282f11b3905c60118b6e813f0094007409785c2025c29e86d70c2219d42eb81a5036e08bc001800923720e7c14d83cf09de131c08e83d1086210e425780590dce077437d86ed0f6e3f8c639809f02e2078a117c53d036e184421b923707a211ec18e41b789ca2c3a04bc53d0c22025c0d2c22f04c5025e29e8611012e00240a7c757027310dc91b8137826e04e42d786c9063a1a1c35941398fae118204bc1dd0a7a184409a87ad237209fc1cf928b0d0e13dc273809704f6069435d86b323060cfc190814f02720e240db8255159e129c847413984b204e2178c01503fa449a154c53d027504e60468a8516d604e456942978036090c3bd42859d6a1da468d419da00e10e4176415f8602013401c82a9052e0c0c142815f0bba3d242358eb1003e063c56287ba82bf07fc0af819d1be9057e2e6815f042a0434178415f88d6099c16980f3092a08ec0af8f62850b00e4026830105520a5c14283058bba176c7a5428583ba176c7ae89db05090c0e7ac8ebb033e37f214bc023052e0be414b85dd0bb63d2c16982431bf10a5e0118f590bb63d9c2ee8f4f08d6099c3fc8d09052d0aa6180804d00723d0c2ed82a91e7d0c062ea804c839b009c007415f8c9e491a093cff3200503562938262809b07340af80d5024e001c02642f787ba10e483a404d80720a740388301009a0a741808303048a0bdc58d8d52809b0a741818f67048a401c21c90f100990c0e14e8f6905ee35fa180c015060209145608ffb05823aea180c0151ed23dbc17fc46b15a90bde84884d9077602441e1840709b61dda0e6c03902be0a7406a812700e23d5400381cd0faa3d6c235882d1be907367ac829d1eb6091481f86fd20e246c46ba8261231a07dc0e6801f1d650356093815f000e0352175ccd9078a131c3de84c30f9e43ba155c40f05550a5e601911f20c1057e0af8f3d053a3d8c7a98eb516e22a7a0afc12700720bdc0af803900460a741758297000a0bfc5398f6e852f00e4175829d00460a5c17fc02300720be62358a8e85d70a741758f671eaa3da412282b3087e20248ea42eb89e64844175861c809b013475b429782ba3dba0afc039024e0bdc01c82f9053a008c0af81911ed211ac55f87bb052e35fa0afc15f00463da417ec6ed0de23fcc3e782fb88d63f8488f8426835b13dc0d642f9853a07bc01a84f313e60abc65a8cb9139648f47ad82c11afe1ddc26380dc81ab03547a142f7853a3d1421f82af1e7e3abc01082ec855f04fc0f740e3855e32ec65b80e285eb007c37c4127824e3ce414e8f51048a3ac458d8f4685e7200c06542f181e63af2177c01f02e5049e09384d9055a024480383bb095606e43bb8a770cf219c491582cf859e19fc19c86b6812304dc34f9228809b3da457d8f54801715a41fb8090800f1a7426c804d23ca2a0c1678007001509260fe824885db1bec63b42b3848a40fc37e82b30f050bae23183dd00461bec83087b70a4e3faa0b9c2671585001e003817285d3001c5ee420b800e082a173c00722050b96003919685c3001c30042df800e434a164c0071759003e003800e855b001c2e9423d84ce11ac11e420983fe05f2093c20900720b7c164812682fb1be47ff877102f9049e00385d30c1a049c7b18f5d055a3d82093c02305c210fc09381ff048a1d82171c46b2315049e0938f6685c33dbc7b4846b25310b2601c820905be001c2e9860d05923d8c0798f6085a729e44e942c982320b4c16442df9e7a3d0c14e8f45087e0b7c79f83e108550b7e279813f0982131426385a70056013c6b942d788d62ba2163c24504ca0b1a169c023040f10fc09f820685933d8c780802304ce1fe47ad42c7a362) (ReplayFast.packedGroup 6 0x3514015856909923a0a005c08905420774117800b249a0b1c893819103fa368a084c60d014a1b1c7f686308157193c921409ba07a46c2044c06b001a057c2a0915909b63a1c132813b1f7e02247e38b010f023fcc8ef83c881133efc74385e10c26476c1e487bd20ee3fc44078473212643f492180890c9a0d5412090270f3a0c6a036c26703cd0036035806d001a034404d80ab021a008c00f8109024606ec7208771028b401c26c87c10fa610e487491288247007c011812303fe05bc0a2412382de3472084c01f02120c44755410d8df21dc43c891f7037608241608e5905aa010204dc06d001a01ac08683ff0046007c00a8167024634ec720809b1c85048e0b7812282cf3ba46af809b1dc50436036800d00d602ae055801f1dba38fc76f902303fe0432055c0ab02e63a22055c0ab052d051672590a70d321dc2091c1e31a390436237826f02ce429a055d1f908de09bc5f3905681170a5c743400d80da01ac06880ab001a022c011801b003e00540918db702de04347534123877e2dbc8ed8e3f1d4a356420683b904de10e48ce871922e9022e00680ab01071bb42ea823c801b02ac03680d10106008c00f808b001a05bc721803b1c8100360028ea7001a483a045c00516de003476d408381060ffc04540bb8bae0602045c0051d0a00ec11285d70df63a0c3d98e8a8107178437890770df61f5437c881304de11bc1789127072a022c04486470c9a07e40418499109e1c0c1d680bb105a0a52055c06d01a201ac0558123003e391475583111db9048e035806d0156034411981228157034409180ab0046007c774803b1dc5048e7438c191cad02ae06886f90de21dc483b80ab05e2422479681fb036d02ae7df8145015640b2086c6990f0e4322055c649031209bc86e406d80d602ac036812302ea043400a82fc839b0f8c00a86fb10921edc26d915f01f1071e23582ea82eb05d4091801505fa01b20bac0ab00d6391409181fd015601ac743876705a20b5472b85d509ee0a7c15841238156048c011801f09a23902091c06d05fa02ac091806b1c8a395c74382c105aa1be43c88040824702ac0918023003e34ec0938e40824702ac035806d008e0bf4086ce451d360434743406d815601ac0368123002a07f401b813502ea011437c87650ee206ec59c801503fa1bb43868e511d1213cc8c2927f1d0506ee71b8e3f15ee391a084ce451cae3a6c3b48e86808b00cc36b84f50a6e1304084804518460e1c0ea4175824600540fe81bb044a06f40ba86f90eca071c0e68b391d05073637c876502ba2ce474541c79c82057472441759c8a395c59b8e8682473a1400a817a80db02ac036801f1a76007c01180ab024600ac0078a6b1c81048e00f8e4280db02ac035806d1a9234ec6a281751a9a1da40918d3c82eb352c0dd82251a8e05746a7412794d60732036c127015601b47428e43021a3a5a093c0ab00da3a1472182c1163a0a8474c40ab838e049c00a801f004602ac0358abd02ea357a0f1c26506323fdc8d541c78156049c011801f002a2af40dd8d5c836f36ac0de8d6c824f47dc093417b83fa05f2093c2f1024e02ac8fc8da0824f08cc093414585e2367a093c0ab00d605ec0db81270df61f540e384db09ee05141788d6a838f13142939082836f049c1788daa82f7049c05581b6824f175c0ee8180815705ec0f1832d061a02ac1328319038e08e42938781024e1312055c01f00460cc4055832e8663099418c82390f023f8c8d58ee500863baa186c32d003e05ec0f1830d008e007c0118265038e1cd4293907d1d4d0c3609a806b04ca1cd4186832f80da3aa20b7c46f02dd0cb68fb81e283f70e0c4e5417b83c601ac19681fb003e0c644d482d105aa05ea196c1e300d60cb4011801f1dd23b8c18c8043186e26a2196c06b00da497471541e383c601ac0fd8023003e3b6476e8265038e11b429384c509b6404c217843903fe1f6c76f430d80ce07320f1c13500d60c340f1801f1db50ca622089e683c7078c036c02b027613cc02a806d09810a5e3768fe3052d078e0f1832909b244d2194c06b065a0ca41508fb702ba3f0a0cac46f03290cb67df832989e6272a0e3c46d04ca071a188c47302dd05ee755802702f5071e3cb8427038e1f347f190a6861b00ac181c067001d0a5e8298fc48467175437c88130dda11cc1378e3b180645dc16884db0c9e192c349414f84ca1dc43c3814e845326741d083ee826f008409940979d8a00847c3406b8c2214f40358063086e1eb41708ce5246e058c09b406b812e01ac1148285046609fa142c06524b20064757422980d6025c11480d31e1e3cec8f38e5c845301ac04b827f00ca397413f8065012e099429e84c51e761fe427b8ef480d7025c114806b0467058c186406b845201ac29e80970c2213140d28319019e26a416a84f71bc6007478341638a7a18440048757086e03f422784bd02c60eea114c3ff00d5051616a8d50827b16341e8848a826718440048a710279038e00e8aa0812f05dc07187ad00c6184429e843708fe48dc3ab8145012e08a4180823304f204cc1134233850a3d82114c0e30c2214f41708063246e10dc3ab83a5026d05160bb80e300c6025c308853d0eae10dc91b867508fe08a47a98279028908a67aa8463087218442a8823281c705dc29e809701c6184418981a51bed)))) (q (q (q (ReplayFast.packedGroup 6 0x81c72d40bb808a176c8c780bb01dd03c63b88787090103be0be809f1d06081c74540e983b245f40ed4045808a001c04f8e6b008a001c04f80bb1c9a43d407440bb95fe011204fc0450bb613cc37d846f04de38ec40a80f0813319448f640458176107402285df006a13cc0f7809f24220e4c91e87f3055a47bc1468091027605c425e91e10cd24a7c35b830f02aa07c40fb80ef0132061c15784851cd9061e20e809f0bbe484423181ef0fe6066c80b40ef806a177c1c9841d09e648f490882ad02760a3404f809123de05c425e86690d6e05540f881f703de1fcc8f0929f098e1a540778187031103be1c9841d006a13cc04f85df23c24a7c0af861d07ba06ec15781c91dca389c0778f8a83770e4c27985df0c3a0f740f787f3023206ec0e4c8510be1071621f91bc810b20b4221874f010a01ea0ddcf3710563dba0c3c6f9030d06262ef80351f7a44bc2208e20830f00d42ef820702063df209dc593091101c62d88488808b176c0388045030e04ea038c3930bb60464022818700e23c4c4158f48830f0e4c2ed918f0232081c78d81871ea104ee0388e78808b176c022813b00e23dca09dc5db040e0a747bd4045808a04ec0be8f988277176c1038fa10fe604ea022c41d0726057c37c87870bb60a7457985db0232061c78d404389ea03440219159008904ee279813b0982149c26390610df6118c3db8d0507a5040621f910a807b0404015803d001d02ee0c480ba820709143b28787020506264f9841d09e6484430e91ef023e157a0c3c82b1d0102be2ed80ae82fb176c038417b85b6061a0b8c4f30505024626a809082df008c5d941518a1605420b2c60d248d03ce1a191d0800f070c00340c38046452a05bc017157d027e2ef80708117004c6c1400d89be199c8fd4007801a02dc003801f00363772006c0b7003e006c011800d01160b7c1e58dd68117022c05b8015003e006c011800d1bae027c693408b80d6057c05b808b003e006c5ef82d515ee1db43b78ff10f1e2bac0e48040816f001c03580b70186022c777819f1c6103a60688638818701ac04580c30376057c06ec0d305f9030e061808b00d60ffc94e815e8187001c04580b7001a01ac06e815f00c2030c57f8eac81871bd439980010e5645e4263915909b60b0407580c301a6059479740dd86321be43c3823701ba0b040e28cef1d59037637c879101b201040ef817c816f0824045409f94d6027a045c08b05a6090c1778dd48117001c1898e1e807735b41728f2c800f001c06e803b016e01ac04580f281bb00ec05b806b037603ca045c023003e020e60c8e4a807700ec06e825d01ba00ec0b88082807702dc045803b042a136489a8248811703740b886f11fe21bec3ea81dd017644448198fdf1f8608ec04540dd800e02dc06e806b01d203ce069815e81d306ec011801f1dc503760358edd003e0ac45f0878a817b481c8a4816c816f05bc2a0907d02de003403580bd016e0ba406e8abd05f9037601182fc818705a416a91450b6902de061806b001a05bc05e9179098e456417480e901e602dc160817b01ba05946d2417b83123c9a05bcabd016e356a079c0ed037a03ca074c16f22f2131c09a802301d2008c006818902f503a616080e902f3090c22090de818701ac006816f017a45e4263915909b60ba406181790343007c17e41799db20c246ac40c382de030c0b28fb6818700340b7806b017a030c8bc84c70312007c6ce914b224205e43d740c383123b6a05ed15922f2144c26384db05d2078c06181e5003e0b0405e8da703fa1d9c16482d51e5102f61df84db034213dc6b682d5017a2cca0f2cee30612357a061c1e5058245641c182d5018605946d541e582ca3ba20f1d179098e456426d8fb91b3e06241848fbe817b07dc05e41d5887240320bdc17b1ab905e611d87951f8505d6293878881d31bec37a8ffb22421be43db872d048210f421d876519aa03a4075850f02f21d24114416f89a205d40b74181803e375a0b7c00702de0bf40c041bb8df21e443c380d902fa2bac0ef81c50081065621f82ec82df00340c4819500d6057c0c0816f07fe3eda0b7c1bb02f6175414e816e837702dc6ce4195801a06ec0ca806b02be388c1218b2b1f6d06560068195037601ac0af82a1011a2caa0cac00d032a06ee2eb8403053607920cac1811c36064637d87d5088249dc8b591208303060403583ff02bd062601885d70bfd060603583131c3905be0c88dae801b01ac006815f01a605bc0058175803e006c0118dd682e7150483e40078baa001a0b7c06b001a057c0a7c4d922f1002e0b7806b0016053c17e816682df01ac006815f0016053c0b28dc5033e390a0b3cdc7033e39120a7c00b0247099482f82b51c7503ce27b8f2680bb000438886fb1012110c126862300ba01f2005c00b003e006c6ea4089803e008c76c400b801602240918e8b01e63a22091d1f900160224035800d02be3f148bc84c71f92053c3da883509b23eea044c00b00d600340af80891d12456426d81ff04ce13cc74291db085d04363069095248e10e4327841681170c3c91a907b21290226044861303290226005806b0115002e150808900d6002c1df91db021a3a2c1338245138a445c21c843f1a8a1f6c741410d8baa09bc15e400b854202240058e851d16175c133824523621e1c3bf875d20da) (ReplayFast.packedGroup 6 0x2347ba80fb1efe0ba479f80a9800630640938f08811b000c06a8f7f01f602a47c380970a5e3e3c08a8f910bba056c14e865f1f26194421f845b04b202345bd411580063e1c08f806f1f26098408a8f3f063208e43c381330efd0456012875b00de1764534821901a615048ac928b0d0a139c08a40a981aa000c0478f9103c60ba40128127042a29ac26c90071f260eec21c840708161ddc39184f1034e120c0548e0504c201a207dc0d500063dfc6c381a903da3e1c07d8e6f038207be7ba806b04de3e3c91787f90a4e0c8478441c18006015437d8f3f0de21edc8bc8ff1098e43f42fb8f91023e023207dc00301aa07b47c3800303523dfc07d81ef1ee903ee0018d8701f63e440e08f8f237a013c21f80c71f25070629e81c119c903ee01780030352047c2ec8f9305c23e3c07d84c7229507be1338aff01b23c241648f3e83db03540018d871efe085426c8f9322f23cfc18c819b1c09078e0b187ac837749dc3a281428367131c94041a99d8a004c6c3413b82d611040d94137888210aa016c0d1005904ce3da82f281ab035403281a9026e2cfc09986fb1f021f542358cf7151e3e141508f82826f034409d8137183206ec06b81e283cf0f8438241e398320efc59580d90df609843ea81e308d602dc67b8a8f0f76079c42382a11ef5079e0c98d8d00de3e5a0f1cf7703263e541258e06837718440999091153104ee787813b06320ffc7818193212232cc3088f0b08d610fc80b824b1bc504de069815f026e3aba0d4c06501a6035477c8f7d1d863cf460c8f730376064c7c48f8d08d606a470141bd88d62cac06c86fb180641843dd818f04d6205428084df0a52125c30c8642837701ac30890911ee5047e2ec829c80cb035406b82fd01aa078c0f380651e16047c7c08e0715fe3ddc0de815f1656092c0dd41bd9c0e2bfc7bb9179098e1f2c0dd406583ce078c06a80650f5a007413f8285019e38040908de280cb078c3d681bd00ca01ac8dc84db15fa21247358e5d1cd20f8406c82171ce506f63d681e32372136c57e81bd10910196032827e83d30f8c043c4c5010e130a0f3c1e701aa035a016c063005a003a0f3c4a11f0212840f38e71039309b423980d90392057a0f3c4a11f021284164815f07fe06b47bb41e5a2b245e4043c4db010d078e06a8f8901ae1eb48dc8e6d03bf136c57e41bd87c635020dbc46308722ba20b9c52713f1035606a830b04ba3e0206ac25d01a9049e068812681ab0c2c06a8f77036e3c2c60c815f1a1e05ca0dbc0d1024e0c2c06a8f77036e099c6c48e7108e602b470341b781a2099c0db8e07005a004406c82df02bd03560de81df01aa034c5358bd883bf3624763801305321eea0e7c02f05bd07268ad8c02837b11cc73881bd1b120ba406ac039063213641dd8ec707ba381c00c905501aa21220dec02f05be00e47038319033606ee0c98f94836f049c6c440ad802202b438d41a9888600640c7419b97f2004482740d589b603520c3c451200d05f6263873a8293005487b8be2828f110412f413f8486006c8724131856a417a042c6fb0df200043ea87870e220212092c3950fa603c2034c651029100c6010801d1b9d000e2ed800300620ab4279923d00d2024418e4119803a006476c40e582d6039201ec01d007903ce00e8190819308ec0f6409d803a07a2021c21b03ad00f6220901924ed00ee8b28146805703cc074400b824a04c2001c27b02fa000c02185db0232395c2798e8700160e4c8c780390192306404e8e7c800705f40058003007a010c1df81bd005600ec0db8f2904de005c79080d9070602be8ac8038807700ac0058003007a010c1c98039037630646cf8017184100ae001800b007a0b6c0218d951f4a005c7ce8055072600e2001c043077e04fc015800b0bb6463c08c80af1e6a3ca4799863904de000c0d4803a827f176c015800b0086463c0cd82d51f723f141378fc7027e06a40c386388337010c015902f0ee20e4c01c86f9033606ee60c8fb88337010c01ac021003a376a015c00b008600d47d28fb10bb613cc8c78fb3027e18e4260802b098e013c6ca4035801613cc01a40718eea00e201ac5df014e00d42ef8070801705f400541898c1e0ab20c3c02b1b3d015618c8ff480670b04769400b80161ec4154800b8086066c005800501a603440af81890336168430680c921ca09b440580d9137e3e02005c043033607bc021800b00aa13d401991590605002e0058f8115fe3dda005c18700160c94709419b984a389400d8f88831305c40c385db09e6466c1ed41879cfa001c73841719e16001c78b411f9d8e00847c440c99d1e04fc74e40af9e5204fc79a40559e16002c78b40459d6200847a44043808a010c0be86e6808713cc2ed8045083a00ac02a804307b248f41ed81b90eee47bc08f80d702e202bc3368669045a1ada038d211247a01c48f0408b8116004c00c8d2e811735640088dd480b301646ac80151d81016600f808a8087010c01583f9220a134c02c824f008603241cb82a704561bfa0aacecf0032383a09dc13b00460084750413b9e0e007c753411788de045a083c107212d04163778d910022383a06bcbc701ae05bc6eb40ef81de370c00c8e4081df008400e8db6819f033c011810481772a74789409f839e37a40088d68808b027c05d85db023201140be8e53231e)) (q (ReplayFast.packedGroup 6 0x197c14084b68153110405441338f6a1f4c08a41298ac603c208fc01d0e9e1bf40ab409b803a11048fa83070faa026a08ac01d08820f3493b410f81e21f043e982fa821b0074610410ba0921bf42404107828a03c207cc01703c503de12a816081eb06ac08340cf80d6057a061c8110029003600680148157070c00a40a981a2083a04dc5270841023e0018f08809b1bec020c7b70f861e3200ac04101aa013400a80cf011e0974020408f809a005400d830b1b8d013600a801f0036008c6eb8041009a01be23684d9200e0bdc1dd404d8a5e07b400ac04d0136010400a808f1d0614bc74385dd00520efc8ed81731d16047c3f98e8907c2071a026c09b011e0054020804d01a605dc8bc84c700de17740c9802902ce06a40f78dca80df05dc06982fd1d1d013604d808f002a0104054852f009a17740d6829d005202ac061821914d201bc3ad827d084a2b1a061c2f918da31bc74f81bd1cb102ae5988e9c8153398418c8e4105820a4c6e1409b8326026c37c8787021e43f204dc0410a5e0722047c0150082016626c83bb07ba102c203815a807f034c1734015802a023c18a4015802a010402c803f1a8a023c0f18e8280b3016401f80150082023c8bc84c70326026c05490eb01f102a67208a9f1d25026e6a380c31a9d023e0a7801480b3005401f804102ee352c0a781e31d1d00fe00a804103be456200ac01500b20054020803f1a8a023c743819d016e3a0a047c015007e01046a286fb00021edc3ae808f228e3a0c0558cd4811f061c745907124a23a2201fc015008202a404d86fb0faa1f0c07a803f011d03d66cf8d9b08da063c8308cf70872149c6d19095246a035e11887888153010400a809b01521bec3e19251077e27c40fc884908c6136c13940a98df61f0c6cd83bf0c2249446d080a115520f1c0048184811f0efc239808f03f2047c7de403f848a43f40f580a90efe00fc38e40a988e609b409490fc802b02a400a801f0036349a054c041077e035c07a804d1a7e1844928853d1cce069471c8e6122a6414405440f581ae010407a86fb0de23fc457980f70f860efc08582ff021a085408f8e9105222b8a086c0b7033a3a4a085c1931d3903de37d87d51a96353c595823b0f2a45d207ac0d70082184429e9251034a03dc37d87b701ea34ec0cf8d2481ef3a447208d4704063ff206bc0d700aa013206bc04100aa0efc37d87b701ee02a6928849b0152035c66a40f780021d74308853d24a206947b08eb522a635da07ac0f90157035c051409b85320c8a047c47315c50106047804100063dfa047c00300823a140478fb701563efc04d804b1f8502ae02080031d0a023c05581331f8502ae7db809b8046439a047c04100063a1404d85d9011e0a747e1408f811e367400a90e68137000c02081c1000601042978fbf1f823a1412280f480830104046404b8c1a11bc136810d047643f412f8781087220340559190808314bc00180410096034c721815f003e0b0458e809a80973a54025815f0a8245e483e84c71c863a3416081791b89012e025809b83263a62025caf30efe1d7457d8e42808314bc001804b01a6057c18c810b01ee176414e826d022e424c90787870f0a007c16090f70f1e026c02082771b5d03de0c980d108de045c79780f71e61042e849810b1dd1017601485d90229012e29780030096017471581931c4604b40f78e2e80bb012c2978003028e05f408f85d9025a0174014811480bb090c0cf8149165601720bec5d9048604b47e5811f1fae111c81a817d1b55051e001804b0a5e064c0a3418186320a4a0a4c1911b49051e0968149048602140a38fce82933f2c7eb8fd5027f111c1368068809714bc001813f1c560604047811f1a66012c0a44181842a38b402580f51c5d017681a805d08823f3a0bec02914e505867c5801d1c1104b6011801f1dc1035e21c817c811317740b0400d81aa177406b802f025a06043f98197001a0974044400d8df61be43e187d5020633fc680819d1fc245d47de84dd0019065e2ee802f204607548314181830204b406a80d7034237520c0c0d500360bf4096c0d70bba0b8470e85dd01aa00bc00d89bf0df204b20b0c1a9032e131c3ea816082b7278c3bb40d78bba0b840c087f301a6057c06a81cf04ba035c18c828f0bba00bc0ad86f901b21d9413081f103ee2ce46ef41cf8bba0b84069815f06321fcc0fd41818bba0b840e7815f063203540fe828f09a20bf4011818083fb0c642ee82e1053a07ee0f68b2b051e202a0fcc9f1078907be159815683db006c00f8dda83cb03547c741e387c607920eac01f02b507060c98fc28377029484a84c703a906a601181970651069e8ea903122e905ce67b87d31629056e37c8102825b1d94130812c8267183c848404d8bba0132093c4470145045610c82ab240d03ee16686788153126c1d7408d81aa000c7bf808d1cde02a404b81ef000603540548097011a39bc7bf80fb1f1e11bc08a8f3f022e06b47844115800603547c3809722f2131c8e98e0481f7000c737826d02ee036479f40a98006035408a8f7501f63dfc054814f1e7d045600180d5011a39bc07d80d50006023c7c8826d06163e3c2378215200e3e4c21c91be811b03540018f7f1d8a02347ba8115012e3e1c001806b1f1e2bfc78480d11c0a0b2479f831902e606ea08ac00301aa) (ReplayFast.packedGroup 6 0x17e02f814681e33b4c7ce819f1c2500ce0788e131b2a053c06980d11da600cc01c80e51e2d053e07881cd1b2903c67bb814f0f8636541f18017078e136c76980f1008213140d18fb081e30f8c00b80d11e2e1bec3e187b71002061c1e3822101e1061e1f1801719da33a47d883c7078a0ec403984df08ce132c3f69081098e02947d98651221e17ac102869683070084069803916561bec11d816301623ec20acce1303060564268418380323b4a0acce130df21e1c0698039037e3e720a7ca0f1da50496239846f1f5500ce0198f9c823f0d4414387a4819b01a402d40938c9e024a03ad007024a033403a40c3818600da071c24b034d037608f80dd0006038c00a8e4302b2352400984d1029e3a140688e631caa0c64041415981c604f60608014823f000c06e80e3002a3a3406080dd0006352408f8e9901c6177400180fd01ba3a5421f8015107a02440bd91bd1d2d047e071871f002903e6048817a81bb038c00a85dd0e3e04f405380f9023e06b40c4818701ba004c12e8e4081bb056406e8182831309746a3418784ba394a0c1c25d1cc1056612e8c6718c606f4749411f81c600542ee80a701fa3a3c6a5814f035a00e47228e570632047a07cc0e3002a04f42ee883d012205ec053871f01fa1bbc4f281591d363a746a580f90072036437d83ed04c22004556415981c600542ee883d012205ec05389e50dde2aba09ec0e3002a1c7c2ee80fd0006476c0538d45027a3a0c0c18e3f14ea3a2209ece87138e0b5a086c6510496111c00e83b281fb038c30880150bba20f2071c129000639ec07180091c7a0434308853d0eae48dc1708aa5027a12f407e8e79004229c41588e7e821b04a473e8e3d000639ec0ac81871d0206240868e78831304a4001825d1cf5061e00181291cf638f41508e7f054a085473c40e3830e04a40718e7d000639ec12e8e78830f04a471e80e31cfa000c73d802105f9038e00181291cf618448dc82b109a236fc26d8e7f01c639e20c2c1d903b6094c0cc406b806201aa0a8c1b90985032689d8ac6806f2b1c4d680c91791002e1d283bf030a00dc20a80171e660f840188f17194e328c2ee819321223cd404886fb0f7644541f688490f6e119c23884450016136c2fb815124b506160188f170bf235b41f180311e2e084c0eb838b047600bc0f58e5682fb3ca479582ff1ad105ce01880071f0d059e0018f1482c71edc1d283e117e20ec42638163014a4a320b1c3e10f8611ac1e241618386007c0da415b8006001c0a480311efd0526003803101a904a6003810780620232032c0651f0d01a63c483672469016e097806880b3029436381890c1e14f402d84d70f120fc4343828a806300c402c405b8d3e135433840598292016c02c9007024a14d403ac4f104c5016e02d8129000600c402d8edb1baa0524083807501623b6411d84410439041e02d8edb1baa3b7c08382471db1041e02d81071db504a60188edc80b7000c02d411f8026020a086c021032903c626d8a7c80b703c402d80311f7d016e018810d054203c40948fb7021a3f0c70d814904ce02c4111817d0362047c15183dd000a016a086c03101e204a470d8fbf1f6e0524097810d014a131c04e85270f1248d41b3806984a237b4034410d81e23f040948fb71f7e386c22082711f8503c601880f102523ee40868e1c81e300c40784129825200c470e8019184104a6018812902b608547e1415b82b600640ce415b820e386a097c21f227904a630984d10796401c26c80d1077612ac919845d0b72159c33891e50d2a17d420c805703ee00c413184db09b20eec1ee812900321bec42488010be23f02094c4d907760f7470d8e1f223644a2092c44b04f205ca08cc01922cd043e18b91e28217034c01c40f1820e016607880590df103be00980191a6503262e0812e817b35740088dd88107444c37691690e5a1c34064405f82c2009c02f406981fe094402140638026369202cc1191baa008470c4031800600c201ac0b10446059c05e4031806a0c2c0184035829200c403a8059006a085480384d90776102c3f4912902161f0a01ac16300c600d480384390249018e00c8eeb042a401c1338eed087201a202cc0310292048c0318059006b37140a7803480c70524091803100b2053c03a8215200e00d421c8e9904e23a5a01ac025042a1344535900709b203445d283bb047e1b24566867114da17d40298056806300d403682e1010605dc0188319064e2e5403182d5135203ba041c177003a006475a83270251018e29e861100c604e4672403580da061404180351c4a043c06980d11bee04a660c8b94806b00d4078812908d61f041d483c48107007400c8ee302b6020c0874185830a37640108e22830b007400c8ee082fb088c39b80b082f31a1c3c44173877a0eec205822680eb01d411180b1249e103489a82690cda095a0b0c07502c102f611180bd016105b65d78ac682cf0ac4312816c806300c46fb41639dd200647154161844602c420691c3175e016a0adceb501a605dc0878ee2828f000c0a341498292022c6104149800605240a3c215028d0526373806c815b11bc056414789b2134480383bb02c612ac22e8a770b7219c434e841880db1be43b8806c82631104176406d84ce04c4036408787c614f404380090eae06dc552405783ae470c5d78056828b))) (q (q (ReplayFast.packedGroup 6 0x364423581bd0376366201dc09500821bd43968b2b0476076c15c8cd3059a075c0fb8025239e0c6437887410df6200402180ff011617b40b186d5037a383c01d8fa881170254595823b016200940208cf31f4e11ac0de81bb0136385a041c009004a01e617086110eae14f409c404581a600947a480451be601e4098804080f3034c0128f49008a01e2039c025009e017c02480d300e602340418df3024e3d4402c80b70081020e1f18013012a2cac8ab820080f3002453880ef05c101ce02f80d31ee63d246718cdf1c1e004c027809500be0124072816b0de20ae415d82bf01ce1c4c0ed81d9098e08ec0fb8153023201e410086770692153405a83e5031a13341a684870fbd013e04a805f0092034c0278ecd1e8e3dc40398d8f00263834072816b0572039c0ed81d9098e08ec0fb8119040210e41f183bd1f3101ce766800900e61bec00087b7004a3e6401a8f9f054a2fc4231843902c610cc307811d1f4101ce7668021004a3e62027c083011601cc002800d071602540598c7d19023b7c5688ad509be13740128ed9009e46f42a68491031502ce0398005001a0e2c00180b3004a27c2059c095001a0014059820080e7020c002800d071602540018d59182a3684609808b0df61f0c3db80250142366c1e387bb075e01cc26f849116a2132c33387ec810703040064049800601247cd8f7f0006020c0608d9c818f029425d80cc8107020c001800507163f040128fb7018e013a041c0031f8600141c58fc10bba029c6ce8003004a3edc8de8003001210e421f87571f7d012600180491da23b14001800507163bac2ee819305c200940538eed1dd23b840e28d5c8093034c001804901063dd47a580a5054212ec0128fad019a3e8c0688d928107064c024c08d01ae000c002838b0182046c18c80491fb236b40cd8e2c80930c640018095009236bc00980d101063f3a024c319000a0e2c0698003012a047c0bf9091004a42fc3088da51b5610fc08b80dd0e464a4422d8d3301fe197c5dc824b02d6012492a8a88823f0c640018095002603440cd80831c45046e002838b01a6000c7b48d791ece034c0018305004a0b847ae81c50071035e0018faf01a63d2c0128fa300422cac1258e1081a3008404a8bd722ae2caa065c0251f45017e06981c300be00342ee80d105c2057c001819301ae3ba47768af3048a1e1c3bf80250f6a200c0968ee1019610fc8ea8eea81af017c0e1819301a2034c00685dd05c2057c001801f05822c740c08e2e81a3034400180d3038600347aa8edb0bba00140c982e11f863efc58a8245087e1c5481b8e1a80bf017c76680d1003e336c66e86fb02760bd43db82b905860b143c3811b1f42034c30680a50d8e12ec0a580d70d71046e12282350236199c08f823682772fb4706405f81a6017c758819f1be5017e0b08b2b004a08ec02f8059014a059484a84d7102d02ce0fb81d703b21774059411d8ca20f8480587f110060ec454885eb098e07dc34a81d70ce208ec30f410b8022110c1258ab68167074c0f980b303e1034600181c3004a3edc00681491f310256068809482030e5c1c7825b239d02560ac8005004a00c404a8f13071604ec08e80e38bba029c04f817c812b0564018809502f2040409d8005071634240698193196a378424680e28203025408e810a812b056408e80310202010409d817508d63794220809522ea131c3ea80a50dfa06fc78d4101804a05640188147027600141c5818302820304080414187c6028c37c86f50df61eec424843b087a1ffc3a187b708d2107c1d8814109fe496c36f86dd0bd632aa080c18302b200141c580250062051c09d8d6f07c2064c6b8846b0201060e09d8159023a1774053800b1ad904ee001802502b2001401881670716177405389e11e4e0ab4900920f023a3cb43068deb1e62092c09d4159830e00940ac818f030e05d4001808f241e008c160800702ce2c740c98182831f061c0019200830f00340ba80d5030e05e46e682c1030237920c3c00701a905d60128f1d02ea061c002800d07163c8c08e8f21204600841f0846b221611046f341899e060034047418782b63c420b6d1c9000a469c108816c83073c6c0068f30823b009408e417981a63bda08ec11d0a5e01ac0b3417580063c7a0acc0031e4d0476035811d0a5e3c4a08ec06b023a051e011802101761bbc0608cc0823b1bec3db811d060214bc78c411d80120f845f887bb0872118c30884328237007c55540ef8baa3d3a064c02f015502f6017801480eb15048ac860d02f20ab2037c0ef017901a631b8633095a469202dc60d0d8e1ad436a805a80a703b43c38f4b1f360294363805b025e0e241b0836700d212e45758a7d213e1a4a01dc1750285009609483cb0616051c268900701a20094029803b0081014e00a91a7042242fc064403b8252051c01280dd042a13648bc800300de3d2c7688faf1c22006401d402589b20092028ced105823e6a012c3bb0816101c03a8a6b200e323401282e900061ddc10a81b909e2120c08e8a6d0ace20840288053245619c402b82ce81cf046c0739112829f056c7cd40f1863e1d5a056c26d0159017e12287e4808300cc0788f768067384c0a78fa5003a000c7d5803300be3e747d88ed31f4a000c7d586fb030601020a7c159042a3eca02fc0031f56017c7d280350065) (ReplayFast.packedGroup 6 0x5a00fd14322d1005e0048177000601bc001801300aa37e2004c0130012000c0128e228013004c00580031c56002437780c7032638ba004c0090182002a004c0130012000c70240138012002c0018017003e005405a8012803f005c00e800b0036007c0ec81d7047609a401085cd00ee439406e4021a122002a00fc00b0a5e006c00b800b04260084263801e8043006c00b800b217e00641d2808100f2084c10680032122139c35580d301f602fc062401f800601cc00e8fd71faa092c920401b8326002a00cc211005217e48d3812f006e02c456380b5235a015c0898108802f002c004808d004a000c2ee871f2122029c1708fcf012236947e5817b1f9a1944085401380e63e3a008c5dd23d5002600585dd004a004416080130632006c05581c3002e000c05a815f00ea3bb400c80088037004416080031bb1004e00580ab004a005c2ee80b5051e004c0018e23053a031c717401980063b840688ee88027000c71540118016009400b85dd0022004a00bc0030259004e0e180bd1ffe40a482f4011801602ac05a80110386177414e802500060c3c18c815f009201848bc8541098e16ac0b4801303a20914717401380061d9481f872f01d63ba477680b71dc100460e185dd015602d400d82430526060401a830f02be01848ac85410d1616ac85a86b680170044035800b0026004420e808901ba0c2c0bb808b09b6005c00c81211be5006600e8afc802f04847a440138022000c7088003083a0224185817701fa3e8c7a5801d00a900460058003002604a402080171eea000c00f8f4b1c2200446c982e901ba008400c8ed08043021403a8fae8023000c00f8f4b0006384400886f90f0e01d48bc85411f5e02145fc80dd061e018401585aa803f000c70880210022007a010c135000638446c980251f4603443c381bf1f5e014c02d401f8df61f543db8003019e032a00bc1290026000c0e1801702de032a00bc1290082004c00580031c22090c87280dd003e005c6c9401f800638441748f4b00a2060200bc0010e561bec3db87d5000600947d180831f5e029402881b31da1004e0a48041019200940aa801d0042374a005c013005e013c00b800d003e004c0178d6d002e00940058f28805f02d406e8017003e00bc377807e805f02d400f802f004a3c4c729803101ea0112017c01f002e00946b4925101163cac26d809f15a1005e00f80031ad60094793801700263cb405a80dd02ee015477d401f8026000c00f8f2d005e00c40b3809b042200a406191a6805f004c001801f1e5a00bc0b380b5002900be017801f8066004c00f80c1006200ec18580ba803f003406a801f000e3a8a019c01300fe0374019800d00be022605a8040806700c404d80c1006501fe13686fb08e61bb47fa8815021e1932009c08f00fe004c04480c10ddd01fe0448031015a004e0098089006201fa009c0e9004a0224009841d01c503a604480e781f21592056ca9d011f032400940898026022406a8013003e0322044c013001a3a8c0038ea080ff009478940138026059c018802f800e023a009c1dd00fe062400180131caa00bc6f580030112039a03fc0030bba029c6b58deb002201fc3da87d30e3e3cc404180e680ff000c0098e55005e37ac2ee8787100e01fc8c78f3080ff092c221874f23aa098489f8f2e8027000c13680ad047608d43c3801302ce00c4586808f003e3aa2009c07f000600542ee80a71ad61be40098ea8815b000c05680e7804a3c9a056c003015a059c018816f008902b603f8015234e35ac0568dea80c71bbc0318ee08093000c02440e58006053a06fc0030192388a06dc0031d09025627b8c8d012a308c08840c588b6031420a8144809b136c2638080800b001402640d7800a07a2069c00502a10346002813280cb001403240cf800a0452044c0050111032600282fc818f00140ae40b7800a055a05ac0050f5902ce002839e816300140e5409b800a082a04bc0051035025600291f2811700148dc4083800a45b2040c005098101e600284c2801f00140074073800a03ca036c04100461bec00284410faa1edc93b916b18e5017e036815a809f00ec0b84049825a025a022c12302b5010e01880ce807700c4020403581924102004c0c9020500160028007020e001602f8049009e00d4004803b000a00342ee80a7008607d413080d9004a0202021c00d0bba010c106809501da0014053812b05ba0b6418c804515d608ec6f6404585a200343c387850df21e3c15b82b901be036c0c2822d01d22832021c00504e900ee02f8049006a002400685dd014e00141c580d305c200e4235803b1afa004c05b819d1ec100ee0698a75054a00946bb40098012017c0248035001a034c2ee80a705c2354c01c80b7004a3ad2004c035000a017c024800d0716013c00483190bba064c0538ef31bba066c6b0400980be012401a803b03260f8400690bf0012011437787bb14e2010c2358ef0808b0254076816c80870474000403b809e025402f8049006a00340128c83190e17740c980a705c23b9c37381bd1dc500d602f804900763afc00480351aae00947678dd307c604dc0788040806b00947678009006a3b541f080c71dae1c1403c80408077013c02f8073011a0124041803b004200940aa403b808a010404a86f50e5a2cac11d81db004a0ae4669803b1822)) (q (ReplayFast.packedGroup 5 0x6400e800b1f923d6c01181e10a7e029c06b8da2804700741d285cb05c63f1a010c01b003e002c7d0815b003f003c000801b00324a7400580431ea1006e2238019003a092c3e5801b00fa1c54403852d0a9e1e1c3a78bf906a20cac26386c110721e6418d8c8d0001006e00e801b156a14b200dc1af0f4221043818447014600741ef801b22ca01ea00dd04f04961d3c14490fd0171006600c81ad0002006400e800b001a323c002880700363f2492880c91f8d006e00e87cb018e007c26380b31f89006600c801b0002056c00e87cb018e131c0598040803700040ad800b1f41006600e801907fe056a00cc019064e010200cc01d0151004e04b809b0209003e0d6800080170094009871f002600c400d853d0082149c1508019000600840008c8d098e027400580111c21002e0058027001e01d4033402180823e7c07283e1007a383200dc013019a002e00c860d002620f401880750d8e1bbc848805900160c84034825300361ad483f9255070e0d9404a401b8d8e1b5433e8251059619ca00cc0130e3e004c01880031f460164020804b01ba005e0088f988027023400b8013000e064c02c806c802f064c003801300ea3d240528ecf098e273c3b14013802e001c0c980131c1d005e009800300c9004e0468193000e008c001805900820324708400b8082000c00580c91f3500460a48013004a0042009c001035a0c842938c8d098e0024016804108d6038404e8e14802300040d683210a4e00447a483191c1e00b4020846b084e1f443a181431d9d004616480008013011c000c00100160024006802500321b9a000c01b0042004c0008011002e009401480090df21e1c005800d1fa206fc01c915909b600645688da680533f4c010c52f0015005e06480088023002c004800d0426470408081d9238609a41c48a808003002437887cf0002402c37c88070026002c0068011003600a400f80cf0016002400685f90df21e1c00b8565042636cc0a682dd07c60084958884904c2136c06c80ae8053006c0088009000a1be43c3801300e63f6c0df80710f95004600592510021007e1258447035e18841ee80928023004c00f8009000a1be43c38003002200a46da81af037e05dc24d4029810e0022008c00b00120044006401f801200143768ff30016003410880290bf2026c00f803f0632399c04584db0d11004e01280130016177417080df1c49004e00480012016004c1f18849009a0ec2010c3ed0011005e41786cf2381004e00480050016003400985f924a2032469a4013801600240068d370422007c18c8dfd02ee01d471880c71c69002600480b50006004c0058dc5027a) (ReplayFast.packedGroup 4 0x50012056c0018005000200240058fa1004a3e6400d8e0c8007000400680e70009000600280070016000c0d680011f8600947db805d00c6031c9288fbe800f0394000832109ee068c002c025000a001c00780db0016000c7e18fb71c3604fc7e0400f800e001400580031f863edc70d8fc10496111c8ea880701a202d47df4007800206b4001800f016a001c00280010642323429384c700220014005800302523eba003c0410076001c0f2401180060044018817302de47f2008c0031f5a3e8c0868e10801f0004002800b000604a406e826d035a0c9c7d68faf1f46049404c8040800b003c0088005004a06b400085dd002a002c0018e831f7a3eec38480a7014100460128005001600447de8fbb1c32092c05a8fb9229a069a007c0050016003c06a8031004a3e9c7d4801301ba11cc533824b1c1d004e0128031000a005a007c005000e00947cc81c3000203b400880dd153201fa002c019000a0e9470f8001002203b40d68dc91c2a01fc01880f6800b007400c8005001e056c706400f87c21c2400880dc800b07741f0801d00320e94007870903ce370470e80130009007600c801d003e002c0078e20803f00c40058e16803b006400580d5001a001c70b401980420034010801f0036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30593 : (runProg 6 (evenMask 217) (s30593,get4 s30593 0) p30593).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 24] [15] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [15] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6147 := (m.poolC false [6, 51] [63] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6189 := (m.poolC false [9, 24] [15] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6263 := (m.poolC false [10, 36] [63] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6271 := (m.poolC false [10, 51] [63] 0 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6513 := (m.poolC false [24, 53] [15] 0 0 (by decide))
  have Z6515 := (m.poolC false [24, 53] [63] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  intro h3 h5 h9 h21 h50 h55 h57 h66 h70 h74 h85 h89 h105 h114 h122 h123 h125
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u119 := (R u55 Z2787 55)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u59 := (R u123 Z2999 123)
  have u61 := (R u125 Z3105 125)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s30593 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3800,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z999,Z4900,Z999,Z999⟩,⟨Z1853,(R Z5955 u70 70),Z1853,Z1853⟩,⟨Z2674,(R (R Z6948 u70 70) u89 89),Z2674,Z2674⟩⟩,⟨⟨Z308,Z4070,Z308,Z308⟩,⟨(R (R Z1200 u85 85) u119 119),Z5077,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨Z2021,(R (R Z6191 u74 74) u89 89),Z2021,Z2021⟩,⟨(R u123 Z3032 123),Z7102,(R u123 Z3032 123),(R u123 Z3032 123)⟩⟩,⟨⟨Z542,Z4334,Z542,Z542⟩,⟨(R u96 Z1450 96),Z5247,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2247 48),(R Z6515 u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3333,Z7302,Z3333,Z3333⟩⟩,⟨⟨(R Z720 u74 74),Z4670,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u32 Z1639 32),Z5486,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2410 48),Z6793,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3519,(R Z7514 u89 89),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3832,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1030,Z4921,Z1030,Z1030⟩,⟨(R (R Z1893 u5 5) u33 33),Z6000,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z6987 u70 70) u89 89),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z348,Z4134,Z348,Z348⟩,⟨(R u96 Z1238 96),Z5137,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2050 48),Z6258,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u123 (R u122 Z3082 122) 123),(R Z7174 u74 74),(R u123 (R u122 Z3082 122) 123),(R u123 (R u122 Z3082 122) 123)⟩⟩,⟨⟨Z580,Z4406,Z580,Z580⟩,⟨(R (R Z1513 u85 85) u89 89),Z5269,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 Z2285 112),Z6612,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3393,(R Z7345 u89 89),Z3393,Z3393⟩⟩,⟨⟨Z763,Z4735,Z763,Z763⟩,⟨(R u96 Z1657 96),Z5666,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2461 48),(R Z6833 u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3614,(R Z7583 u89 89),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z161,Z3877,Z161,Z161⟩,⟨(R u21 Z1100 21),Z4957,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1931,(R Z6048 u70 70),Z1931,Z1931⟩,⟨(R u55 Z2807 55),(R Z7043 u74 74),(R u55 Z2807 55),(R u55 Z2807 55)⟩⟩,⟨⟨Z389,Z4198,Z389,Z389⟩,⟨Z1315,Z5184,Z1315,Z1315⟩,⟨(R (R u105 (R Z2133 u97 97) 105) u121 121),Z6314,(R (R u105 (R Z2133 u97 97) 105) u121 121),(R (R u105 (R Z2133 u97 97) 105) u121 121)⟩,⟨(R (R Z3181 u58 58) u61 61),(R (R Z7204 u74 74) u89 89),(R (R Z3181 u58 58) u61 61),(R (R Z3181 u58 58) u61 61)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4490,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1556 96),Z5331,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u125 (R u105 Z2340 105) 125),Z6734,(R u125 (R u105 Z2340 105) 125),(R u125 (R u105 Z2340 105) 125)⟩,⟨Z3445,Z7403,Z3445,Z3445⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4768,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1770,Z5739,Z1770,Z1770⟩,⟨(R u112 Z2481 112),(R (R Z6890 u70 70) u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3649,(R Z7699 u89 89),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3998,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1148,Z5058,Z1148,Z1148⟩,⟨(R Z1976 u70 70),(R Z6126 u89 89),(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨(R Z2890 u119 119),Z7072,(R Z2890 u119 119),(R Z2890 u119 119)⟩⟩,⟨⟨Z477,Z4266,Z477,Z477⟩,⟨(R Z1407 u89 89),Z5217,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R (R Z2212 u41 41) u59 59),Z6410,(R (R Z2212 u41 41) u59 59),(R (R Z2212 u41 41) u59 59)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7248 u74 74),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z666,Z4582,Z666,Z666⟩,⟨(R u96 Z1599 96),Z5407,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2385 112),(R Z6758 u74 74),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3491,Z7447,Z3491,Z3491⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4804,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1821,Z5786,Z1821,Z1821⟩,⟨Z2628,(R Z6917 u70 70),Z2628,Z2628⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3817,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1014,Z4908,Z1014,Z1014⟩,⟨Z1858,(R Z5963 u74 74),Z1858,Z1858⟩,⟨(R Z2678 u114 114),(R Z6953 u70 70),(R Z2678 u114 114),(R Z2678 u114 114)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4086,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1209 32),Z5093,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2027 u119 119),(R Z6198 u74 74),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R u123 Z3043 123),(R Z7122 u89 89),(R u123 Z3043 123),(R u123 Z3043 123)⟩⟩,⟨⟨Z550,Z4350,Z550,Z550⟩,⟨(R u96 Z1457 96),Z5251,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2254 48),Z6540,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3341,Z7311,Z3341,Z3341⟩⟩,⟨⟨Z735,Z4686,Z735,Z735⟩,⟨(R u96 Z1645 96),Z5538,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2430 112),Z6798,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3525,Z7523,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3859,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1038,Z4926,Z1038,Z1038⟩,⟨Z1899,(R Z6029 u70 70),Z1899,Z1899⟩,⟨Z2774,(R Z6996 u70 70),Z2774,Z2774⟩⟩,⟨⟨Z352,Z4150,Z352,Z352⟩,⟨(R u96 Z1245 96),Z5142,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2065 112),Z6270,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u125 Z3135 125),(R Z7179 u74 74),(R u125 Z3135 125),(R u125 Z3135 125)⟩⟩,⟨⟨Z591,Z4422,Z591,Z591⟩,⟨(R u32 Z1522 32),Z5280,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2304,(R Z6715 u70 70),Z2304,Z2304⟩,⟨Z3399,Z7354,Z3399,Z3399⟩⟩,⟨⟨Z774,Z4740,Z774,Z774⟩,⟨Z1725,Z5686,Z1725,Z1725⟩,⟨(R u48 Z2467 48),Z6842,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3618,Z7592,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z172,Z3881,Z172,Z172⟩,⟨(R u21 Z1104 21),Z5001,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1950,(R Z6066 u70 70),Z1950,Z1950⟩,⟨(R u55 (R Z2811 u53 53) 55),(R Z7048 u74 74),(R u55 (R Z2811 u53 53) 55),(R u55 (R Z2811 u53 53) 55)⟩⟩,⟨⟨(R Z403 u70 70),Z4214,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R Z1333 u58 58),Z5192,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨Z2151,Z6330,Z2151,Z2151⟩,⟨(R u125 (R u122 Z3190 122) 125),(R Z7209 u74 74),(R u125 (R u122 Z3190 122) 125),(R u125 (R u122 Z3190 122) 125)⟩⟩,⟨⟨Z646,Z4518,Z646,Z646⟩,⟨(R u96 Z1560 96),Z5362,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2351 48),Z6739,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3454,Z7413,Z3454,Z3454⟩⟩,⟨⟨Z900,Z4775,Z900,Z900⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5746,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2485 112),(R Z6895 u70 70),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3660,(R Z7718 u89 89),Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z258,Z4014,Z258,Z258⟩,⟨(R u21 Z1162 21),Z5062,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z1988,Z6134,Z1988,Z1988⟩,⟨(R u122 Z2984 122),Z7082,(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨(R Z483 u9 9),Z4282,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u32 Z1419 32),Z5222,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u105 Z2219 105),Z6417,(R u105 Z2219 105),(R u105 Z2219 105)⟩,⟨Z3317,(R Z7257 u74 74),Z3317,Z3317⟩⟩,⟨⟨Z671,Z4598,Z671,Z671⟩,⟨(R u96 Z1603 96),Z5422,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2389 112),Z6769,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3498,Z7456,Z3498,Z3498⟩⟩,⟨⟨Z967,Z4817,Z967,Z967⟩,⟨Z1832,Z5816,Z1832,Z1832⟩,⟨Z2648,(R Z6922 u70 70),Z2648,Z2648⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3823,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1018,Z4912,Z1018,Z1018⟩,⟨Z1865,Z5979,Z1865,Z1865⟩,⟨(R u125 (R u113 Z2724 113) 125),(R Z6962 u70 70),(R u125 (R u113 Z2724 113) 125),(R u125 (R u113 Z2724 113) 125)⟩⟩,⟨⟨Z330,Z4102,Z330,Z330⟩,⟨(R u32 Z1216 32),Z5106,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2032 48),(R Z6212 u74 74),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u123 (R Z3049 u121 121) 123),Z7131,(R u123 (R Z3049 u121 121) 123),(R u123 (R Z3049 u121 121) 123)⟩⟩,⟨⟨Z561,Z4366,Z561,Z561⟩,⟨(R u21 Z1471 21),Z5260,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R u48 Z2261 48),Z6569,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3372,(R Z7321 u89 89),Z3372,Z3372⟩⟩,⟨⟨Z739,Z4702,Z739,Z739⟩,⟨(R u96 Z1649 96),Z5583,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2434 112),Z6808,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3560,Z7533,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3863,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u21 Z1044 21),Z4930,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R Z1918 u97 97),(R (R Z6035 u70 70) u74 74),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R Z2781 u114 114),(R Z7010 u70 70),(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨Z357,Z4166,Z357,Z357⟩,⟨(R u57 Z1258 57),Z5146,(R u57 Z1258 57),(R u57 Z1258 57)⟩,⟨(R u112 Z2073 112),Z6276,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u125 Z3151 125),(R Z7189 u74 74),(R u125 Z3151 125),(R u125 Z3151 125)⟩⟩,⟨⟨Z616,Z4446,Z616,Z616⟩,⟨(R u32 Z1532 32),Z5293,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u105 Z2326 105),(R Z6721 u70 70),(R u105 Z2326 105),(R u105 Z2326 105)⟩,⟨Z3425,Z7365,Z3425,Z3425⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4751,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1736 u33 33) u50 50),Z5706,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2473 112),Z6857,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3633,Z7606,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z185,Z3885,Z185,Z185⟩,⟨Z1134,Z5014,Z1134,Z1134⟩,⟨Z1956,(R Z6081 u70 70),Z1956,Z1956⟩,⟨(R u55 Z2841 55),(R Z7057 u89 89),(R u55 Z2841 55),(R u55 Z2841 55)⟩⟩,⟨⟨(R u105 (R u65 Z447 65) 105),Z4234,(R u105 (R u65 Z447 65) 105),(R u105 (R u65 Z447 65) 105)⟩,⟨Z1360,Z5203,Z1360,Z1360⟩,⟨(R Z2162 u58 58),Z6370,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R (R Z3234 u59 59) u61 61),(R Z7218 u74 74),(R (R Z3234 u59 59) u61 61),(R (R Z3234 u59 59) u61 61)⟩⟩,⟨⟨Z651,Z4538,Z651,Z651⟩,⟨(R u32 Z1574 32),Z5380,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2361 48),(R Z6748 u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3460,Z7418,Z3460,Z3460⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4780,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1808,Z5757,Z1808,Z1808⟩,⟨(R u113 Z2517 113),(R (R Z6903 u70 70) u74 74),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3666,Z7742,Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z262,Z4034,Z262,Z262⟩,⟨(R u55 Z1168 55),Z5066,(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨(R u55 Z1994 55),Z6150,(R u55 Z1994 55),(R u55 Z1994 55)⟩,⟨(R u122 (R (R Z2993 u114 114) u121 121) 122),Z7087,(R u122 (R (R Z2993 u114 114) u121 121) 122),(R u122 (R (R Z2993 u114 114) u121 121) 122)⟩⟩,⟨⟨Z519,Z4302,Z519,Z519⟩,⟨(R u32 Z1426 32),Z5228,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u123 (R u105 Z2227 105) 123),Z6425,(R u123 (R u105 Z2227 105) 123),(R u123 (R u105 Z2227 105) 123)⟩,⟨Z3321,(R Z7267 u74 74),Z3321,Z3321⟩⟩,⟨⟨Z679,Z4614,Z679,Z679⟩,⟨(R u96 Z1607 96),Z5459,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2402 48),Z6774,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3505,(R Z7490 u89 89),Z3505,Z3505⟩⟩,⟨⟨Z985,Z4848,Z985,Z985⟩,⟨Z1844,Z5865,Z1844,Z1844⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6932 u70 70),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3828,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1025,Z4917,Z1025,Z1025⟩,⟨Z1869,Z5992,Z1869,Z1869⟩,⟨Z2750,(R (R Z6982 u70 70) u89 89),Z2750,Z2750⟩⟩,⟨⟨Z340,Z4118,Z340,Z340⟩,⟨(R u96 Z1229 96),Z5122,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2044 48),Z6242,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z3077 u59 59),Z7140,(R Z3077 u59 59),(R Z3077 u59 59)⟩⟩,⟨⟨Z565,Z4386,Z565,Z565⟩,⟨(R u21 Z1483 21),Z5264,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u112 Z2275 112),Z6584,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3384,Z7326,Z3384,Z3384⟩⟩,⟨⟨Z747,Z4722,Z747,Z747⟩,⟨(R u96 Z1653 96),Z5624,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2456 48),Z6813,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3589,(R Z7578 u89 89),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z152,Z3873,Z152,Z152⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z4935,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z1924,(R Z6041 u70 70),Z1924,Z1924⟩,⟨(R Z2786 u114 114),(R Z7038 u74 74),(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z378,Z4182,Z378,Z378⟩,⟨Z1307,Z5164,Z1307,Z1307⟩,⟨(R u105 Z2110 105),(R Z6306 u89 89),(R u105 Z2110 105),(R u105 Z2110 105)⟩,⟨(R u125 (R Z3156 u121 121) 125),(R Z7194 u74 74),(R u125 (R Z3156 u121 121) 125),(R u125 (R Z3156 u121 121) 125)⟩⟩,⟨⟨Z622,Z4466,Z622,Z622⟩,⟨(R u96 Z1546 96),Z5305,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u125 Z2335 125),(R Z6726 u70 70),(R u125 Z2335 125),(R u125 Z2335 125)⟩,⟨Z3434,Z7398,Z3434,Z3434⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4757,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z5721,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2477 112),(R Z6885 u70 70),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3642,(R Z7689 u89 89),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3982,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R (R Z1144 u70 70) u85 85),Z5028,(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨(R Z1972 u70 70),Z6106,(R Z1972 u70 70),(R Z1972 u70 70)⟩,⟨Z2882,Z7062,Z2882,Z2882⟩⟩,⟨⟨Z472,Z4250,Z472,Z472⟩,⟨(R u123 Z1395 123),Z5212,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨(R u122 (R u105 Z2170 105) 122),Z6384,(R u122 (R u105 Z2170 105) 122),(R u122 (R u105 Z2170 105) 122)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7238 u74 74) u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z656,Z4558,Z656,Z656⟩,⟨(R u32 Z1578 32),Z5391,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2375 112),(R (R Z6753 u74 74) u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3465,(R Z7438 u89 89),Z3465,Z3465⟩⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z4789,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨(R Z1815 u97 97),Z5764,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2605 113),(R (R Z6908 u70 70) u74 74),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3680,Z7782,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),Z4054,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R (R Z1196 u85 85) u119 119),Z5070,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨Z2010,(R Z6178 u74 74),Z2010,Z2010⟩,⟨(R u122 (R (R Z2997 u114 114) u121 121) 122),Z7097,(R u122 (R (R Z2997 u114 114) u121 121) 122),(R u122 (R (R Z2997 u114 114) u121 121) 122)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4318,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1440 96),Z5233,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u123 Z2232 123),(R Z6494 u89 89),(R u123 Z2232 123),(R u123 Z2232 123)⟩,⟨Z3326,Z7297,Z3326,Z3326⟩⟩,⟨⟨Z695,Z4634,Z695,Z695⟩,⟨(R u32 Z1630 32),Z5476,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2406 48),Z6784,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3512,Z7495,Z3512,Z3512⟩⟩,⟨⟨Z990,Z4868,Z990,Z990⟩,⟨Z1848,(R Z5887 u74 74),Z1848,Z1848⟩,⟨Z2664,(R Z6937 u70 70),Z2664,Z2664⟩,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3810,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1005,Z4904,Z1005,Z1005⟩,⟨Z1854,(R Z5956 u70 70),Z1854,Z1854⟩,⟨(R Z2675 u114 114),(R Z6949 u70 70),(R Z2675 u114 114),(R Z2675 u114 114)⟩⟩,⟨⟨Z309,Z4074,Z309,Z309⟩,⟨Z1201,Z5083,Z1201,Z1201⟩,⟨(R Z2024 u119 119),(R Z6193 u74 74),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u123 Z3033 123),(R Z7118 u89 89),(R u123 Z3033 123),(R u123 Z3033 123)⟩⟩,⟨⟨Z544,Z4338,Z544,Z544⟩,⟨(R u96 Z1451 96),Z5248,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2248 48),Z6534,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3335,Z7307,Z3335,Z3335⟩⟩,⟨⟨(R Z721 u70 70),Z4674,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u32 Z1642 32),Z5487,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2411 48),(R Z6795 u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3521,(R Z7516 u89 89),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3837,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1031,Z4922,Z1031,Z1031⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6005,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z6992 u70 70),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z349,Z4138,Z349,Z349⟩,⟨(R u96 Z1241 96),Z5138,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2058 112),Z6261,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u123 Z3087 123),(R Z7175 u74 74),(R u123 Z3087 123),(R u123 Z3087 123)⟩⟩,⟨⟨Z581,Z4410,Z581,Z581⟩,⟨Z1519,Z5271,Z1519,Z1519⟩,⟨(R u112 Z2286 112),Z6656,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3394,(R Z7347 u89 89),Z3394,Z3394⟩⟩,⟨⟨Z771,Z4736,Z771,Z771⟩,⟨(R u96 Z1658 96),Z5671,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2464 48),(R Z6834 u89 89),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3615,Z7588,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3878,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨(R u21 Z1101 21),Z4971,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1934,(R Z6050 u70 70),Z1934,Z1934⟩,⟨(R u55 (R (R Z2808 u51 51) u53 53) 55),(R Z7044 u74 74),(R u55 (R (R Z2808 u51 51) u53 53) 55),(R u55 (R (R Z2808 u51 51) u53 53) 55)⟩⟩,⟨⟨Z398,Z4202,Z398,Z398⟩,⟨Z1321,Z5185,Z1321,Z1321⟩,⟨(R (R u105 (R Z2134 u97 97) 105) u121 121),Z6317,(R (R u105 (R Z2134 u97 97) 105) u121 121),(R (R u105 (R Z2134 u97 97) 105) u121 121)⟩,⟨(R Z3182 u61 61),(R Z7205 u74 74),(R Z3182 u61 61),(R Z3182 u61 61)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4498,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1557 96),Z5333,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u125 Z2341 125),Z6735,(R u125 Z2341 125),(R u125 Z2341 125)⟩,⟨Z3446,Z7405,Z3446,Z3446⟩⟩,⟨⟨Z883,Z4769,Z883,Z883⟩,⟨(R (R Z1786 u33 33) u51 51),Z5743,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2482 112),(R Z6891 u70 70),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3651,(R Z7700 u89 89),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4002,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u21 Z1151 21),Z5059,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z1977,Z6129,Z1977,Z1977⟩,⟨(R Z2891 u119 119),Z7073,(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨Z478,Z4270,Z478,Z478⟩,⟨Z1413,Z5218,Z1413,Z1413⟩,⟨(R Z2214 u59 59),Z6411,(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7249 u74 74),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z667,Z4586,Z667,Z667⟩,⟨(R u96 Z1600 96),Z5414,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2386 112),(R Z6759 u74 74),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3493,Z7448,Z3493,Z3493⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4805,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1822,Z5792,Z1822,Z1822⟩,⟨Z2645,(R Z6918 u70 70),Z2645,Z2645⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3818,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1015,Z4909,Z1015,Z1015⟩,⟨Z1859,Z5966,Z1859,Z1859⟩,⟨(R Z2680 u114 114),(R Z6954 u70 70),(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4090,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1210 32),Z5097,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2028 u119 119),(R Z6202 u74 74),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R u123 Z3044 123),(R Z7123 u89 89),(R u123 Z3044 123),(R u123 Z3044 123)⟩⟩,⟨⟨Z557,Z4354,Z557,Z557⟩,⟨(R u96 Z1458 96),Z5253,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2255 48),Z6548,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3351,Z7312,Z3351,Z3351⟩⟩,⟨⟨Z736,Z4690,Z736,Z736⟩,⟨(R u96 Z1646 96),Z5543,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2431 112),Z6800,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3528,Z7525,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3860,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1039,Z4927,Z1039,Z1039⟩,⟨Z1900,(R Z6030 u70 70),Z1900,Z1900⟩,⟨Z2775,(R Z7001 u70 70),Z2775,Z2775⟩⟩,⟨⟨Z353,Z4154,Z353,Z353⟩,⟨(R u96 Z1247 96),Z5143,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2067 112),Z6271,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u125 Z3139 125),(R Z7180 u74 74),(R u125 Z3139 125),(R u125 Z3139 125)⟩⟩,⟨⟨(R Z612 u74 74),Z4430,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u32 Z1523 32),Z5281,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R (R Z2316 u41 41) u61 61),(R Z6717 u70 70),(R (R Z2316 u41 41) u61 61),(R (R Z2316 u41 41) u61 61)⟩,⟨Z3412,Z7356,Z3412,Z3412⟩⟩,⟨⟨Z775,Z4743,Z775,Z775⟩,⟨(R (R Z1733 u33 33) u50 50),Z5692,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2469 48),Z6848,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3619,Z7597,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z173,Z3882,Z173,Z173⟩,⟨(R u21 Z1105 21),Z5002,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1951,(R Z6070 u70 70),Z1951,Z1951⟩,⟨(R u55 (R Z2812 u51 51) 55),Z7053,(R u55 (R Z2812 u51 51) 55),(R u55 (R Z2812 u51 51) 55)⟩⟩,⟨⟨Z404,Z4218,Z404,Z404⟩,⟨(R u122 Z1348 122),Z5196,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨Z2154,Z6352,Z2154,Z2154⟩,⟨(R u125 (R u122 Z3191 122) 125),(R Z7210 u74 74),(R u125 (R u122 Z3191 122) 125),(R u125 (R u122 Z3191 122) 125)⟩⟩,⟨⟨Z647,Z4522,Z647,Z647⟩,⟨(R u96 Z1561 96),Z5368,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2352 48),Z6740,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3455,Z7414,Z3455,Z3455⟩⟩,⟨⟨(R Z904 u17 17),Z4776,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1797,Z5747,Z1797,Z1797⟩,⟨(R u112 Z2487 112),(R Z6896 u70 70),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3661,Z7733,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z259,Z4018,Z259,Z259⟩,⟨(R u55 (R u21 Z1163 21) 55),Z5063,(R u55 (R u21 Z1163 21) 55),(R u55 (R u21 Z1163 21) 55)⟩,⟨(R u55 Z1989 55),Z6138,(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨(R u122 Z2985 122),(R Z7084 u89 89),(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨(R Z484 u9 9),Z4290,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u32 Z1420 32),Z5224,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u123 Z2223 123),Z6418,(R u123 Z2223 123),(R u123 Z2223 123)⟩,⟨Z3318,(R Z7259 u74 74),Z3318,Z3318⟩⟩,⟨⟨Z676,Z4602,Z676,Z676⟩,⟨(R u96 Z1604 96),Z5426,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2390 112),Z6770,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3500,Z7462,Z3500,Z3500⟩⟩,⟨⟨Z979,Z4818,Z979,Z979⟩,⟨Z1834,Z5817,Z1834,Z1834⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6923 u70 70),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3824,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1019,Z4913,Z1019,Z1019⟩,⟨Z1866,(R Z5985 u89 89),Z1866,Z1866⟩,⟨Z2734,(R Z6963 u70 70),Z2734,Z2734⟩⟩,⟨⟨Z334,Z4106,Z334,Z334⟩,⟨(R u32 Z1218 32),Z5107,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2035 48),(R Z6216 u74 74),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u123 (R Z3051 u121 121) 123),Z7132,(R u123 (R Z3051 u121 121) 123),(R u123 (R Z3051 u121 121) 123)⟩⟩,⟨⟨Z562,Z4374,Z562,Z562⟩,⟨Z1472,Z5261,Z1472,Z1472⟩,⟨(R u112 Z2269 112),Z6570,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3375,Z7322,Z3375,Z3375⟩⟩,⟨⟨Z740,Z4710,Z740,Z740⟩,⟨(R u96 Z1650 96),Z5586,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2435 112),Z6809,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3564,Z7534,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3864,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z4931,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨(R Z1920 u97 97),(R Z6037 u70 70),(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R Z2782 u114 114),(R Z7011 u70 70),(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨Z359,Z4170,Z359,Z359⟩,⟨(R u57 Z1261 57),Z5147,(R u57 Z1261 57),(R u57 Z1261 57)⟩,⟨(R u112 Z2074 112),Z6294,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u125 (R Z3152 u121 121) 125),(R (R Z7191 u74 74) u89 89),(R u125 (R Z3152 u121 121) 125),(R u125 (R Z3152 u121 121) 125)⟩⟩,⟨⟨(R Z617 u74 74),Z4450,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1533 32),Z5298,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u125 (R u105 Z2327 105) 125),(R Z6722 u70 70),(R u125 (R u105 Z2327 105) 125),(R u125 (R u105 Z2327 105) 125)⟩,⟨Z3427,Z7371,Z3427,Z3427⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4753,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1737 u33 33) u50 50),Z5707,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2474 112),Z6858,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3635,Z7607,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z186,Z3886,Z186,Z186⟩,⟨Z1139,Z5015,Z1139,Z1139⟩,⟨Z1958,(R Z6082 u70 70),Z1958,Z1958⟩,⟨(R u55 Z2843 55),Z7058,(R u55 Z2843 55),(R u55 Z2843 55)⟩⟩,⟨⟨(R u105 (R u65 Z450 65) 105),Z4238,(R u105 (R u65 Z450 65) 105),(R u105 (R u65 Z450 65) 105)⟩,⟨Z1371,Z5208,Z1371,Z1371⟩,⟨(R u105 Z2164 105),Z6372,(R u105 Z2164 105),(R u105 Z2164 105)⟩,⟨(R u125 (R u123 Z3249 123) 125),(R Z7219 u74 74),(R u125 (R u123 Z3249 123) 125),(R u125 (R u123 Z3249 123) 125)⟩⟩,⟨⟨Z652,Z4542,Z652,Z652⟩,⟨(R u32 Z1575 32),Z5381,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2362 48),(R Z6749 u74 74),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3462,(R Z7434 u89 89),Z3462,Z3462⟩⟩,⟨⟨Z920,Z4782,Z920,Z920⟩,⟨(R Z1812 u97 97),Z5758,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u121 121),(R (R Z6904 u70 70) u74 74),(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u121 121),(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u121 121)⟩,⟨Z3668,Z7743,Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z263,Z4038,Z263,Z263⟩,⟨Z1180,Z5067,Z1180,Z1180⟩,⟨(R u55 Z1996 55),Z6152,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨(R u122 (R (R Z2994 u114 114) u121 121) 122),Z7089,(R u122 (R (R Z2994 u114 114) u121 121) 122),(R u122 (R (R Z2994 u114 114) u121 121) 122)⟩⟩,⟨⟨Z522,Z4306,Z522,Z522⟩,⟨(R u32 Z1430 32),Z5230,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u123 (R u105 Z2229 105) 123),Z6427,(R u123 (R u105 Z2229 105) 123),(R u123 (R u105 Z2229 105) 123)⟩,⟨Z3322,(R Z7278 u74 74),Z3322,Z3322⟩⟩,⟨⟨Z680,Z4618,Z680,Z680⟩,⟨(R u96 Z1608 96),Z5460,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2403 48),Z6779,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3506,Z7491,Z3506,Z3506⟩⟩,⟨⟨Z986,Z4854,Z986,Z986⟩,⟨Z1845,Z5870,Z1845,Z1845⟩,⟨Z2659,(R Z6933 u70 70),Z2659,Z2659⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3829,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1027,Z4918,Z1027,Z1027⟩,⟨Z1870,Z5994,Z1870,Z1870⟩,⟨Z2754,(R (R Z6983 u70 70) u89 89),Z2754,Z2754⟩⟩,⟨⟨Z341,Z4122,Z341,Z341⟩,⟨(R u96 Z1232 96),Z5127,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2045 48),(R Z6250 u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z3078 u58 58),Z7146,(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨Z567,Z4390,Z567,Z567⟩,⟨(R Z1489 u61 61),Z5265,(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨(R u112 Z2279 112),Z6606,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3385,Z7327,Z3385,Z3385⟩⟩,⟨⟨Z748,Z4730,Z748,Z748⟩,⟨(R u96 Z1654 96),Z5649,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2457 48),(R Z6829 u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3591,(R Z7579 u89 89),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z158,Z3874,Z158,Z158⟩,⟨Z1095,Z4940,Z1095,Z1095⟩,⟨Z1925,(R Z6042 u70 70),Z1925,Z1925⟩,⟨(R u55 Z2795 55),(R Z7039 u74 74),(R u55 Z2795 55),(R u55 Z2795 55)⟩⟩,⟨⟨Z379,Z4186,Z379,Z379⟩,⟨Z1310,Z5170,Z1310,Z1310⟩,⟨(R u105 Z2116 105),(R Z6307 u89 89),(R u105 Z2116 105),(R u105 Z2116 105)⟩,⟨(R u125 (R Z3157 u121 121) 125),(R Z7196 u74 74),(R u125 (R Z3157 u121 121) 125),(R u125 (R Z3157 u121 121) 125)⟩⟩,⟨⟨Z628,Z4474,Z628,Z628⟩,⟨(R u96 Z1547 96),Z5306,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u125 Z2337 125),(R Z6731 u74 74),(R u125 Z2337 125),(R u125 Z2337 125)⟩,⟨Z3436,(R Z7400 u89 89),Z3436,Z3436⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4760,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z5728,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2478 112),(R Z6886 u70 70),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3644,(R Z7691 u89 89),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3986,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R (R Z1145 u70 70) u85 85),Z5030,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R Z1973 u70 70),Z6110,(R Z1973 u70 70),(R Z1973 u70 70)⟩,⟨Z2885,Z7063,Z2885,Z2885⟩⟩,⟨⟨Z473,Z4254,Z473,Z473⟩,⟨(R u123 Z1396 123),Z5213,(R u123 Z1396 123),(R u123 Z1396 123)⟩,⟨Z2189,(R Z6405 u89 89),Z2189,Z2189⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7239 u74 74) u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z658,Z4566,Z658,Z658⟩,⟨(R u32 Z1579 32),Z5396,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2376 112),(R Z6754 u74 74),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3467,(R Z7439 u89 89),Z3467,Z3467⟩⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z4799,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨(R Z1817 u97 97),Z5783,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u123 (R u113 Z2615 113) 123),(R (R Z6909 u70 70) u74 74),(R u123 (R u113 Z2615 113) 123),(R u123 (R u113 Z2615 113) 123)⟩,⟨Z3708,Z7803,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4058,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R (R Z1197 u85 85) u119 119),Z5071,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨Z2014,(R Z6182 u74 74),Z2014,Z2014⟩,⟨(R u122 (R Z2998 u114 114) 122),Z7098,(R u122 (R Z2998 u114 114) 122),(R u122 (R Z2998 u114 114) 122)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4322,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1444 96),Z5234,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u123 Z2235 123),(R Z6497 u89 89),(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨Z3327,Z7298,Z3327,Z3327⟩⟩,⟨⟨Z697,Z4638,Z697,Z697⟩,⟨(R u32 Z1634 32),Z5477,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2407 48),Z6785,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3514,Z7496,Z3514,Z3514⟩⟩,⟨⟨Z991,Z4875,Z991,Z991⟩,⟨Z1850,Z5895,Z1850,Z1850⟩,⟨Z2671,(R Z6938 u70 70),Z2671,Z2671⟩,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3813,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1009,Z4906,Z1009,Z1009⟩,⟨Z1856,Z5958,Z1856,Z1856⟩,⟨(R Z2676 u114 114),(R Z6950 u70 70),(R Z2676 u114 114),(R Z2676 u114 114)⟩⟩,⟨⟨Z310,Z4078,Z310,Z310⟩,⟨(R u32 Z1203 32),Z5088,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2025,(R Z6194 u74 74),Z2025,Z2025⟩,⟨(R u123 Z3035 123),(R Z7119 u89 89),(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩,⟨⟨Z545,Z4342,Z545,Z545⟩,⟨(R u96 Z1452 96),Z5249,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2249 48),Z6536,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3337,(R Z7309 u89 89),Z3337,Z3337⟩⟩,⟨⟨(R (R Z723 u70 70) u74 74),Z4678,(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨(R u96 Z1643 96),Z5505,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2428 112),Z6796,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3522,(R Z7517 u89 89),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3854,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1036,Z4923,Z1036,Z1036⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6008,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2764,(R Z6993 u70 70),Z2764,Z2764⟩⟩,⟨⟨Z350,Z4142,Z350,Z350⟩,⟨(R u96 Z1242 96),Z5139,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2061 112),Z6262,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u125 Z3133 125),(R (R Z7177 u74 74) u89 89),(R u125 Z3133 125),(R u125 Z3133 125)⟩⟩,⟨⟨Z588,Z4414,Z588,Z588⟩,⟨(R u32 Z1520 32),Z5272,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2287 112),(R Z6713 u70 70),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3395,(R Z7348 u89 89),Z3395,Z3395⟩⟩,⟨⟨Z772,Z4737,Z772,Z772⟩,⟨Z1712,Z5679,Z1712,Z1712⟩,⟨(R u48 Z2465 48),Z6839,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3616,Z7589,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3879,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u21 Z1102 21),Z4975,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1941,(R (R Z6058 u70 70) u89 89),Z1941,Z1941⟩,⟨(R u55 (R (R Z2809 u51 51) u53 53) 55),(R Z7045 u74 74),(R u55 (R (R Z2809 u51 51) u53 53) 55),(R u55 (R (R Z2809 u51 51) u53 53) 55)⟩⟩,⟨⟨(R Z400 u70 70),Z4206,(R Z400 u70 70),(R Z400 u70 70)⟩,⟨Z1324,Z5186,Z1324,Z1324⟩,⟨(R (R u105 (R Z2135 u97 97) 105) u121 121),Z6318,(R (R u105 (R Z2135 u97 97) 105) u121 121),(R (R u105 (R Z2135 u97 97) 105) u121 121)⟩,⟨(R Z3184 u58 58),(R Z7206 u74 74),(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4506,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1558 96),Z5357,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2349 48),(R Z6737 u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3449,Z7406,Z3449,Z3449⟩⟩,⟨⟨Z894,Z4772,Z894,Z894⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5744,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2483 112),(R Z6892 u70 70),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3654,(R Z7706 u89 89),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4006,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u21 Z1160 21),Z5060,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1981,Z6130,Z1981,Z1981⟩,⟨Z2892,Z7074,Z2892,Z2892⟩⟩,⟨⟨(R Z480 u9 9),Z4274,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R u32 Z1414 32),Z5220,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u105 Z2217 105),Z6412,(R u105 Z2217 105),(R u105 Z2217 105)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7251 u74 74),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z668,Z4590,Z668,Z668⟩,⟨(R u96 Z1601 96),Z5416,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2387 112),Z6765,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3495,Z7453,Z3495,Z3495⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4806,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1827,Z5813,Z1827,Z1827⟩,⟨Z2646,(R Z6919 u70 70),Z2646,Z2646⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3820,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1016,Z4910,Z1016,Z1016⟩,⟨Z1860,Z5970,Z1860,Z1860⟩,⟨(R u125 (R u113 Z2712 113) 125),(R (R Z6960 u70 70) u89 89),(R u125 (R u113 Z2712 113) 125),(R u125 (R u113 Z2712 113) 125)⟩⟩,⟨⟨Z328,Z4094,Z328,Z328⟩,⟨(R u32 Z1212 32),Z5100,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z2029 u119 119),(R Z6204 u74 74),(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R u123 (R Z3046 u121 121) 123),Z7128,(R u123 (R Z3046 u121 121) 123),(R u123 (R Z3046 u121 121) 123)⟩⟩,⟨⟨Z559,Z4358,Z559,Z559⟩,⟨Z1463,Z5258,Z1463,Z1463⟩,⟨(R u48 Z2259 48),Z6550,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3352,Z7314,Z3352,Z3352⟩⟩,⟨⟨Z737,Z4694,Z737,Z737⟩,⟨(R u96 Z1647 96),Z5558,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2432 112),Z6801,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3533,Z7526,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3861,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1040,Z4928,Z1040,Z1040⟩,⟨Z1905,(R (R Z6033 u70 70) u74 74),Z1905,Z1905⟩,⟨Z2776,(R Z7003 u70 70),Z2776,Z2776⟩⟩,⟨⟨Z354,Z4158,Z354,Z354⟩,⟨Z1250,Z5144,Z1250,Z1250⟩,⟨(R u112 Z2070 112),Z6272,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u125 Z3145 125),(R Z7182 u74 74),(R u125 Z3145 125),(R u125 Z3145 125)⟩⟩,⟨⟨(R Z613 u74 74),Z4438,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u32 Z1530 32),Z5285,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R Z2317 u41 41),(R Z6718 u70 70),(R Z2317 u41 41),(R Z2317 u41 41)⟩,⟨Z3417,Z7362,Z3417,Z3417⟩⟩,⟨⟨Z777,Z4745,Z777,Z777⟩,⟨(R Z1734 u33 33),Z5701,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u48 Z2471 48),Z6850,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3620,Z7599,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z174,Z3883,Z174,Z174⟩,⟨Z1114,Z5007,Z1114,Z1114⟩,⟨Z1953,(R Z6078 u70 70),Z1953,Z1953⟩,⟨(R u55 (R (R Z2813 u51 51) u53 53) 55),Z7054,(R u55 (R (R Z2813 u51 51) u53 53) 55),(R u55 (R (R Z2813 u51 51) u53 53) 55)⟩⟩,⟨⟨(R Z405 u70 70),Z4222,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R u122 Z1351 122),Z5197,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R (R Z2157 u41 41) u58 58),Z6362,(R (R Z2157 u41 41) u58 58),(R (R Z2157 u41 41) u58 58)⟩,⟨(R u125 Z3193 125),(R (R Z7216 u74 74) u89 89),(R u125 Z3193 125),(R u125 Z3193 125)⟩⟩,⟨⟨Z648,Z4530,Z648,Z648⟩,⟨Z1572,Z5369,Z1572,Z1572⟩,⟨(R u48 Z2359 48),Z6742,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3456,Z7415,Z3456,Z3456⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4778,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1798,Z5748,Z1798,Z1798⟩,⟨(R u113 Z2511 113),(R (R Z6901 u70 70) u74 74),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3663,Z7735,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z260,Z4026,Z260,Z260⟩,⟨(R u55 (R u21 Z1164 21) 55),Z5064,(R u55 (R u21 Z1164 21) 55),(R u55 (R u21 Z1164 21) 55)⟩,⟨Z1990,Z6145,Z1990,Z1990⟩,⟨(R u122 Z2988 122),Z7085,(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z512,Z4294,Z512,Z512⟩,⟨(R u32 Z1424 32),Z5225,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u123 Z2225 123),Z6419,(R u123 Z2225 123),(R u123 Z2225 123)⟩,⟨Z3319,(R Z7260 u74 74),Z3319,Z3319⟩⟩,⟨⟨Z677,Z4606,Z677,Z677⟩,⟨(R u96 Z1605 96),Z5453,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2399,Z6771,Z2399,Z2399⟩,⟨Z3501,Z7463,Z3501,Z3501⟩⟩,⟨⟨Z980,Z4819,Z980,Z980⟩,⟨Z1840,Z5849,Z1840,Z1840⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6924 u70 70),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3825,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1021,Z4915,Z1021,Z1021⟩,⟨Z1867,(R Z5987 u89 89),Z1867,Z1867⟩,⟨Z2748,(R Z6965 u70 70),Z2748,Z2748⟩⟩,⟨⟨Z335,Z4110,Z335,Z335⟩,⟨(R u32 Z1219 32),Z5113,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2039 48),Z6234,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3052,Z7137,Z3052,Z3052⟩⟩,⟨⟨Z563,Z4378,Z563,Z563⟩,⟨(R u21 Z1474 21),Z5262,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u112 Z2273 112),Z6572,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3378,Z7323,Z3378,Z3378⟩⟩,⟨⟨Z745,Z4714,Z745,Z745⟩,⟨(R u96 Z1651 96),Z5603,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2436 112),Z6810,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3566,Z7541,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3866,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z4932,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1922 u97 97),(R Z6038 u70 70),(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R Z2783 u114 114),(R Z7022 u70 70),(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨Z365,Z4174,Z365,Z365⟩,⟨(R u57 Z1267 57),Z5152,(R u57 Z1267 57),(R u57 Z1267 57)⟩,⟨(R u112 Z2076 112),Z6298,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u125 (R Z3153 u121 121) 125),(R Z7192 u74 74),(R u125 (R Z3153 u121 121) 125),(R u125 (R Z3153 u121 121) 125)⟩⟩,⟨⟨Z618,Z4454,Z618,Z618⟩,⟨(R u32 Z1534 32),Z5303,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u105 Z2332 105),(R Z6723 u70 70),(R u105 Z2332 105),(R u105 Z2332 105)⟩,⟨Z3432,Z7372,Z3432,Z3432⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4754,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1749,Z5713,Z1749,Z1749⟩,⟨(R u112 Z2475 112),Z6869,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3639,Z7618,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z187,Z3974,Z187,Z187⟩,⟨(R (R Z1142 u70 70) u85 85),Z5019,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨Z1962,(R Z6084 u70 70),Z1962,Z1962⟩,⟨(R u55 Z2844 55),Z7059,(R u55 Z2844 55),(R u55 Z2844 55)⟩⟩,⟨⟨Z470,Z4242,Z470,Z470⟩,⟨Z1374,Z5209,Z1374,Z1374⟩,⟨(R u122 (R u105 Z2165 105) 122),Z6380,(R u122 (R u105 Z2165 105) 122),(R u122 (R u105 Z2165 105) 122)⟩,⟨(R u125 (R u123 Z3250 123) 125),(R Z7221 u74 74),(R u125 (R u123 Z3250 123) 125),(R u125 (R u123 Z3250 123) 125)⟩⟩,⟨⟨Z653,Z4546,Z653,Z653⟩,⟨(R u32 Z1576 32),Z5389,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2363 48),(R Z6750 u74 74),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3463,(R Z7435 u89 89),Z3463,Z3463⟩⟩,⟨⟨(R Z931 u114 114),Z4783,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨(R Z1813 u97 97),Z5759,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u123 (R u113 Z2603 113) 123),(R (R (R Z6906 u70 70) u74 74) u89 89),(R u123 (R u113 Z2603 113) 123),(R u123 (R u113 Z2603 113) 123)⟩,⟨Z3670,Z7770,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z265,Z4042,Z265,Z265⟩,⟨Z1191,Z5068,Z1191,Z1191⟩,⟨Z1999,(R Z6170 u74 74),Z1999,Z1999⟩,⟨(R u122 (R Z2995 u121 121) 122),Z7090,(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩⟩,⟨⟨Z531,Z4310,Z531,Z531⟩,⟨(R u32 Z1431 32),Z5231,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u105 Z2230 105),Z6428,(R u105 Z2230 105),(R u105 Z2230 105)⟩,⟨Z3323,Z7293,Z3323,Z3323⟩⟩,⟨⟨Z692,Z4626,Z692,Z692⟩,⟨(R u32 Z1628 32),Z5464,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2404 48),(R Z6782 u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3509,Z7492,Z3509,Z3509⟩⟩,⟨⟨Z988,Z4855,Z988,Z988⟩,⟨Z1846,Z5871,Z1846,Z1846⟩,⟨Z2660,(R (R Z6935 u70 70) u89 89),Z2660,Z2660⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3830,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1028,Z4919,Z1028,Z1028⟩,⟨Z1871,Z5996,Z1871,Z1871⟩,⟨(R (R Z2755 u50 50) u53 53),(R (R Z6984 u70 70) u89 89),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z346,Z4126,Z346,Z346⟩,⟨(R u96 Z1235 96),Z5132,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2047 48),Z6253,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u123 (R u122 Z3080 122) 123),Z7147,(R u123 (R u122 Z3080 122) 123),(R u123 (R u122 Z3080 122) 123)⟩⟩,⟨⟨Z568,Z4398,Z568,Z568⟩,⟨(R u125 Z1502 125),Z5266,(R u125 Z1502 125),(R u125 Z1502 125)⟩,⟨(R u112 Z2280 112),Z6608,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3388,(R Z7343 u89 89),Z3388,Z3388⟩⟩,⟨⟨Z749,Z4733,Z749,Z749⟩,⟨(R u96 Z1655 96),Z5658,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2458 48),(R Z6830 u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3594,(R Z7580 u89 89),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z159,Z3875,Z159,Z159⟩,⟨(R u21 Z1098 21),Z4946,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1929,(R Z6045 u70 70),Z1929,Z1929⟩,⟨(R u55 Z2796 55),(R Z7040 u74 74),(R u55 Z2796 55),(R u55 Z2796 55)⟩⟩,⟨⟨Z385,Z4190,Z385,Z385⟩,⟨Z1312,Z5173,Z1312,Z1312⟩,⟨(R (R u105 (R Z2130 u97 97) 105) u121 121),Z6309,(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R u105 (R Z2130 u97 97) 105) u121 121)⟩,⟨Z3158,(R Z7197 u74 74),Z3158,Z3158⟩⟩,⟨⟨Z634,Z4478,Z634,Z634⟩,⟨(R u96 Z1548 96),Z5308,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u125 (R u105 Z2338 105) 125),Z6732,(R u125 (R u105 Z2338 105) 125),(R u125 (R u105 Z2338 105) 125)⟩,⟨Z3437,Z7401,Z3437,Z3437⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4763,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z5733,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2479 112),(R Z6887 u70 70),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3645,(R Z7692 u89 89),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3990,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R (R Z1146 u70 70) u85 85),Z5053,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R Z1974 u70 70),Z6114,(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨(R Z2887 u119 119),Z7068,(R Z2887 u119 119),(R Z2887 u119 119)⟩⟩,⟨⟨Z475,Z4258,Z475,Z475⟩,⟨(R u123 Z1404 123),Z5214,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨Z2198,(R Z6407 u89 89),Z2198,Z2198⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7240 u74 74) u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z659,Z4574,Z659,Z659⟩,⟨(R u32 Z1580 32),Z5402,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2377 112),(R Z6755 u74 74),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3488,Z7444,Z3488,Z3488⟩⟩,⟨⟨Z936,Z4800,Z936,Z936⟩,⟨Z1818,Z5784,Z1818,Z1818⟩,⟨(R u123 (R u113 Z2616 113) 123),(R (R Z6911 u70 70) u74 74),(R u123 (R u113 Z2616 113) 123),(R u123 (R u113 Z2616 113) 123)⟩,Z3710⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4062,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R (R Z1198 u85 85) u119 119),Z5072,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z2016,(R (R Z6189 u74 74) u89 89),Z2016,Z2016⟩,⟨(R u123 Z3030 123),Z7099,(R u123 Z3030 123),(R u123 Z3030 123)⟩⟩,⟨⟨Z539,Z4326,Z539,Z539⟩,⟨(R u96 Z1445 96),Z5236,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2242,(R Z6510 u89 89),Z2242,Z2242⟩,⟨Z3328,Z7299,Z3328,Z3328⟩⟩,⟨⟨(R (R Z718 u70 70) u74 74),Z4642,(R (R Z718 u70 70) u74 74),(R (R Z718 u70 70) u74 74)⟩,⟨(R u32 Z1636 32),Z5480,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2408 48),Z6787,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3515,(R Z7512 u89 89),Z3515,Z3515⟩⟩,⟨⟨Z992,Z4876,Z992,Z992⟩,⟨Z1851,Z5919,Z1851,Z1851⟩,⟨Z2672,(R Z6940 u70 70),Z2672,Z2672⟩,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3816,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1010,Z4907,Z1010,Z1010⟩,⟨Z1857,(R Z5962 u74 74),Z1857,Z1857⟩,⟨(R Z2677 u114 114),(R Z6951 u70 70),(R Z2677 u114 114),(R Z2677 u114 114)⟩⟩,⟨⟨Z320,Z4082,Z320,Z320⟩,⟨(R u32 Z1206 32),Z5091,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z2026 u119 119),(R Z6195 u74 74),(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R u123 Z3042 123),(R Z7120 u89 89),(R u123 Z3042 123),(R u123 Z3042 123)⟩⟩,⟨⟨Z548,Z4346,Z548,Z548⟩,⟨(R u96 Z1456 96),Z5250,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2253 48),Z6538,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3339,Z7310,Z3339,Z3339⟩⟩,⟨⟨Z724,Z4682,Z724,Z724⟩,⟨(R u96 Z1644 96),Z5537,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2429 112),Z6797,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3524,Z7522,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3858,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1037,Z4924,Z1037,Z1037⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6012,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2769,(R Z6995 u70 70),Z2769,Z2769⟩⟩,⟨⟨Z351,Z4146,Z351,Z351⟩,⟨(R u96 Z1244 96),Z5141,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2064 112),Z6263,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u125 Z3134 125),(R Z7178 u74 74),(R u125 Z3134 125),(R u125 Z3134 125)⟩⟩,⟨⟨Z590,Z4418,Z590,Z590⟩,⟨(R u32 Z1521 32),Z5277,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2295,(R (R Z6714 u70 70) u74 74),Z2295,Z2295⟩,⟨Z3397,Z7353,Z3397,Z3397⟩⟩,⟨⟨Z773,Z4738,Z773,Z773⟩,⟨Z1723,Z5681,Z1723,Z1723⟩,⟨(R u48 Z2466 48),Z6840,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3617,Z7591,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3880,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R u21 Z1103 21),Z4994,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z1943,(R Z6062 u70 70),Z1943,Z1943⟩,⟨(R u55 (R (R Z2810 u51 51) u53 53) 55),(R Z7047 u74 74),(R u55 (R (R Z2810 u51 51) u53 53) 55),(R u55 (R (R Z2810 u51 51) u53 53) 55)⟩⟩,⟨⟨(R Z401 u70 70),Z4210,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R Z1329 u58 58),Z5189,(R Z1329 u58 58),(R Z1329 u58 58)⟩,⟨Z2136,Z6326,Z2136,Z2136⟩,⟨(R u125 (R u122 Z3189 122) 125),(R Z7207 u74 74),(R u125 (R u122 Z3189 122) 125),(R u125 (R u122 Z3189 122) 125)⟩⟩,⟨⟨Z645,Z4510,Z645,Z645⟩,⟨(R u96 Z1559 96),Z5361,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2350 48),Z6738,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3452,(R Z7412 u89 89),Z3452,Z3452⟩⟩,⟨⟨Z895,Z4773,Z895,Z895⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5745,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2484 112),(R Z6893 u70 70),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3658,(R Z7707 u89 89),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),Z4010,(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨(R u55 (R u21 Z1161 21) 55),Z5061,(R u55 (R u21 Z1161 21) 55),(R u55 (R u21 Z1161 21) 55)⟩,⟨(R u55 Z1983 55),Z6131,(R u55 Z1983 55),(R u55 Z1983 55)⟩,⟨(R (R (R (R u57 (R Z2916 u41 41) 57) u58 58) u59 59) u61 61),Z7076,(R (R (R (R u57 (R Z2916 u41 41) 57) u58 58) u59 59) u61 61),(R (R (R (R u57 (R Z2916 u41 41) 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨(R Z481 u9 9),Z4278,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R u32 Z1418 32),Z5221,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u123 (R u105 Z2218 105) 123),Z6414,(R u123 (R u105 Z2218 105) 123),(R u123 (R u105 Z2218 105) 123)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7252 u74 74),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z669,Z4594,Z669,Z669⟩,⟨(R u96 Z1602 96),Z5417,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2388 112),Z6766,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3496,Z7455,Z3496,Z3496⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4808,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1828,Z5815,Z1828,Z1828⟩,⟨Z2647,(R (R Z6921 u70 70) u89 89),Z2647,Z2647⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3821,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z1017,Z4911,Z1017,Z1017⟩,⟨Z1863,Z5977,Z1863,Z1863⟩,⟨(R u113 Z2713 113),(R Z6961 u70 70),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z329,Z4098,Z329,Z329⟩,⟨(R u32 Z1215 32),Z5104,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2030,(R Z6210 u74 74),Z2030,Z2030⟩,⟨(R u123 (R Z3047 u121 121) 123),Z7129,(R u123 (R Z3047 u121 121) 123),(R u123 (R Z3047 u121 121) 123)⟩⟩,⟨⟨Z560,Z4362,Z560,Z560⟩,⟨Z1466,Z5259,Z1466,Z1466⟩,⟨(R u48 Z2260 48),Z6552,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3357,Z7315,Z3357,Z3357⟩⟩,⟨⟨Z738,Z4698,Z738,Z738⟩,⟨(R u96 Z1648 96),Z5559,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2433 112),(R Z6807 u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3559,Z7531,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3862,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1041,Z4929,Z1041,Z1041⟩,⟨Z1911,(R (R Z6034 u70 70) u74 74),Z1911,Z1911⟩,⟨Z2780,(R Z7004 u70 70),Z2780,Z2780⟩⟩,⟨⟨Z356,Z4162,Z356,Z356⟩,⟨Z1255,Z5145,Z1255,Z1255⟩,⟨(R u112 Z2071 112),Z6274,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u125 Z3147 125),(R Z7188 u74 74),(R u125 Z3147 125),(R u125 Z3147 125)⟩⟩,⟨⟨(R Z614 u74 74),Z4442,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1531 32),Z5286,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R Z2319 u61 61),(R (R Z6720 u70 70) u89 89),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3418,Z7364,Z3418,Z3418⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4749,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1735 u33 33) u50 50),Z5704,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2472 112),Z6851,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3632,Z7600,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z184,Z3884,Z184,Z184⟩,⟨Z1121,Z5008,Z1121,Z1121⟩,⟨Z1955,(R Z6080 u70 70),Z1955,Z1955⟩,⟨Z2840,Z7055,Z2840,Z2840⟩⟩,⟨⟨(R u65 Z443 65),Z4230,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1354 u74 74) u89 89),Z5202,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R (R Z2159 u41 41) u58 58),Z6369,(R (R Z2159 u41 41) u58 58),(R (R Z2159 u41 41) u58 58)⟩,⟨Z3211,(R Z7217 u74 74),Z3211,Z3211⟩⟩,⟨⟨Z650,Z4534,Z650,Z650⟩,⟨(R u32 Z1573 32),Z5373,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2360 48),Z6743,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3458,Z7417,Z3458,Z3458⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4779,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1799,Z5749,Z1799,Z1799⟩,⟨(R u113 Z2514 113),(R (R Z6902 u70 70) u74 74),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3665,Z7736,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z261,Z4030,Z261,Z261⟩,⟨(R u55 Z1167 55),Z5065,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u55 Z1993 55),Z6147,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨(R u122 Z2991 122),Z7086,(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z518,Z4298,Z518,Z518⟩,⟨(R u32 Z1425 32),Z5227,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u105 Z2226 105),Z6420,(R u105 Z2226 105),(R u105 Z2226 105)⟩,⟨Z3320,(R Z7266 u74 74),Z3320,Z3320⟩⟩,⟨⟨Z678,Z4610,Z678,Z678⟩,⟨(R u96 Z1606 96),Z5455,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2401,Z6773,Z2401,Z2401⟩,⟨Z3503,Z7474,Z3503,Z3503⟩⟩,⟨⟨Z984,Z4843,Z984,Z984⟩,⟨Z1843,Z5859,Z1843,Z1843⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6927 u70 70),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3827,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1024,Z4916,Z1024,Z1024⟩,⟨Z1868,Z5990,Z1868,Z1868⟩,⟨Z2749,(R Z6966 u70 70),Z2749,Z2749⟩⟩,⟨⟨Z336,Z4114,Z336,Z336⟩,⟨(R u32 Z1221 32),Z5116,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2041 48),Z6238,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z3075 u58 58) u59 59),Z7139,(R (R Z3075 u58 58) u59 59),(R (R Z3075 u58 58) u59 59)⟩⟩,⟨⟨Z564,Z4382,Z564,Z564⟩,⟨(R u21 Z1477 21),Z5263,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u112 Z2274 112),Z6580,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3380,Z7324,Z3380,Z3380⟩⟩,⟨⟨Z746,Z4718,Z746,Z746⟩,⟨(R u96 Z1652 96),Z5604,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2437 112),Z6812,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3572,Z7552,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z141,Z3868,Z141,Z141⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z4933,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1923 u97 97),(R Z6040 u70 70),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R Z2785 u114 114),(R Z7037 u74 74),(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨Z377,Z4178,Z377,Z377⟩,⟨(R (R Z1275 u9 9) u17 17),Z5160,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2079,(R Z6305 u89 89),Z2079,Z2079⟩,⟨(R u125 (R Z3154 u121 121) 125),(R Z7193 u74 74),(R u125 (R Z3154 u121 121) 125),(R u125 (R Z3154 u121 121) 125)⟩⟩,⟨⟨Z621,Z4458,Z621,Z621⟩,⟨(R u32 Z1535 32),Z5304,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u125 (R u105 Z2333 105) 125),(R Z6725 u70 70),(R u125 (R u105 Z2333 105) 125),(R u125 (R u105 Z2333 105) 125)⟩,⟨Z3433,Z7383,Z3433,Z3433⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4756,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1759 u97 97) u114 114),Z5720,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u112 Z2476 112),(R (R Z6884 u70 70) u74 74),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3641,(R Z7688 u89 89),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3978,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R Z1143 u85 85),Z5020,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1971,(R Z6102 u74 74),Z1971,Z1971⟩,⟨Z2866,Z7060,Z2866,Z2866⟩⟩,⟨⟨Z471,Z4246,Z471,Z471⟩,⟨(R Z1383 u59 59),Z5211,(R Z1383 u59 59),(R Z1383 u59 59)⟩,⟨(R u122 (R u105 Z2168 105) 122),Z6381,(R u122 (R u105 Z2168 105) 122),(R u122 (R u105 Z2168 105) 122)⟩,⟨Z3264,(R Z7222 u74 74),Z3264,Z3264⟩⟩,⟨⟨Z654,Z4554,Z654,Z654⟩,⟨(R u32 Z1577 32),Z5390,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2364 48),(R Z6751 u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3464,(R Z7436 u89 89),Z3464,Z3464⟩⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z4785,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨(R Z1814 u97 97),Z5760,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u113 Z2604 113),(R (R Z6907 u70 70) u74 74),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3677,Z7771,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z267,Z4050,Z267,Z267⟩,⟨(R Z1195 u85 85),Z5069,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2007,(R Z6174 u74 74),Z2007,Z2007⟩,⟨(R u122 (R (R Z2996 u114 114) u121 121) 122),(R Z7096 u89 89),(R u122 (R (R Z2996 u114 114) u121 121) 122),(R u122 (R (R Z2996 u114 114) u121 121) 122)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4314,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1432 32),Z5232,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u123 (R u105 Z2231 105) 123),Z6432,(R u123 (R u105 Z2231 105) 123),(R u123 (R u105 Z2231 105) 123)⟩,⟨Z3325,Z7294,Z3325,Z3325⟩⟩,⟨⟨Z694,Z4630,Z694,Z694⟩,⟨(R u32 Z1629 32),Z5471,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2405 48),Z6783,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3510,Z7493,Z3510,Z3510⟩⟩,⟨⟨Z989,Z4860,Z989,Z989⟩,⟨Z1847,Z5875,Z1847,Z1847⟩,⟨Z2661,(R Z6936 u70 70),Z2661,Z2661⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3831,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1029,Z4920,Z1029,Z1029⟩,⟨Z1873,Z5998,Z1873,Z1873⟩,⟨(R (R Z2756 u50 50) u53 53),(R (R Z6986 u70 70) u89 89),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z347,Z4130,Z347,Z347⟩,⟨(R u96 Z1236 96),Z5133,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2048 48),Z6254,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u123 (R u122 Z3081 122) 123),Z7158,(R u123 (R u122 Z3081 122) 123),(R u123 (R u122 Z3081 122) 123)⟩⟩,⟨⟨Z569,Z4402,Z569,Z569⟩,⟨(R u125 Z1508 125),Z5267,(R u125 Z1508 125),(R u125 Z1508 125)⟩,⟨(R u112 Z2281 112),Z6610,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3392,(R Z7344 u89 89),Z3392,Z3392⟩⟩,⟨⟨Z761,Z4734,Z761,Z761⟩,⟨(R u96 Z1656 96),Z5659,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2460 48),(R Z6831 u89 89),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3613,(R Z7582 u89 89),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z160,Z3876,Z160,Z160⟩,⟨(R u21 Z1099 21),Z4950,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1930,(R Z6046 u70 70),Z1930,Z1930⟩,⟨(R u55 Z2797 55),(R (R Z7042 u74 74) u89 89),(R u55 Z2797 55),(R u55 Z2797 55)⟩⟩,⟨⟨Z386,Z4194,Z386,Z386⟩,⟨Z1313,Z5183,Z1313,Z1313⟩,⟨(R u105 (R Z2131 u97 97) 105),Z6310,(R u105 (R Z2131 u97 97) 105),(R u105 (R Z2131 u97 97) 105)⟩,⟨(R (R Z3179 u58 58) u61 61),(R Z7202 u74 74),(R (R Z3179 u58 58) u61 61),(R (R Z3179 u58 58) u61 61)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4482,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1549 96),Z5309,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u105 Z2339 105),Z6733,(R u105 Z2339 105),(R u105 Z2339 105)⟩,⟨Z3439,Z7402,Z3439,Z3439⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4767,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1765,Z5734,Z1765,Z1765⟩,⟨(R u112 Z2480 112),(R Z6888 u70 70),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3647,(R Z7697 u89 89),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3994,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R Z1147 u70 70),Z5057,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R Z1975 u70 70),Z6118,(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨(R Z2888 u119 119),(R Z7071 u89 89),(R Z2888 u119 119),(R Z2888 u119 119)⟩⟩,⟨⟨Z476,Z4262,Z476,Z476⟩,⟨(R u123 Z1406 123),Z5216,(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨Z2207,Z6409,Z2207,Z2207⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7242 u74 74) u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z660,Z4578,Z660,Z660⟩,⟨(R u32 Z1582 32),Z5406,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2378 112),(R Z6756 u74 74),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3489,Z7445,Z3489,Z3489⟩⟩,⟨⟨Z941,Z4802,Z941,Z941⟩,⟨Z1819,Z5785,Z1819,Z1819⟩,⟨(R u113 Z2617 113),(R (R Z6912 u70 70) u74 74),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3715⟩⟩,⟨⟨⟨Z300,Z4066,Z300,Z300⟩,⟨(R Z1199 u119 119),Z5074,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2018,(R (R Z6190 u74 74) u89 89),Z2018,Z2018⟩,⟨(R u123 Z3031 123),Z7101,(R u123 Z3031 123),(R u123 Z3031 123)⟩⟩,⟨⟨Z541,Z4330,Z541,Z541⟩,⟨(R u96 Z1446 96),Z5242,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2243 48),(R Z6513 u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3331,Z7301,Z3331,Z3331⟩⟩,⟨⟨(R (R Z719 u70 70) u74 74),Z4646,(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,⟨(R u32 Z1637 32),Z5484,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2409 48),Z6788,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3517,(R Z7513 u89 89),Z3517,Z3517⟩⟩,⟨⟨Z993,Z4888,Z993,Z993⟩,⟨Z1852,(R Z5954 u70 70),Z1852,Z1852⟩,⟨Z2673,(R Z6941 u70 70),Z2673,Z2673⟩,Z3799⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30593 ok30593)
