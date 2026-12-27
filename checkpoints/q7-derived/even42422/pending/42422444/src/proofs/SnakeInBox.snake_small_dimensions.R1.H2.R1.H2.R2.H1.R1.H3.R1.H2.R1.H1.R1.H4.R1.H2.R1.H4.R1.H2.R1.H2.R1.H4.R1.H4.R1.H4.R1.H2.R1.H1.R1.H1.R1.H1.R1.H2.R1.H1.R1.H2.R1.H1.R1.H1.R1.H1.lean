import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s32601 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 981871586225709086) (lf 548875) (lf 548875)) (node (lf 11745419407) (lf 111060204470286) (lf 11745419407) (lf 11745419407)) (node (lf 1712209) (lf 9002920942854914785348) (lf 1712209) (lf 1712209)) (lf 1684415537923153974)) (node (node (lf 774704907479523460) (lf 9371657637358869921808) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12416524441) (lf 137448483930126) (lf 12416524441) (lf 12416524441)) (lf 103367511432038939215151174) (lf 140204511772894)) (node (node (lf 14496768136) (lf 8559982879317617229832) (lf 14496768136) (lf 14496768136)) (node (lf 680003) (lf 2015350) (lf 680003) (lf 680003)) (lf 6241869853) (lf 3506477)) (node (node (lf 161631833538599) (lf 90169349013516) (lf 161631833538599) (lf 161631833538599)) (node (lf 128106595131529) (lf 9002902910864219226148) (lf 128106595131529) (lf 128106595131529)) (lf 1908841) (lf 3260771))) (node (node (node (lf 9597689991) (lf 1144008871808360492) (lf 9597689991) (lf 9597689991)) (node (lf 16174686353) (lf 7231862345302922264590) (lf 16174686353) (lf 16174686353)) (node (lf 14027399313) (lf 9224471022924181962820) (lf 14027399313) (lf 14027399313)) (lf 9372058511608756486326)) (node (node (lf 9961593097067841052682) (lf 7895963155152276619294) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 1126004373065261210) (lf 108862657576996) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 8120901719) (lf 3350935)) (node (node (lf 102815008776339) (lf 9002758780282980319240) (lf 102815008776339) (lf 102815008776339)) (node (lf 117111747289221) (lf 91269800181786) (lf 117111747289221) (lf 117111747289221)) (lf 1826911) (lf 3440961)) (node (node (lf 57727112241189) (lf 9224065668171392303116) (lf 57727112241189) (lf 57727112241189)) (node (lf 58829979607051) (lf 9224416962136467374116) (lf 58829979607051) (lf 58829979607051)) (lf 9150666052579047833768) (lf 3342709))) (node (node (node (lf 110512261111941) (lf 1135007169977540662) (lf 110512261111941) (lf 110512261111941)) (node (lf 134152768102564) (lf 7305793436785970806798) (lf 134152768102564) (lf 134152768102564)) (node (lf 8043744303020015894674) (lf 9076897071433748742214) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 69827377979483)) (node (node (lf 9346855575561) (lf 5682227753418909384712) (lf 9346855575561) (lf 9346855575561)) (node (lf 12684992669) (lf 137450094542886) (lf 12684992669) (lf 12684992669)) (lf 9150562459341049888920) (lf 3211543)) (node (node (lf 1302559) (lf 111059801817096) (lf 1302559) (lf 1302559)) (node (lf 127008023060679) (lf 111061009776666) (lf 127008023060679) (lf 127008023060679)) (lf 17114587295) (lf 3490121)) (node (node (lf 101716168319113) (lf 7748515293456293724172) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912724082885) (lf 108862791794726) (lf 114912724082885) (lf 114912724082885)) (lf 132506789224625) (lf 3506557))) (node (node (node (lf 1155085) (lf 1144027563506122819) (lf 1155085) (lf 1155085)) (node (lf 135252682408119) (lf 8560199055398266290190) (lf 135252682408119) (lf 135252682408119)) (node (lf 134704470319301) (lf 9224480033421971603530) (lf 134704470319301) (lf 134704470319301)) (lf 1144052310303523002)) (node (node (lf 936845489248239752) (lf 9224011622776840503304) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 17114325167) (lf 115462277578826) (lf 17114325167) (lf 17114325167)) (lf 122610245066907) (lf 3490079)) (node (node (lf 160532187676709) (lf 9224470989938833129480) (lf 160532187676709) (lf 160532187676709)) (node (lf 57729259970569) (lf 8560036937906308562980) (lf 57729259970569) (lf 57729259970569)) (lf 1990851) (lf 3539285)) (node (node (lf 1351112876781576204) (lf 8560235083095773691916) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 6375989319) (lf 9224416963235979001894) (lf 6375989319) (lf 6375989319)) (lf 1675407239156768820) (lf 900803493190197272)))) (node (node (node (node (lf 1597573) (lf 1144001175226966046) (lf 1597573) (lf 1597573)) (node (lf 3288703017) (lf 134149948997646) (lf 3288703017) (lf 3288703017)) (node (lf 5436448785) (lf 115461874925636) (lf 5436448785) (lf 5436448785)) (lf 140204444672215)) (node (node (lf 918828892453707908) (lf 6198817661073102192664) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1531963) (lf 90170288537626) (lf 1531963) (lf 1531963)) (lf 122609976631495) (lf 140204243140798)) (node (node (lf 32437673631771) (lf 7231862342004387381256) (lf 32437673631771) (lf 32437673631771)) (node (lf 1728707) (lf 137455463252086) (lf 1728707) (lf 1728707)) (lf 8389369933) (lf 3277107)) (node (node (lf 100617059360903) (lf 111060070252556) (lf 100617059360903) (lf 100617059360903)) (node (lf 8560262142083443769480) (lf 8560199067492894195748) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 66527500509225) (lf 3211625))) (node (node (node (lf 13355835527) (lf 963865983540813870) (lf 13355835527) (lf 13355835527)) (node (lf 20535754804) (lf 8560027918612425900046) (lf 20535754804) (lf 20535754804)) (node (lf 12470404365078758056002) (lf 111063962566726) (lf 12470404365078758056002) (lf 12470404365078758056002)) (lf 13872496543863466033208)) (node (node (lf 113809185431687) (lf 8855256897381701435422) (lf 113809185431687) (lf 113809185431687)) (node (lf 4094124061) (lf 1343524) (lf 4094124061) (lf 4094124061)) (lf 5973286937) (lf 3178761)) (node (node (lf 837756402579759250) (lf 8560172030501967134728) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 7822338331541218279556) (lf 7453367395972985421850) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 6376087583) (lf 3178821)) (node (node (lf 57727112224777) (lf 7748371178268217606156) (lf 57727112224777) (lf 57727112224777)) (node (lf 99740291233316286277107722) (lf 9076897052742051069988) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 8255266891) (lf 3309943))) (node (node (node (lf 7379382255801213173892) (lf 1116994970222878778) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 466999) (lf 107761669537806) (lf 466999) (lf 466999)) (node (lf 1744981) (lf 115462277578826) (lf 1744981) (lf 1744981)) (lf 67627146502203)) (node (node (lf 10035389090457605750796) (lf 9224002615577585745928) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 4228341815) (lf 127556503011396) (lf 4228341815) (lf 4228341815)) (lf 67626072694859) (lf 3375385)) (node (node (lf 10551960982613777399822) (lf 8560235080896750436360) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 127007486173319) (lf 9076743924857162055706) (lf 127007486173319) (lf 127007486173319)) (lf 1827025) (lf 3244363)) (node (node (lf 8560118009301034123428) (lf 9224254819355742208012) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 121509793849485) (lf 7748542329347709157414) (lf 121509793849485) (lf 121509793849485)) (lf 132506722107568) (lf 810727102260609040))) (node (node (node (lf 9887797112474236461066) (lf 1117010363385823299) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 3825655861) (lf 9224281842053018107918) (lf 3825655861) (lf 3825655861)) (node (lf 1098999269854716114) (lf 9224416987425234813010) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 139105067245789)) (node (node (lf 5838725145) (lf 108860778528776) (lf 5838725145) (lf 5838725145)) (node (lf 1441185969646010416) (lf 135253487173706) (lf 1441185969646010416) (lf 1441185969646010416)) (lf 120410684874907) (lf 3309861)) (node (node (lf 99517413499013) (lf 6051171644292049518604) (lf 99517413499013) (lf 99517413499013)) (node (lf 114912455614661) (lf 9224119724561060380708) (lf 114912455614661) (lf 114912455614661)) (lf 15638241445) (lf 3440987)) (node (node (lf 11611185293) (lf 127552744914956) (lf 11611185293) (lf 11611185293)) (node (lf 114912858300559) (lf 9076897053841562697766) (lf 114912858300559) (lf 114912858300559)) (lf 139104664461525) (lf 837755297094647836)))) (node (node (node (node (lf 106662426886276) (lf 918826688061136936) (lf 106662426886276) (lf 106662426886276)) (node (lf 11879702697) (lf 6125012664882062114830) (lf 11879702697) (lf 11879702697)) (node (lf 14027448525) (lf 127556503011396) (lf 14027448525) (lf 14027448525)) (lf 140204310323415)) (node (node (lf 43431850270731) (lf 6420223625954293252120) (lf 43431850270731) (lf 43431850270731)) (node (lf 8254906427) (lf 115459056353306) (lf 8254906427) (lf 8254906427)) (lf 999917878962176198) (lf 3219847)) (node (node (lf 50031738707979) (lf 90169080578056) (lf 50031738707979) (lf 50031738707979)) (node (lf 1459208065542299714) (lf 7453223280784909303834) (lf 1459208065542299714) (lf 1459208065542299714)) (lf 16980353243) (lf 3359035)) (node (node (lf 1035927981531660455) (lf 134149814779916) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 58829174317131) (lf 9224281854147646013476) (lf 58829174317131) (lf 58829174317131)) (lf 136904835899561) (lf 3260783))) (node (node (node (lf 22541666230281) (lf 819754092724666420) (lf 22541666230281) (lf 22541666230281)) (node (lf 3825639461) (lf 9224110705267177717774) (lf 3825639461) (lf 3825639461)) (node (lf 120410953392339) (lf 8560235114981610897478) (lf 120410953392339) (lf 120410953392339)) (lf 136905775456473)) (node (node (lf 96217938911367) (lf 7896026211044618059816) (lf 96217938911367) (lf 96217938911367)) (node (lf 8389107741) (lf 107763280150566) (lf 8389107741) (lf 8389107741)) (lf 16711885015) (lf 3178765)) (node (node (lf 981886983952621714) (lf 9224254817156718952456) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1630279) (lf 9002893898167406329882) (lf 1630279) (lf 1630279)) (lf 14967070927) (lf 3342661)) (node (node (lf 92919941079177) (lf 9224110704167666089996) (lf 92919941079177) (lf 92919941079177)) (node (lf 113263389532354) (lf 7748515307749944885286) (lf 113263389532354) (lf 113263389532354)) (lf 8523702351) (lf 3449251))) (node (node (node (lf 7379454317793767399556) (lf 1144024264971190339) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 450599) (lf 7453376396575170412558) (lf 450599) (lf 450599)) (node (lf 64327672045651) (lf 9003056054142271029322) (lf 64327672045651) (lf 64327672045651)) (lf 13946306040904549089338)) (node (node (lf 114908697059469) (lf 7231763262812585050120) (lf 114908697059469) (lf 114908697059469)) (node (lf 12819325111) (lf 137452107808836) (lf 12819325111) (lf 12819325111)) (lf 104576584825608357357895706) (lf 3522841)) (node (node (lf 122058542669978) (lf 9224317867551502254088) (lf 122058542669978) (lf 122058542669978)) (node (lf 8486430125394151096454) (lf 137449289236506) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 122060556402896) (lf 3162451)) (node (node (lf 8560118009301034107016) (lf 108861046964236) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 990906280989769868) (lf 9076707902657212792870) (lf 990906280989769868) (lf 990906280989769868)) (lf 16846348531) (lf 954842291477438480))) (node (node (node (lf 95117487743109) (lf 1135039055815114819) (lf 95117487743109) (lf 95117487743109)) (node (lf 8120639541) (lf 9076743918260092289038) (lf 8120639541) (lf 8120639541)) (node (lf 1761367) (lf 134155988795496) (lf 1761367) (lf 1761367)) (lf 139104999932092)) (node (node (lf 152837887868952) (lf 1114120) (lf 152837887868952) (lf 152837887868952)) (node (lf 1548473) (lf 134154512400466) (lf 1548473) (lf 1548473)) (lf 8191345281055680184474) (lf 3227943)) (node (node (lf 1026919682631073957) (lf 7453124193896525578252) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 128107132035271) (lf 8560172045895129923620) (lf 128107132035271) (lf 128107132035271)) (lf 1099005867796758692) (lf 3375457)) (node (node (lf 3288719375) (lf 135249326424076) (lf 3288719375) (lf 3288719375)) (node (lf 122609439694991) (lf 8560181070686570725444) (lf 122609439694991) (lf 122609439694991)) (lf 9150688575524852891828) (lf 756691603313459230)))) (node (node (node (node (lf 11074117765) (lf 1116985074618228776) (lf 11074117765) (lf 11074117765)) (node (lf 11879686289) (lf 84671925010446) (lf 11879686289) (lf 11879686289)) (node (lf 14027432137) (lf 134153572876356) (lf 14027432137) (lf 14027432137)) (lf 9372063017957968363702)) (node (node (lf 25840603750411) (lf 7600842268271616311320) (lf 25840603750411) (lf 25840603750411)) (node (lf 16845873339) (lf 135250265948186) (lf 16845873339) (lf 16845873339)) (lf 1108007568553951430) (lf 3285391)) (node (node (lf 10404369013426501148682) (lf 7231871349203642138632) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 112713432342661) (lf 9076536759274302636058) (lf 112713432342661) (lf 112713432342661)) (lf 14832803997) (lf 3522875)) (node (node (lf 1384489) (lf 6125012663782550487052) (lf 1384489) (lf 1384489)) (node (lf 58829040082955) (lf 9224317882944665042980) (lf 58829040082955) (lf 58829040082955)) (lf 9150666052579048063176) (lf 3441009))) (node (node (node (lf 1188972293469110281) (lf 927841584031490102) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 134702591025317) (lf 91268994875406) (lf 134702591025317) (lf 134702591025317)) (node (lf 120410953375891) (lf 9003056051943247773766) (lf 120410953375891) (lf 120410953375891)) (lf 1121531563521802424)) (node (node (lf 927828394321764486) (lf 8043744286519220420662) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 16980091067) (lf 127554489745446) (lf 16980091067) (lf 16980091067)) (lf 14564368537) (lf 3244303)) (node (node (lf 103914386186381) (lf 9002902895471056437256) (lf 103914386186381) (lf 103914386186381)) (node (lf 1468220762757849154) (lf 7748524308352129875994) (lf 1468220762757849154) (lf 1468220762757849154)) (lf 17114587351) (lf 3260743)) (node (node (lf 101716168335497) (lf 9076545758776975998988) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535388921925) (lf 9224254833649393369126) (lf 44535388921925) (lf 44535388921925)) (lf 1974385) (lf 3277179))) (node (node (node (lf 1812062219) (lf 963883575726948419) (lf 1812062219) (lf 1812062219)) (node (lf 135802102669479) (lf 9002902898769591320590) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311307530437) (lf 135253487173706) (lf 119311307530437) (lf 119311307530437)) (lf 1144052860663513306)) (node (node (lf 792713258540826760) (lf 8559928836122088685576) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12819292335) (lf 1622086) (lf 12819292335) (lf 12819292335)) (lf 138003542139083) (lf 3391773)) (node (node (lf 29140078370853) (lf 9224416946743304585224) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535120453701) (lf 7231871364596804927524) (lf 44535120453701) (lf 44535120453701)) (lf 1990885) (lf 3293523)) (node (node (lf 1425580) (lf 111060070252556) (lf 1425580) (lf 1425580)) (node (lf 5436465167) (lf 9076743931454231822374) (lf 5436465167) (lf 5436465167)) (lf 2007157) (lf 1134986279256612880))) (node (node (node (lf 95118293049477) (lf 1144052852273938499) (lf 95118293049477) (lf 95118293049477)) (node (lf 16711622839) (lf 9076842997451894620174) (lf 16711622839) (lf 16711622839)) (node (lf 5839151175) (lf 135256305746036) (lf 5839151175) (lf 5839151175)) (lf 8523833439)) (node (node (lf 3825410057) (lf 6051225685288554807304) (lf 3825410057) (lf 3825410057)) (node (lf 1597507) (lf 134155988795496) (lf 1597507) (lf 1597507)) (lf 9224371956382669815962) (lf 3424553)) (node (node (lf 1368103) (lf 9002650696090946486284) (lf 1368103) (lf 1368103)) (node (lf 128107132035269) (lf 7453376408669798318116) (lf 128107132035269) (lf 128107132035269)) (lf 16577781959) (lf 3539297)) (node (node (lf 11879702695) (lf 90169483231246) (lf 11879702695) (lf 11879702695)) (node (lf 936862535504150670) (lf 9224263857341322543172) (lf 936862535504150670) (lf 936862535504150670)) (lf 69827109511255) (lf 900806791725080606))))) (node (node (node (node (node (lf 17314627594) (lf 1080950779504255006) (lf 17314627594) (lf 17314627594)) (node (lf 12819226767) (lf 115458251046926) (lf 12819226767) (lf 12819226767)) (node (lf 5436465225) (lf 9076707919149887209540) (lf 5436465225) (lf 5436465225)) (lf 1684412239320891446)) (node (node (lf 918820095555379332) (lf 6420223621556246741008) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16711622825) (lf 9076897040647423164430) (lf 16711622825) (lf 16711622825)) (lf 119311441748167) (lf 140204511772862)) (node (node (lf 14497022105) (lf 84671522357256) (lf 14497022105) (lf 14497022105)) (node (lf 1614019) (lf 2048122) (lf 1614019) (lf 1614019)) (lf 6241820749) (lf 3522861)) (node (node (lf 100617059377319) (lf 91268860657676) (lf 100617059377319) (lf 100617059377319)) (node (lf 128107668906121) (lf 9076689887159191650340) (lf 128107668906121) (lf 128107668906121)) (lf 66528037642313) (lf 3309923))) (node (node (node (lf 11208302727) (lf 819750794189783086) (lf 11208302727) (lf 11208302727)) (node (lf 8855234388183685070992) (lf 7305649321597894688782) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16174948497) (lf 9224480030123436720196) (lf 16174948497) (lf 16174948497)) (lf 2039929)) (node (node (lf 9961593105863934074890) (lf 6715425577628246376478) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 1548349) (lf 111061680865316) (lf 1548349) (lf 1548349)) (lf 5973385289) (lf 3449251)) (node (node (lf 120407194820755) (lf 9224119709167897591816) (lf 120407194820755) (lf 120407194820755)) (node (lf 125907840311429) (lf 9002758790178584969242) (lf 125907840311429) (lf 125907840311429)) (lf 6376087639) (lf 3506497)) (node (node (lf 31338833174537) (lf 6125057699778824273932) (lf 31338833174537) (lf 31338833174537)) (node (lf 99740291233317385855918146) (lf 134151425392676) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 9150666052578913616040) (lf 3211639))) (node (node (node (lf 110512261177481) (lf 1144014369366499382) (lf 110512261177481) (lf 110512261177481)) (node (lf 134153036538020) (lf 7453367389375915655182) (lf 134153036538020) (lf 134153036538020)) (node (lf 8929188018558074372242) (lf 9224471024023693590598) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 69827377979451)) (node (node (lf 26939175854093) (lf 6051162634893771505672) (lf 26939175854093) (lf 26939175854093)) (node (lf 16980091053) (lf 108864805060676) (lf 16980091053) (lf 16980091053)) (lf 1794139) (lf 3277079)) (node (node (lf 2080595983) (lf 9002920909869565952008) (lf 2080595983) (lf 2080595983)) (node (lf 118210990497927) (lf 8560235090792355086362) (lf 118210990497927) (lf 118210990497927)) (lf 1585318752055656528) (lf 3539273)) (node (node (lf 128104447385737) (lf 8560172032700990390284) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912724082829) (lf 9002902911963730853926) (lf 114912724082829) (lf 114912724082829)) (lf 16175136976) (lf 3383707))) (node (node (node (lf 24740957921293) (lf 1080980466318344259) (lf 24740957921293) (lf 24740957921293)) (node (lf 135252279746726) (lf 111060204470286) (lf 135252279746726) (lf 135252279746726)) (node (lf 134704738771141) (lf 127557442535506) (lf 134704738771141) (lf 134704738771141)) (lf 2072701)) (node (node (lf 14161240211) (lf 90169080578056) (lf 14161240211) (lf 14161240211)) (node (lf 17114325151) (lf 127556905664586) (lf 17114325151) (lf 17114325151)) (lf 138003676356811) (lf 3178789)) (node (node (lf 99517413531813) (lf 9224479997138087886856) (lf 99517413531813) (lf 99517413531813)) (node (lf 99135754527527676485877828) (lf 91270471270436) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 133056343867586) (lf 3359063)) (node (node (lf 11879686309) (lf 115458116829196) (lf 11879686309) (lf 11879686309)) (node (lf 5302181903) (lf 134151559610406) (lf 5302181903) (lf 5302181903)) (lf 1675405039931916340) (lf 1080947480969371672)))) (node (node (node (node (lf 1204359) (lf 783718698635870248) (lf 1204359) (lf 1204359)) (node (lf 3288670225) (lf 135249460641806) (lf 3288670225) (lf 3288670225)) (node (lf 7583965257) (lf 9002956971651933814852) (lf 7583965257) (lf 7583965257)) (lf 136905775440087)) (node (node (lf 1171471) (lf 6420178589958019465240) (lf 1171471) (lf 1171471)) (node (lf 4094124059) (lf 91269800181786) (lf 4094124059) (lf 4094124059)) (lf 135804653068499) (lf 3162371)) (node (node (lf 32437673615371) (lf 7453223270889304653832) (lf 32437673615371) (lf 32437673615371)) (node (lf 1613893) (lf 6125057707475405668378) (lf 1613893) (lf 1613893)) (lf 8389369885) (lf 3309875)) (node (node (lf 127005875364007) (lf 115458116829196) (lf 127005875364007) (lf 127005875364007)) (node (lf 8560262142083443753096) (lf 111061680865316) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1621357445551554600) (lf 3342697))) (node (node (node (lf 13356032135) (lf 1080959575597277230) (lf 13356032135) (lf 13356032135)) (node (lf 20535787572) (lf 90169483231246) (lf 20535787572) (lf 20535787572)) (node (lf 1522263958689046594) (lf 9002920943954426413126) (lf 1522263958689046594) (lf 1522263958689046594)) (lf 13872496542763149099064)) (node (node (lf 96217938927759) (lf 9371765731446508404766) (lf 96217938927759) (lf 96217938927759)) (node (lf 4094074925) (lf 134151425392676) (lf 4094074925) (lf 4094074925)) (lf 8120901657) (lf 3293449)) (node (node (lf 981871590655615122) (lf 107761266884616) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 8412634141899923931268) (lf 7748515301152875118618) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 6376054815) (lf 3195205)) (node (node (lf 89464347826477860678582280) (lf 8560027917512914272268) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 99740291233317385788735498) (lf 9224480012531250675748) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 8523751503) (lf 3342711))) (node (node (node (lf 7379454313395251101828) (lf 1144016568389754938) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 4228309031) (lf 9002893891570336563214) (lf 4228309031) (lf 4228309031)) (node (lf 48933972369477) (lf 9002956974950468698186) (lf 48933972369477) (lf 48933972369477)) (lf 13946306041455445885018)) (node (node (lf 10035389090457605734408) (lf 78074452492296) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 4228341791) (lf 1605700) (lf 4228341791) (lf 4228341791)) (lf 50033349713947) (lf 3408153)) (node (node (lf 105014032031887) (lf 115457848393736) (lf 105014032031887) (lf 105014032031887)) (node (lf 127008023044231) (lf 127553684439066) (lf 127008023044231) (lf 127008023044231)) (lf 1810649) (lf 3293515)) (node (node (lf 8560081976655523119240) (lf 7453376395475658784780) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 114912724033677) (lf 8560199068592405823526) (lf 114912724033677) (lf 114912724033677)) (lf 16577896691) (lf 837748700024881168))) (node (node (node (lf 9887797121270329483274) (lf 1144031961552699459) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 3825655833) (lf 8560235084195285319694) (lf 3825655833) (lf 3825655833)) (node (lf 1098997070630109380) (lf 134154512400466) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 139105067245757)) (node (node (lf 5838921753) (lf 111059801817096) (lf 5838921753) (lf 5838921753)) (node (lf 1564861) (lf 137452510462026) (lf 1564861) (lf 1564861)) (lf 138003407855771) (lf 3326245)) (node (node (lf 125906229502117) (lf 6124958620587021942796) (lf 125906229502117) (lf 125906229502117)) (node (lf 119310502125765) (lf 7305793448880598712356) (lf 119310502125765) (lf 119310502125765)) (lf 16443547845) (lf 3490139)) (node (node (lf 12684992653) (lf 9076842996352382992396) (lf 12684992653) (lf 12684992653)) (node (lf 114912858267791) (lf 9224471006431507546150) (lf 114912858267791) (lf 114912858267791)) (lf 9298276040563618513108) (lf 1080949679992627228)))) (node (node (node (node (lf 9463472261) (lf 954855485616971816) (lf 9463472261) (lf 9463472261)) (node (lf 11879702673) (lf 7231817309306648477710) (lf 11879702673) (lf 11879702673)) (node (lf 14027448521) (lf 9003056050843736145988) (lf 14027448521) (lf 14027448521)) (lf 140204310323383)) (node (node (lf 25840603766799) (lf 6715371531134182948888) (lf 25840603766799) (lf 25840603766799)) (node (lf 8254873627) (lf 127553684439066) (lf 8254873627) (lf 8254873627)) (lf 1108007568621101266) (lf 3227907)) (node (node (lf 10404224882845128286218) (lf 9002749773083725561864) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 1459212463588810818) (lf 7748371185964799000602) (lf 1459212463588810818) (lf 1459212463588810818)) (lf 14832853149) (lf 3391803)) (node (node (lf 1035923583082487942) (lf 135249326424076) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 43435877294091) (lf 8560235096289913225252) (lf 43435877294091) (lf 43435877294091)) (lf 128108474212521) (lf 3285391))) (node (node (node (lf 40133852274697) (lf 1116991671687995444) (lf 40133852274697) (lf 40133852274697)) (node (lf 4094074917) (lf 7453232281387094294542) (lf 4094074917) (lf 4094074917)) (node (lf 118211795902611) (lf 115462009143366) (lf 118211795902611) (lf 118211795902611)) (lf 136905641238745)) (node (node (lf 113810124955783) (lf 7896026217641687826484) (lf 113810124955783) (lf 113810124955783)) (node (lf 12685107381) (lf 108862791794726) (lf 12685107381) (lf 12685107381)) (lf 14564384921) (lf 3244301)) (node (node (lf 1286173) (lf 7453376393276635529224) (lf 1286173) (lf 1286173)) (node (lf 12027664488512367419458) (lf 9076680874462378754074) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 17114587355) (lf 3162439)) (node (node (lf 128104447402149) (lf 7453232280287582666764) (lf 128104447402149) (lf 128104447402149)) (node (lf 119860459299010) (lf 8560172046994641551398) (lf 119860459299010) (lf 119860459299010)) (lf 8523472943) (lf 3187075))) (node (node (node (lf 1006739467) (lf 1135019264605519939) (lf 1006739467) (lf 1006739467)) (node (lf 7986405415) (lf 7748524301755060109326) (lf 7986405415) (lf 7986405415)) (node (lf 64327135158341) (lf 9076843030437243453514) (lf 64327135158341) (lf 64327135158341)) (lf 140204713140443)) (node (node (lf 114908697059465) (lf 7305550239107557474312) (lf 114908697059465) (lf 114908697059465)) (node (lf 12819325103) (lf 111063962566726) (lf 12819325103) (lf 12819325103)) (lf 121510733439179) (lf 3195163)) (node (node (lf 999903581552459918) (lf 127552476479496) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8486466154191170060422) (lf 9076897047244492931098) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 876611) (lf 3195219)) (node (node (lf 12550791341) (lf 9002902897670079692812) (lf 12550791341) (lf 12550791341)) (node (lf 990906280989720716) (lf 9224281855247157641254) (lf 990906280989720716) (lf 990906280989720716)) (lf 16577880275) (lf 963849490866397200))) (node (node (node (lf 112709673787525) (lf 1144046255204073539) (lf 112709673787525) (lf 112709673787525)) (node (lf 12416639157) (lf 9224317870850037137422) (lf 12416639157) (lf 12416639157)) (node (lf 5973401683) (lf 137454523727976) (lf 5973401683) (lf 5973401683)) (lf 139104597278908)) (node (node (lf 152837888065560) (lf 134149546344456) (lf 152837888065560) (lf 152837888065560)) (node (lf 1548465) (lf 135254024044626) (lf 1548465) (lf 1548465)) (lf 9224371956933029675162) (lf 3260711)) (node (node (lf 1026915284316102788) (lf 7748272099076415275020) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 128107668906183) (lf 107763145932836) (lf 128107668906183) (lf 128107668906183)) (lf 16577798375) (lf 3408225)) (node (node (lf 4228243495) (lf 137448349712396) (lf 4228243495) (lf 4228243495)) (node (lf 122609439662223) (lf 108864805060676) (lf 122609439662223) (lf 122609439662223)) (lf 9298262528114529304756) (lf 783713201077731358)))) (node (node (node (node (lf 13221601413) (lf 1134999473396146216) (lf 13221601413) (lf 13221601413)) (node (lf 16174686381) (lf 9002704740385986658318) (lf 16174686381) (lf 16174686381)) (node (lf 16174948557) (lf 135253084520516) (lf 16174948557) (lf 16174948557)) (lf 9372063017957968232630)) (node (node (lf 43432789794827) (lf 6715425574329711493144) (lf 43432789794827) (lf 43432789794827)) (node (lf 12819325083) (lf 137449289236506) (lf 12819325083) (lf 12819325083)) (lf 1777753) (lf 3293443)) (node (node (lf 102814874558611) (lf 7453232278088559411208) (lf 102814874558611) (lf 102814874558611)) (node (lf 125908377215173) (lf 9224110711864247484442) (lf 125908377215173) (lf 125908377215173)) (lf 16980353229) (lf 3350935)) (node (node (lf 26940786663461) (lf 7231817308207136849932) (lf 26940786663461) (lf 26940786663461)) (node (lf 58829979639883) (lf 127554355527716) (lf 58829979639883) (lf 58829979639883)) (lf 9150666052579048063144) (lf 3482023))) (node (node (node (lf 1188989886728896521) (lf 954863182198366262) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 103366442524836) (lf 9002758783581515202574) (lf 103366442524836) (lf 103366442524836)) (node (lf 133605092909203) (lf 9076843028238220197958) (lf 133605092909203) (lf 133605092909203)) (lf 1121531562716496056)) (node (node (lf 927837190414786694) (lf 9371909859828724056118) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 12685058221) (lf 1359910) (lf 12685058221) (lf 12685058221)) (lf 16711885001) (lf 3293455)) (node (node (lf 121506572230797) (lf 9076689871766028861448) (lf 121506572230797) (lf 121506572230797)) (node (lf 118211393167559) (lf 108861986488346) (lf 118211393167559) (lf 118211393167559)) (lf 14967038111) (lf 3293511)) (node (node (lf 128105521160359) (lf 9224119711366920847372) (lf 128105521160359) (lf 128105521160359)) (node (lf 42336231399437) (lf 7453376409769309945894) (lf 42336231399437) (lf 42336231399437)) (lf 7584161873) (lf 3342715))) (node (node (node (lf 5033287691) (lf 1080977167783411779) (lf 5033287691) (lf 5033287691)) (node (lf 135802505322663) (lf 9076689875064563744782) (lf 135802505322663) (lf 135802505322663)) (node (lf 134704738771155) (lf 137452510462026) (lf 134704738771155) (lf 134704738771155)) (lf 1144052860663513274)) (node (node (lf 936828446616682632) (lf 78074452492296) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12819292319) (lf 134153707094086) (lf 12819292319) (lf 12819292319)) (lf 121510733373595) (lf 3490077)) (node (node (lf 1315079681447624741) (lf 134149546344456) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 57729259987013) (lf 7305658340891777351716) (lf 57729259987013) (lf 57729259987013)) (lf 1876163) (lf 3342675)) (node (node (lf 1523884) (lf 9002920912068589207564) (lf 1523884) (lf 1523884)) (node (lf 5302214727) (lf 9224317884044176670758) (lf 5302214727) (lf 5302214727)) (lf 68727597867093) (lf 1143993478645571600))) (node (node (node (lf 112710479093893) (lf 5829855753602429288464) (lf 112710479093893) (lf 112710479093893)) (node (lf 12416622761) (lf 9224416950041839468558) (lf 12416622761) (lf 12416622761)) (node (lf 7986667603) (lf 137455329034356) (lf 7986667603) (lf 7986667603)) (lf 8523833407)) (node (node (lf 1261056277933662216) (lf 6125012661583527231496) (lf 1261056277933662216) (lf 1261056277933662216)) (node (lf 565315) (lf 135255500439656) (lf 565315) (lf 565315)) (lf 6241869909) (lf 3391789)) (node (node (lf 1324087980348211239) (lf 9076437672385918910476) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 114912455598217) (lf 7748524313849688014884) (lf 114912455598217) (lf 114912455598217)) (lf 16577781927) (lf 3162467)) (node (node (lf 11879702671) (lf 91268994875406) (lf 11879702671) (lf 11879702671)) (node (lf 999913480378728590) (lf 7748542345840383574084) (lf 999913480378728590) (lf 999913480378728590)) (lf 66528440148023) (lf 927828389891956766))))) (node (node (node (node (node (lf 1106053) (lf 1116979577060089886) (lf 1106053) (lf 1106053)) (node (lf 105015105872015) (lf 127552879132686) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436465169) (lf 9224281871739832057924) (lf 5436465169) (lf 5436465169)) (lf 1684415537855774774)) (node (node (lf 918828891648401540) (lf 7379481334988652527632) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16711622809) (lf 9224470993237368012814) (lf 16711622809) (lf 16711622809)) (lf 135804250415315) (lf 1148555360443547838)) (node (node (lf 118759605084296) (lf 9002704737087451774984) (lf 118759605084296) (lf 118759605084296)) (node (lf 1630403) (lf 135256305746036) (lf 1630403) (lf 1630403)) (lf 8389369941) (lf 3162419)) (node (node (lf 96218610196615) (lf 107761535320076) (lf 96218610196615) (lf 96218610196615)) (node (lf 8560262142083443769540) (lf 9224263839749136498724) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 66528037642281) (lf 3342691))) (node (node (node (lf 13355786375) (lf 900815587818102830) (lf 13355786375) (lf 13355786375)) (node (lf 3959873589) (lf 7453223274187839537166) (lf 3959873589) (lf 3959873589)) (node (lf 1728595) (lf 7748542346939895201862) (lf 1728595) (lf 1728595)) (lf 66528440393833)) (node (node (lf 9961593105864873598986) (lf 7896017198347805163550) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 4094124085) (lf 115459727441956) (lf 4094124085) (lf 4094124085)) (lf 5973385241) (lf 3514795)) (node (node (lf 120409073901723) (lf 7453367386077380771848) (lf 120409073901723) (lf 120409073901723)) (node (lf 125908377182341) (lf 9076545766473557393434) (lf 125908377182341) (lf 125908377182341)) (lf 6376087631) (lf 3522881)) (node (node (lf 57727112241161) (lf 7305649320498383061004) (lf 57727112241161) (lf 57727112241161)) (node (lf 99739700883462732043010058) (lf 135250937036836) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1007723) (lf 3252619))) (node (node (node (lf 110512261243017) (lf 918836583665786938) (lf 110512261243017) (lf 110512261243017)) (node (lf 1098981675520925860) (lf 7748515294555805351950) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 8929206032956583854226) (lf 9224480031222948347974) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 69827243630683)) (node (node (lf 26939175854089) (lf 6124949611188743929864) (lf 26939175854089) (lf 26939175854089)) (node (lf 16980091037) (lf 111063828348996) (lf 16980091037) (lf 16980091037)) (lf 52232909905995) (lf 3293463)) (node (node (lf 4228112399) (lf 9076707886164538376200) (lf 4228112399) (lf 4228112399)) (node (lf 127008023109831) (lf 115459056353306) (lf 127008023109831) (lf 127008023109831)) (lf 1827037) (lf 3162443)) (node (node (lf 128105521160329) (lf 107761535320076) (lf 128105521160329) (lf 128105521160329)) (node (lf 121509793849541) (lf 9076689888258703278118) (lf 121509793849541) (lf 121509793849541)) (lf 16175136944) (lf 756683906732064784))) (node (node (node (lf 42333143965709) (lf 1117009263874179139) (lf 42333143965709) (lf 42333143965709)) (node (lf 135252682399910) (lf 9002920913168100835342) (lf 135252682399910) (lf 135252682399910)) (node (lf 134705007206597) (lf 9003056058540317540434) (lf 134705007206597) (lf 134705007206597)) (lf 14020088513050675216444)) (node (node (lf 14094123155) (lf 91268592222216) (lf 14094123155) (lf 14094123155)) (node (lf 516153) (lf 1654858) (lf 516153) (lf 516153)) (lf 122610245001371) (lf 3195173)) (node (node (lf 95119098552453) (lf 78074720927756) (lf 95119098552453) (lf 95119098552453)) (node (lf 99135754491495030974873608) (lf 9002758795676143108132) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (lf 16443580645) (lf 3359067)) (node (node (lf 11879686285) (lf 9076743917160580661260) (lf 11879686285) (lf 11879686285)) (node (lf 6375989263) (lf 135251071254566) (lf 6375989263) (lf 6375989263)) (lf 139104664576213) (lf 1143997876692082712)))) (node (node (node (node (lf 1597575) (lf 810740296400142376) (lf 1597575) (lf 1597575)) (node (lf 7583703081) (lf 137448483930126) (lf 7583703081) (lf 7583703081)) (node (lf 5436416017) (lf 9076743947946906239044) (lf 5436416017) (lf 5436416017)) (lf 136905775308983)) (node (node (lf 17043571204107) (lf 6641539518842936737816) (lf 17043571204107) (lf 17043571204107)) (node (lf 8254890043) (lf 107762474844186) (lf 8254890043) (lf 8254890043)) (lf 135804116164807) (lf 3187075)) (node (node (lf 50029859659787) (lf 7748371176069194350600) (lf 50029859659787) (lf 50029859659787)) (node (lf 46734412161093) (lf 7231862351899992031258) (lf 46734412161093) (lf 46734412161093)) (lf 14832853205) (lf 3326259)) (node (node (lf 127005338427527) (lf 127552744914956) (lf 127005338427527) (lf 127005338427527)) (node (lf 1663051) (lf 9002920925262728740900) (lf 1663051) (lf 1663051)) (lf 1621361843598065704) (lf 3211631))) (node (node (node (lf 891803995215036551) (lf 1116988373153112110) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 20535787574) (lf 9002749776382260445198) (lf 20535787574) (lf 20535787574)) (node (lf 1522266157712302146) (lf 9076707920249398837318) (lf 1522266157712302146) (lf 1522266157712302146)) (lf 136905775554793)) (node (node (lf 113810124972175) (lf 9298086841542593069086) (lf 113810124972175) (lf 113810124972175)) (node (lf 4094074909) (lf 135250937036836) (lf 4094074909) (lf 4094074909)) (lf 14564384981) (lf 3326217)) (node (node (lf 981886983952629915) (lf 9002893888271801679880) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8412670170696942895236) (lf 8560172040397571784730) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 8523603999) (lf 3260741)) (node (node (lf 97318121824421) (lf 90169349013516) (lf 97318121824421) (lf 97318121824421)) (node (lf 120410416455883) (lf 7305793449980110340134) (lf 120410416455883) (lf 120410416455883)) (lf 8523751471) (lf 3375481))) (node (node (node (lf 7379454317793297612932) (lf 1080973869248479299) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 516151) (lf 9076680867865308987406) (lf 516151) (lf 516151)) (node (lf 64327403610195) (lf 9076743951245441122378) (lf 64327403610195) (lf 64327403610195)) (lf 13946306041455445753914)) (node (node (lf 79724190736521) (lf 5682236760618164142088) (lf 79724190736521) (lf 79724190736521)) (node (lf 8523341883) (lf 134153572876356) (lf 8523341883) (lf 8523341883)) (lf 67626072694811) (lf 3424537)) (node (node (lf 104464276209806) (lf 9002956938666584981512) (lf 104464276209806) (lf 104464276209806)) (node (lf 8486466157489772093634) (lf 9224416956638909235226) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 1810641) (lf 3342667)) (node (node (lf 8560118005452542083208) (lf 7748524300655548481548) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 121509793800333) (lf 111061815083046) (lf 121509793800333) (lf 121509793800333)) (lf 16846332147) (lf 900799095143686160))) (node (node (node (lf 9887797121271134789642) (lf 1117012562409111619) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 3825639465) (lf 115458251046926) (lf 3825639465) (lf 3825639465)) (node (lf 1098999269653364932) (lf 135254024044626) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 139105000128732)) (node (node (lf 5838921759) (lf 115457848393736) (lf 5838921759) (lf 5838921759)) (node (lf 1564857) (lf 127557442535506) (lf 1564857) (lf 1564857)) (lf 138003407790235) (lf 3162407)) (node (node (lf 125905692565637) (lf 7231763265011608305676) (lf 125905692565637) (lf 125905692565637)) (node (lf 128106595147973) (lf 7453367401470543560740) (lf 128106595147973) (lf 128106595147973)) (lf 16443547813) (lf 3539291)) (node (node (lf 846773498580074636) (lf 9224416948942327840780) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 122609439695047) (lf 9224480013630762303526) (lf 122609439695047) (lf 122609439695047)) (lf 9298276040563618513076) (lf 1116978477548462108)))) (node (node (node (node (lf 11074084997) (lf 963862685005930536) (lf 11074084997) (lf 11074084997)) (node (lf 16174686383) (lf 7305604285601620901902) (lf 16174686383) (lf 16174686383)) (node (lf 16174948559) (lf 9076843027138708570180) (lf 16174948559) (lf 16174948559)) (lf 140204310192311)) (node (node (lf 43432789811215) (lf 7895963151853741735960) (lf 43432789811215) (lf 43432789811215)) (node (lf 11585104751533025091610) (lf 1261594) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 1108004270019068102) (lf 3252619)) (node (node (lf 10404368998033204142090) (lf 9076536749378697986056) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1459212463857246274) (lf 8560027925209495666714) (lf 1459212463857246274) (lf 1459212463857246274)) (lf 14832804045) (lf 3473723)) (node (node (lf 1035927981128999046) (lf 137448349712396) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 58829979623499) (lf 115459727441956) (lf 58829979623499) (lf 58829979623499)) (lf 132506789159081) (lf 3309935))) (node (node (node (lf 40134926016521) (lf 1144013269854871604) (lf 40134926016521) (lf 40134926016521)) (node (lf 7852171301) (lf 7748380186566983991310) (lf 7852171301) (lf 7852171301)) (node (lf 120410819158163) (lf 9224317901636362715206) (lf 120410819158163) (lf 120410819158163)) (lf 136905641238713)) (node (node (lf 113811198828687) (lf 7896161325630509187124) (lf 113811198828687) (lf 113811198828687)) (node (lf 12685107373) (lf 111061815083046) (lf 12685107373) (lf 12685107373)) (lf 14564368585) (lf 3293453)) (node (node (lf 1279072875734867994) (lf 7748524298456525225992) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 1468216364308684866) (lf 9224254827052323602458) (lf 1468216364308684866) (lf 1468216364308684866)) (lf 14967070879) (lf 3211591)) (node (node (lf 97318121824393) (lf 7748380185467472363532) (lf 97318121824393) (lf 97318121824393)) (node (lf 119860593516738) (lf 107763280150566) (lf 119860593516738) (lf 119860593516738)) (lf 1648379043382935598) (lf 3219847))) (node (node (node (lf 1812045835) (lf 1144026463994478659) (lf 1812045835) (lf 1812045835)) (node (lf 974903) (lf 8560181040999756775438) (lf 974903) (lf 974903)) (node (lf 12544308438262711230546) (lf 9224416983027188301898) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 139105067032763)) (node (node (lf 114908697043081) (lf 7453124191697502322696) (lf 114908697043081) (lf 114908697043081)) (node (lf 12819325087) (lf 115462009143366) (lf 12819325087) (lf 12819325087)) (lf 138003542139091) (lf 3244315)) (node (node (lf 122058542669966) (lf 9003056017858387312648) (lf 122058542669966) (lf 122058542669966)) (node (lf 8486466157489704943750) (lf 9224470999834437779482) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 23757406274) (lf 3227987)) (node (node (lf 12483674284) (lf 9076689873965052117004) (lf 12483674284) (lf 12483674284)) (node (lf 1695823) (lf 8560235097389424853030) (lf 1695823) (lf 1695823)) (lf 16846315731) (lf 1080943082922860560))) (node (node (node (lf 112710479126669) (lf 1135043453861691459) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416639145) (lf 127552879132686) (lf 12416639145) (lf 12416639145)) (node (lf 6376054867) (lf 9076897090125446414440) (lf 6376054867) (lf 6376054867)) (lf 2089087)) (node (node (lf 152837888065566) (lf 135249057988616) (lf 152837888065566) (lf 152837888065566)) (node (lf 1515697) (lf 137453047332946) (lf 1515697) (lf 1515697)) (lf 9224371956933029609626) (lf 3309863)) (node (node (lf 1026919682362613892) (lf 8559928838321111941132) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 119310502125705) (lf 9076680879959936892964) (lf 119310502125705) (lf 119310502125705)) (lf 15638257863) (lf 3440993)) (node (node (lf 3154436111) (lf 9224479999337111142412) (lf 3154436111) (lf 3154436111)) (node (lf 999913480378728646) (lf 9002902928456405270596) (lf 999913480378728646) (lf 999913480378728646)) (lf 9298276040562678857908) (lf 810734798842003486)))) (node (node (node (node (lf 13221798021) (lf 1144006672785104936) (lf 13221798021) (lf 13221798021)) (node (lf 11879653521) (lf 9224065669270903930894) (lf 11879653521) (lf 11879653521)) (node (lf 14027432081) (lf 137452107808836) (lf 14027432081) (lf 14027432081)) (lf 9150697582724241866934)) (node (node (lf 43433863667727) (lf 7896017195049270280216) (lf 43433863667727) (lf 43433863667727)) (node (lf 16845889723) (lf 91270471270436) (lf 16845889723) (lf 16845889723)) (lf 5973401685) (lf 3318163)) (node (node (lf 120407060603027) (lf 7748380183268449107976) (lf 120407060603027) (lf 120407060603027)) (node (lf 117111478853765) (lf 7231871359099246788634) (lf 117111478853765) (lf 117111478853765)) (lf 14832738461) (lf 3375425)) (node (node (lf 31338833174565) (lf 7305604284502109274124) (lf 31338833174565) (lf 31338833174565)) (node (lf 50033081278475) (lf 9003056033251550101540) (lf 50033081278475) (lf 50033081278475)) (lf 8855486620552901755048) (lf 3506545))) (node (node (node (lf 1188989886728962057) (lf 963877534855512118) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 1098981675520925860) (lf 9076545759876487626766) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 133605361344659) (lf 135253218738246) (lf 133605361344659) (lf 133605361344659)) (lf 1121530463204868280)) (node (node (lf 927837191354310790) (lf 5239505895649074839560) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 12685058205) (lf 134151559610406) (lf 12685058205) (lf 12685058205)) (lf 14564270233) (lf 3440913)) (node (node (lf 120958896808090) (lf 9224263824355973709832) (lf 120958896808090) (lf 120958896808090)) (node (lf 127007486189767) (lf 9076689881661633511450) (lf 127007486189767) (lf 127007486189767)) (lf 17114587343) (lf 3342663)) (node (node (lf 128104447402121) (lf 7305793435686459179020) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535388872717) (lf 7748524314949199642662) (lf 44535388872717) (lf 44535388872717)) (lf 7584161841) (lf 3391869))) (node (node (node (lf 5033385995) (lf 1117005965339246659) (lf 5033385995) (lf 5033385995)) (node (lf 104465954168998) (lf 9224263827654508593166) (lf 104465954168998) (lf 104465954168998)) (node (lf 121510330785989) (lf 9076897073632771997770) (lf 121510330785989) (lf 121510330785989)) (lf 1144052860663316666)) (node (node (lf 936845489248256140) (lf 9002650693891923230728) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 17114325175) (lf 135253218738246) (lf 17114325175) (lf 17114325175)) (lf 122610245066955) (lf 3522845)) (node (node (lf 160531650773029) (lf 137448081276936) (lf 160531650773029) (lf 160531650773029)) (node (lf 40136939708425) (lf 7453232293481722200100) (lf 40136939708425) (lf 40136939708425)) (lf 1990887) (lf 3391829)) (node (node (lf 1523886) (lf 9076707888363561631756) (lf 1523886) (lf 1523886)) (node (lf 43435743043599) (lf 127554489745446) (lf 43435743043599) (lf 43435743043599)) (lf 66528305913909) (lf 756688304778575896))) (node (node (node (lf 112711552835717) (lf 6420151563962208682000) (lf 112711552835717) (lf 112711552835717)) (node (lf 12416622745) (lf 134149948997646) (lf 12416622745) (lf 12416622745)) (node (lf 6376054855) (lf 137455463252086) (lf 6376054855) (lf 6376054855)) (lf 8523800639)) (node (node (lf 119309428007049) (lf 7231817306008113594376) (lf 119309428007049) (lf 119309428007049)) (node (lf 581699) (lf 137454523727976) (lf 581699) (lf 581699)) (lf 6241869901) (lf 3440941)) (node (node (lf 161631296618535) (lf 9224011624975863758860) (lf 161631296618535) (lf 161631296618535)) (node (lf 128107668906181) (lf 8560181053094384680996) (lf 128107668906181) (lf 128107668906181)) (lf 15503777959) (lf 3195235)) (node (node (lf 97318524477583) (lf 107761669537806) (lf 97318524477583) (lf 97318524477583)) (node (lf 999913480378695822) (lf 8560199085085080240196) (lf 999913480378695822) (lf 999913480378695822)) (lf 69826975031351) (lf 954849988058832926))))) (node (node (node (node (node (lf 1204357) (lf 1134993975838007326) (lf 1204357) (lf 1204357)) (node (lf 855780697969049742) (lf 1163278) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5436448841) (lf 8560235113882099269700) (lf 5436448841) (lf 5436448841)) (lf 136905775538391)) (node (node (lf 918828892453732493) (lf 8855256889685120040976) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 9150418326558640242840) (lf 9224480000436622770190) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 135804250415303) (lf 140204511576254)) (node (node (lf 1269787) (lf 6125057697579801018376) (lf 1269787) (lf 1269787)) (node (lf 1663171) (lf 137455329034356) (lf 1663171) (lf 1663171)) (lf 6241820701) (lf 3195187)) (node (node (lf 127005338443943) (lf 108861046964236) (lf 127005338443943) (lf 127005338443943)) (node (lf 7969930299079227113608) (lf 7748542328248197529636) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 62129453998121) (lf 3178857))) (node (node (node (lf 11208351879) (lf 918829986596020270) (lf 11208351879) (lf 11208351879)) (node (lf 168229171806260) (lf 7748371179367729233934) (lf 168229171806260) (lf 168229171806260)) (node (lf 50033618231379) (lf 8560199086184591867974) (lf 50033618231379) (lf 50033618231379)) (lf 66528440295481)) (node (node (lf 96216999387271) (lf 7896026205547059920926) (lf 96216999387271) (lf 96216999387271)) (node (lf 4094124077) (lf 127554355527716) (lf 4094124077) (lf 4094124077)) (lf 8120901705) (lf 3547567)) (node (node (lf 120409073868947) (lf 7748515291257270468616) (lf 120409073868947) (lf 120409073868947)) (node (lf 8412670172896167502018) (lf 9224119719063502241818) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 8523604059) (lf 3547567)) (node (node (lf 57727649128485) (lf 7453223273088327909388) (lf 57727649128485) (lf 57727649128485)) (node (lf 99740291179273090748661770) (lf 137449960325156) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 876619) (lf 3277175))) (node (node (node (lf 6198790635083801870468) (lf 1080966172667043898) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1499191) (lf 8560172033800502018062) (lf 1499191) (lf 1499191)) (node (lf 8929206034056095482002) (lf 8560235117180634153034) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 69827243499579)) (node (node (lf 44531361898505) (lf 7748263089678137262088) (lf 44531361898505) (lf 44531361898505)) (node (lf 1564735) (lf 115461874925636) (lf 1564735) (lf 1564735)) (lf 52232909905947) (lf 3326231)) (node (node (lf 6375596047) (lf 9224281838754483224584) (lf 6375596047) (lf 6375596047)) (node (lf 118211393151111) (lf 9002956948562189631514) (lf 118211393151111) (lf 118211393151111)) (lf 1827033) (lf 3195211)) (node (node (lf 6789194545579406164104) (lf 9076680866765797359628) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 112713566560397) (lf 9224263840848648126502) (lf 112713566560397) (lf 112713566560397)) (lf 16174940336) (lf 783705504496336912))) (node (node (node (lf 42334217707533) (lf 1080981565829988419) (lf 42334217707533) (lf 42334217707533)) (node (lf 1515577) (lf 9076707889463073259534) (lf 1515577) (lf 1515577)) (node (lf 990910679573217476) (lf 9076843034835289964626) (lf 990910679573217476) (lf 990910679573217476)) (lf 1711436585662906428)) (node (node (lf 3691241497) (lf 107761266884616) (lf 3691241497) (lf 3691241497)) (node (lf 499769) (lf 134153975529546) (lf 499769) (lf 499769)) (lf 138003407855819) (lf 3260709)) (node (node (lf 125905692598437) (lf 5682236762817187397644) (lf 125905692598437) (lf 125905692598437)) (node (lf 99135754527527676485877768) (lf 9076545771971115532324) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 15638241477) (lf 3391835)) (node (node (lf 12684992677) (lf 9224317869750525509644) (lf 12684992677) (lf 12684992677)) (node (lf 114912858300615) (lf 137450094542886) (lf 114912858300615) (lf 114912858300615)) (lf 139104933028053) (lf 756690503801831452)))) (node (node (node (node (lf 1597587) (lf 900812289283219496) (lf 1597587) (lf 1597587)) (node (lf 11879702701) (lf 6051225688587089690638) (lf 11879702701) (lf 11879702701)) (node (lf 7583965201) (lf 9224317900536851087428) (lf 7583965201) (lf 7583965201)) (lf 135805995245751)) (node (node (lf 25839664226315) (lf 7600770210677578252312) (lf 25839664226315) (lf 25839664226315)) (node (lf 4228341787) (lf 108861986488346) (lf 4228341787) (lf 4228341787)) (lf 135804653068487) (lf 3195139)) (node (node (lf 50031738740763) (lf 8560027915313891016712) (lf 50031738740763) (lf 50031738740763)) (node (lf 11953868503918762827842) (lf 7305649328194964455450) (lf 11953868503918762827842) (lf 11953868503918762827842)) (lf 14832853197) (lf 3375413)) (node (node (lf 819750800968704134) (lf 1146892) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 50033081294923) (lf 9076707901557701165092) (lf 50033081294923) (lf 50033081294923)) (lf 136904835915945) (lf 3244399))) (node (node (node (lf 1122313) (lf 1144009971319988270) (lf 1122313) (lf 1122313)) (node (lf 1482805) (lf 9076536752677232869390) (lf 1482805) (lf 1482805)) (node (lf 1522266157846519874) (lf 9224281872839343685702) (lf 1522266157846519874) (lf 1522266157846519874)) (lf 136905775554777)) (node (node (lf 113811198713999) (lf 7379481348182792060968) (lf 113811198713999) (lf 113811198713999)) (node (lf 8389107765) (lf 137449960325156) (lf 8389107765) (lf 8389107765)) (lf 14564384969) (lf 3358987)) (node (node (lf 981886983818403986) (lf 9076680864566774104072) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8412670172895966150788) (lf 107762474844186) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 14967070935) (lf 3293509)) (node (node (lf 101716168335525) (lf 9076536751577721241612) (lf 101716168335525) (lf 101716168335525)) (node (lf 981897982156300482) (lf 7453367402570055188518) (lf 981897982156300482) (lf 981897982156300482)) (lf 7583948847) (lf 3424633))) (node (node (node (lf 7379454317793767399558) (lf 1117002666804314179) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 7986470967) (lf 9224254820455253835790) (lf 7986470967) (lf 7986470967)) (node (lf 51132995625029) (lf 127556905664586) (lf 51132995625029) (lf 51132995625029)) (lf 13946297033705294348346)) (node (node (lf 97316511015053) (lf 6051171642093026263048) (lf 97316511015053) (lf 97316511015053)) (node (lf 8523341855) (lf 135253084520516) (lf 8523341855) (lf 8523341855)) (lf 67626072629275) (lf 3490073)) (node (node (lf 122056462254222) (lf 9076743914961557405704) (lf 122056462254222) (lf 122056462254222)) (node (lf 7896134315035445444742) (lf 135250265948186) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1777873) (lf 3539277)) (node (node (lf 8560118009301034123400) (lf 8560181039900245147660) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 990906280989769924) (lf 9002920926362240368678) (lf 990906280989769924) (lf 990906280989769924)) (lf 16443662547) (lf 927820693310562320))) (node (node (node (lf 9887797121271134814221) (lf 1117024657037197379) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 3825639449) (lf 9002956941965119864846) (lf 3825639449) (lf 3825639449)) (node (lf 1098999269854716100) (lf 137453047332946) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 139105000128700)) (node (node (lf 152835740385304) (lf 127552476479496) (lf 152835740385304) (lf 152835740385304)) (node (lf 1564849) (lf 1720402) (lf 1564849) (lf 1564849)) (lf 9224371956933029675210) (lf 3211559)) (node (node (lf 810742502202318980) (lf 7305550241306580729868) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 110514274869385) (lf 7748515306650433257508) (lf 110514274869385) (lf 110514274869385)) (lf 15369543845) (lf 3318163)) (node (node (lf 1433647) (lf 134149814779916) (lf 1433647) (lf 1433647)) (node (lf 113813078204559) (lf 7453376426261984362564) (lf 113813078204559) (lf 113813078204559)) (lf 9298276040563618382004) (lf 1134992876326379548)))) (node (node (node (node (lf 13221568645) (lf 1080956277062393896) (lf 13221568645) (lf 13221568645)) (node (lf 11879686313) (lf 8559982882616152113166) (lf 11879686313) (lf 11879686313)) (node (lf 14027448465) (lf 9224416979728653418564) (lf 14027448465) (lf 14027448465)) (lf 9372063017957968363734)) (node (node (lf 43433863553039) (lf 7379481339386699038744) (lf 43433863553039) (lf 43433863553039)) (node (lf 12685107355) (lf 134150754304026) (lf 12685107355) (lf 12685107355)) (lf 1108007568621101254) (lf 3260675)) (node (node (lf 10404369013426501156891) (lf 9224110701968642834440) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 117111747322053) (lf 90170288537626) (lf 117111747322053) (lf 117111747322053)) (lf 16980353237) (lf 3506491)) (node (node (lf 1035927981531652230) (lf 6051225687487578062860) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 50032947060747) (lf 9076743930354720194596) (lf 50032947060747) (lf 50032947060747)) (lf 136904835670185) (lf 3342703))) (node (node (node (lf 40134926082057) (lf 900819985864613942) (lf 40134926082057) (lf 40134926082057)) (node (lf 11363716799950966136868) (lf 8560036925811680657422) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 133605361377491) (lf 127556637229126) (lf 133605361377491) (lf 133605361377491)) (lf 1121531563521933528)) (node (node (lf 783713206245908614) (lf 8855364996966898057270) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 12685107357) (lf 115459861659686) (lf 12685107357) (lf 12685107357)) (lf 16711885013) (lf 3211535)) (node (node (lf 1279072875734867980) (lf 8560181037701221892104) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 1468220762355195970) (lf 7453376403172240179226) (lf 1468220762355195970) (lf 1468220762355195970)) (lf 14967038159) (lf 3227975)) (node (node (lf 128104984289447) (lf 91268860657676) (lf 128104984289447) (lf 128104984289447)) (node (lf 1679437) (lf 9076680881059448520742) (lf 1679437) (lf 1679437)) (lf 1648386739964330030) (lf 3244411))) (node (node (node (lf 5033271307) (lf 954876376337989699) (lf 5033271307) (lf 5033271307)) (node (lf 7986405415) (lf 108861181181966) (lf 7986405415) (lf 7986405415)) (node (lf 12544308438262711230532) (lf 134153975529546) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 140204578660539)) (node (node (lf 114910844559497) (lf 7748272096877392019464) (lf 114910844559497) (lf 114910844559497)) (node (lf 17114325179) (lf 127556637229126) (lf 17114325179) (lf 17114325179)) (lf 121510733439131) (lf 3277083)) (node (node (lf 1351717) (lf 9076842994153359736840) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 9224480007033692536858) (lf 1646665) (lf 1646665)) (lf 1892581) (lf 3277139)) (node (node (lf 12483674284) (lf 8560199054298754662412) (lf 12483674284) (lf 12483674284)) (node (lf 5436465223) (lf 115459861659686) (lf 5436465223) (lf 5436465223)) (lf 1126035163149394130) (lf 1116971880478695440))) (node (node (node (lf 112711552868493) (lf 1144050653250650179) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416639129) (lf 9003056021156922195982) (lf 12416639129) (lf 12416639129)) (node (lf 65426781003847) (lf 9224480049914646020200) (lf 65426781003847) (lf 65426781003847)) (lf 8523833463)) (node (node (lf 1253401) (lf 137448081276936) (lf 1253401) (lf 1253401)) (node (lf 104466222612656) (lf 1900648) (lf 104466222612656) (lf 104466222612656)) (lf 9224362949183415074970) (lf 3326247)) (node (node (lf 1026919682631049348) (lf 78074720927756) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 128106595147913) (lf 9224254832549881741348) (lf 128106595147913) (lf 128106595147913)) (lf 15638257831) (lf 3514795)) (node (node (lf 4228243471) (lf 84671925010446) (lf 4228243471) (lf 4228243471)) (node (lf 8191291231262545068174) (lf 9076689904751377694788) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 2023543) (lf 819741998096760862)))) (node (node (node (node (lf 882795696314450053) (lf 783720897659125804) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 16174686377) (lf 6125057700878335901710) (lf 16174686377) (lf 16174686377)) (node (lf 16174948553) (lf 9076897070334237114436) (lf 16174948553) (lf 16174948553)) (lf 9372063017957162926262)) (node (node (lf 9961448981879765196810) (lf 6715371534432717832222) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 16845856923) (lf 107763145932836) (lf 16845856923) (lf 16845856923)) (lf 5973401673) (lf 3326211)) (node (node (lf 120409073885339) (lf 91268592222216) (lf 120409073885339) (lf 120409073885339)) (node (lf 125908377247941) (lf 7305658335394219212826) (lf 125908377247941) (lf 125908377247941)) (lf 16980353181) (lf 3408193)) (node (node (lf 22542605918217) (lf 84671790792716) (lf 22542605918217) (lf 22542605918217)) (node (lf 58829174300683) (lf 9076843009546522525732) (lf 58829174300683) (lf 58829174300683)) (lf 9150634525732254580904) (lf 3309941))) (node (node (node (lf 92918464454789) (lf 1116992771199623222) (lf 92918464454789) (lf 92918464454789)) (node (lf 134153036562613) (lf 9224119712466432475150) (lf 134153036562613) (lf 134153036562613)) (node (lf 8929206034056162730178) (lf 137452242026566) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 2056315)) (node (node (lf 1187857) (lf 76974940848136) (lf 1187857) (lf 1187857)) (node (lf 16980091061) (lf 135251071254566) (lf 16980091061) (lf 16980091061)) (lf 16711884953) (lf 3490065)) (node (node (lf 120958896808076) (lf 8560199052099731406856) (lf 120958896808076) (lf 120958896808076)) (node (lf 113812943986823) (lf 9224263834251578359834) (lf 113812943986823) (lf 113812943986823)) (lf 14966972575) (lf 3424585)) (node (node (lf 97318121808009) (lf 7453367388276404027404) (lf 97318121808009) (lf 97318121808009)) (node (lf 12249052440094493458444) (lf 8560181054193896308774) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 1657386792259289136) (lf 3416479))) (node (node (node (lf 9814001127880497659915) (lf 1135020364117164099) (lf 9814001127880497659915) (lf 9814001127880497659915)) (node (lf 1107989974287311014) (lf 7748542316153569624078) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 134705007206611) (lf 9224471026222716846154) (lf 134705007206611) (lf 134705007206611)) (lf 1135045111048782010)) (node (node (lf 936845489248256136) (lf 9076437670186895654920) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 12819226783) (lf 137452242026566) (lf 12819226783) (lf 12819226783)) (lf 138003676356819) (lf 3359007)) (node (node (lf 160532187643941) (lf 9076897037348888281096) (lf 160532187643941) (lf 160532187643941)) (node (lf 57729259986953) (lf 7748380198661611896868) (lf 57729259986953) (lf 57729259986953)) (lf 1892547) (lf 3490133)) (node (node (lf 1417261) (lf 9224281840953506480140) (lf 1417261) (lf 1417261)) (node (lf 5302214671) (lf 9076843010646034153510) (lf 5302214671) (lf 5302214671)) (lf 68727329169461) (lf 783709902542848024))) (node (node (node (lf 112711552966797) (lf 7600743184681767469072) (lf 112711552966797) (lf 112711552966797)) (node (lf 16711622837) (lf 135249460641806) (lf 16711622837) (lf 16711622837)) (node (lf 7986667591) (lf 9224480056511715786868) (lf 7986667591) (lf 7986667591)) (lf 140204578889919)) (node (node (lf 12349284488) (lf 7305604282303086018568) (lf 12349284488) (lf 12349284488)) (node (lf 614467) (lf 1998964) (lf 614467) (lf 614467)) (lf 8389369947) (lf 3457325)) (node (node (lf 161631833489447) (lf 84671790792716) (lf 161631833489447) (lf 161631833489447)) (node (lf 119310502109321) (lf 108862657576996) (lf 119310502109321) (lf 119310502109321)) (lf 1108013067185733798) (lf 3228003)) (node (node (lf 12819226791) (lf 108861181181966) (lf 12819226791) (lf 12819226791)) (node (lf 999912930287337614) (lf 111063828348996) (lf 999912930287337614) (lf 999912930287337614)) (lf 1684415537923154006) (lf 963857187447791646))))))
set_option maxRecDepth 524288 in
private def p32601 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd42222c3090889111e1848446875f0c1c1d743b3860e0eca390c3031ab51be62898d3c835706ac17487210f621be2392c2e90a86332c392471d8e3a0ba26e5c02906a933860668084990b033405c478f85fa11dc67043ff8aaa32143c743f987fe15241fc4dc983ea371e1f180508f1b16943c646f785fa1bda6e2cc8b0dc9370e0f681d89b830a246dfc1df03b536f61008027017933862648ce09b770f8c6714db9802e0e226dbc1d1007e02da6dac07d002136ce1008027032d36c618385629b5f0a7c0ee47b78b4a19dc3db4dad99161c1a6d5cd0d03010cd6648833482b708d40ad46bb8ede1aea6d4c47f0671014602c805099cb008c6724da78c4a180a1dac4e9076936960f483d28f4f1e4c3d347b98f261ee239ac7b50e6a368e17e83349a8b01f41e946e382c215546a286e29b4300740b94d9f80ba1a5a6cec07103d933ce17e8cf30301366e3d2878e9913320c39547b78ca232243db4d9987aa34226b1c5a51ac5365e0f78cea993b1944682842e99270bf464947818f0210ba646c6ef02fd1e3633b85b68f0b1ed43c6477f8f0a15523a1c01500211b460108ce48d73157c2ab801b06551a4e3bf8c9c8bd31554646833480a3050c05280030d261ae2027c051000a013a1b3c0fb06ce1d0c36845e58bca17a42b145bf858204fa106c20d0b0e16fa6cac21901b9364e29986889b23108c11080de911f10444474d8f8832143c2a84d8d884203726c5c5d10f81356e00b85671ab536262a2854907a1361e25785371adf104c2a84cf785ea0bb46b74113800633dc0894d858966040a37bc6f702fd360e1e883289b0308040ee46bd86da1af26bfc3c701051d0e39387428d7f1ddc35f4d7d802600426bdc5cb0aca1f062b985628ccf0c1400b836f06550ac628582b10cce04d43e086db8eee1b6a6bcc575071535de1b7804c9aeb172c2b14d738ad6158a6b8c5cd0cb535be2be82069adb0c141f783b49ad70dbc02545a381f6168c09a432d8ade0cb2366c7b10d991d7e39082e88d7b159c2cc40cb81f6032c36687b10d791a96352875e8d9f1ddc3674d69804e004236fc7c30dbd359e3028d658e0e1e8e3da87a29ac70a4c6564d61836235726afc56d0bd935762b681749ab70e041954d59862a355e6a4815e9aab06f42cd477b8e221eb236ccc8d0aa917d63bd85548b471b643df86ca8b43168c2ab85a08bdf17d42ac85ee8f330064008473f8e7e1ec43cc4d53802a32526a8c1c302e5353e2e785629a9b0c5c2374d4b993e1cca3dec7bf0f793526374872f8ede1cba353c6a70da1351e18887298aaa1ca46a2c7b30ef533c617f805b074d1d5e217869780061d5c3c986968d531ecc35446f78dee33c419b4d4384a233aa6a0c0e3002134fe29e855086ab0c141aa4d37883234da694cd29026d34f615e811d027934ee15b888b85a20bda04bc097012a222a69cc5cd0ac534de18b83869a6b14c42a8461f8606104c29888990c3e15441d684b5065d34ce20f85c891331434287832e911f0eb41fb4093911e024c44c471f8e3e0ba230fc4130c3e1542698c3ad07a134be0e381d10aee065a696c3030659187e1b583f68c37186c2ae861e9a57174430b4ccb8d4e1de23d7c18304b91b0666586c08d471a8c3d74d298a861b643df87728df71efc37d475d8f7e1d72278c3ad09e11b4e3698d278f6a1b02692cb9909962e42691c4bb0c75348608c87550dab1e9436a4d1f8a960e2a68ec5670659346e21280e49a33165c2f54d178ba2158a68ac163057608f2689c51b0ce5344616a814c9a1f1d243aa4d078562341a686c0a50de31bc4685c7a50d71342618383b48e231f0c388434d860a0d32683c50b05d204dc38f87bf0db134163aa8d038f4a1eda680c30306da0d3267fc1e901011d8e2b685628903150c24087710f861d8a67ec6ef02f91df63be855499f71bcc361c7930d851cee3b7873a8d431bdc21786a10eb533e665986ec99ef1a4c36a4cf58d421bda679c6f7067233c6350873c99df0c046704ced8286046405286d30d6f1ed435b4ceb8d220602661c253198632e2674c2fd19211c2639d876f0de91a66384869919cf1a5c0014ce5802e0042671c30108ee338619c842f19bf1cd43da87528e931e943a44cdd862a1a36394868d0d171a2c00146eb8d421baa66dc30700360f1c197442d860210b266ccc9f0ea1325e0018c9702c122de2d985ad116d1d663b787588f031e042aa4cd78aaa10b43c0c78119ab1e4c3ab4cd386da1662377c5550dde1ed43be4cd1860210bc1168ccf8eb21dbc3854ccd83ea0602665c7b50e0d33261298cad8aaa32b41164cc780360042348c6ef0d221c1c1164cc5844e330e0c08cc199061c1a65fc229197b1c1c65dc6910dde05fa65cc253045932de3c08554996b1c14659c7b30dc532c66578cad0aa932be11a822a8d631ecc3584cad8f0232ae3c987088d271e943494ca9819a008405d4ca399460eaa3a5c76f0e95329e01480108d2b0ea43a48695194b1a4c0014ca399121d22650cc8b0e8d1d163a28c9f8f661ca264ec2ff0aa9326e0c08c8f991e1bba34ec5550f061a6e34e869b000532660018c978dc61ecc3454c9580420042649c33919231cd4647c6910d1f1a3c0014c8d8efa322e3da873499131a54643c77f0aa932163d2877e99071ed43774429860210a2640c33b0709) (ReplayFast.packedGroup 6 0x7bc0ec46d38286016408c86d301e93c9e3778ccc8eeb19dc3ba4f2588f61e02791c2fd0d393c860108e929e3f1aec0524f1d80460042676c05919d93c6e27483b29e330f1c1d84593808e164c024473587ba1cd46784f1788e20cca78ac02b06a53c4e0f4801902e53c461238db2993b095464e4f0f804600540d8804c9e0b00547824f0d8baa158a785c32700360f42784c471085d17fe33b85fe8ed700943b54f07834205f2782c1b102e53b7676e822a9e0706840ae8f0199f205f277fccf50f151a5617f86949cff066473f4efd804a35f26f4cde906713bee6fd8d089df3050c0524ef78e76368a77ac1df02b93bce13081949de30edc1884eef8b4a1a72776c1f502f93bae02c869a9dd3114c2144ee7804a0d4a772c72906251ef601280108d5f1ef43574ee3899210ba770c7a7196d3b7e1288cac9ae7014c6b94edd999e10b265dc15d19761b9276dc77d0ee616323a3cc8f02fd1cd639a87468d5b00ec6d186ad0e793b660d88ed78046064a76ac35b1da13b4e6a58da29da3368c767ce350e653b361ad8d469d9709e431d4ec98a1a13d2763c1dd076202d40a94ec5803a0caa761c2150b8d3b06015819682a70b7c0a94045808a0a040824ebf896a12b41a64ebd8ad6118c1b5801b1a593aee2ea84eb1d73038c2224eb786ae167275ac0bd01723ace10980e09d631d642174dcd83de3732757c3db074d3ab623b83389d5709cc1304ea9836639d40ca817504e63a9e16c82609d4b16cc3024ea389861112750c24703293a7e12b817e9d3b11c43a0c44908851c5e3a087169d3711c4224843e9d3313ac0718e389d2f0bcc17a823e9d2b09541164e9386123502748c15101793a3e15d820f05ed398617f8e609d1b18942c64e8b84a605ea744c2530451178631285e09d0f106c2e44e8588a62af2741c4b902053a0610d85c69cff08bc0ba4e7d82fe38c60cc8e309cf71e9c3794e319c6205d273ac5771ce9387623d8e1c9cf311dc19b4e77882a0d4273ac1b3032539ce1ea8e7188e20d3a737cd830ef1357611c8d5c9cdb130c2164e6b883a3652734c42b1ccf0d5c23883529ccb11c419c4e638aae0d42709c2ef03a10e061c08e129cc3329434687490f65397e2ea84450886120c7234e5d9932057272dc6610cb20ae43394e59857e19ca6ebc2790c7135261888d4902b90996222843f000e11c46eb426384ca0bb41314e5786b60c4272ac1ef0301394e0d2817e9ca3159c1b6832a9c9f15ac230832e8f670d5c3d94e4d898611c471c4e4b850618e2724ce3b0889391e26a84df0aa1391632f867305d61a22721c56b065539066598e149c7f118471ec4431c77001c1974e398baa111a71bc1bb032538d664f83108d1b1a341884e338e76383a718c22f04511a4e1d387490d2538be20d85c69c5b10542e34e2b8e760cda714c6390b41389e2e68e258aca158a6bfc4cb1afd388e00b804a9c4309546fb4e1f8056381a70ec25701e9386e00b836f1a5938661b483509c2f15d41b683509c2b067c0ae4e13802e332a708c4110655381e2ba8e069c1f0f6c19c4e0d84ae0602705cd2701e91dde3d38776994332841d547af8f5e1ea2704c6e10e2d381e1b683529c0b1b6419b4e038ace006c6658e01865612b46ffc5150aa137f625886389bf7130c2174df98606159c2b14df7846a08a26fac357089234b26f9c35b066d37c61af83369bdf06c40b74ded8c4a178a6f5c7af0aa937a666f842a9bcf1a6c38582289bcb09d41304de3847206bc6ae47a58ade1e926f0c41d01bd377e28f82c5027d377664f830e9bb70f341974dd987ba324a6ebcd2d06ae0cda6eac22f0be1374e1ae83368f671ecc1a84dd188a62a7a6e7c1a902b9373612381969b0711c41ea83549aff0eac68787789aef0b0c3394d7381823294359806a9ad708d46b0c229196b32d40b047458e8a0c426adc303002134f618185cd1ae532763be87c38f46180a3dfc56f065d1ed62b7801d065d1ece1ea83a68f5f1d6421547a5803a05da3cdcc8b066d1e4e215878999b20c523b1c5cd0ec51b0611486c101e51e1e1b7802500911e0e386874c8ef3132c21747778c0a10bc33a84c30cc11a8618086a086cf12a41b347758602327204bc3031b05024e04b80928edf005c6bb476b802e35aa393c2750f5d0c5617d8314861f0bec187431385f60c4a188c2fb06210cce17e8332866f0bf419b43a785fe0e9a1d4c2ff07510e9617f83a487470bfc1d143ab85fe0eaa38cc7270e311c0e39387028dbb1c9c36e47418eee1daa38dc7770e811b863bb86e080071c6c001470d8e361c32363c71b0d8d1ab638d86ac8d8b1dbc36246b58ede1ad2355c76f0d551bfe3cd86fe8ecf1efc3b347138f7e1c4a02fc7c300bd1d963e187648daf1e4c36b46b38f4a1aca3b9c7b50f111dc63d987868aab1e0c2aa45438ef2150a391c7750a851abe3b985428d3f1dc42a142e98e460ba202fc6af00bd000e34f800288570c04215442f860210ba663c303198d0ce617e8338841b102c10645bf80f216fa447c531111d34de00d8d7e865b00741964d1d802a358244cc3031131345625a8d3699ff006467f4ccb860634723d8c27b1a290cae181832a87630c1c1d8432986060ca2197c303065d110e184844288830c24220443f861210fa193c303064d0d4e1828352869f0c141a74351860a)) (q (ReplayFast.packedGroup 6 0x3fe285bc21901c142d602c800288cb118c2328550a1671d6c2174d7f80ba35fa858c3e71a1142be2d3805b194542b61a9841306a942ae25990a9897210fa853c2bb0475429683484cd1a41428e1d984111a11428600b8328a13f143c1e84f4d810e02042878f4c9dcf0dbc7734ca385fe0f7c65146858a821a126f6c4531bd94276287832d0832403a1dac3070769426e10181fb05ed376e00d8ddaa13317ac13f85f2a12f0f1c1d74d798a8e15241aa8d79069d42560b090939b8208aa848c36b1a593e2620885d51ec6175471c8f8908890e4618883911b45423e22c8cca865b0c0c196508d80263252682c42d1a0a193a394c2fb0e51422e2b98df8a1130bac14e901f2029335e1808cd69c130b2c14a8e090291421e2ba836d0ace1672842c1b30b39420e23d8774a1030604116907f83de3d5a83ec289045541ee23d8cd08eeb16943ba46a18d4205f283cc5c70b4141de1ab81990b3d17a61ae85e8a0eb00a41f780b8a0e718b42f650718ba6158a167c52d059e0522712c5771c4941be2b2862d0b3d1a6634c822ca04b105c812506d84f609cc0ca506b85f61a6a834c4cd085d419e09490658a2604fa831c377004a0d42830c04d008e3abe25784210aa115862d38eae893315842ad85eb0be20afc13d82f6892b12642a38494a0bf09d41088183039d41762a08154a0b70bec17f8beea0b313342165057878e1ae282ac4b5095a0d4a829c5450a9a0fea66cc42b19b20c4a30ac2dd0a721854344505187d60fcc826855106d60d4a827c3ef07614136182833b201a3b1428a832ca09715ec68b5049896218da823c4790855411629883fca087106c76150418362005401185690aee39d40ba8f05207f065416c82731d1d3f8e2b781749b1b008c00a8d8d04fa09dc7f181749e1f07a40ed4d8d808e3634787503d87160d4a7f2c5110ce1347e20c8d1f07a537be0118def04e63f92768c35d1da140ee1f18ed0a0730f8c76a50378ce217ca817c1e3205d3fb60fc81d31fd940d60ed81dd03ce078c819c1ff05ed40c62bb81b30ad209fc13c8feb9fd605d2817c1e70aee06cc2b481d31cea064400282d102ea09cc17b4fed83663dae2b486af83b2076c7f68f6b03fe09cc3574ffb83d23fea816c4150b8540ae2b48d8aa053407c3434d758ada35d27fdc1d903b63d947fd50278a36404a812c213015e0372811c4531f4940862a283d2a03f0b8480ec2d703b9406e25d84b70659406616c8fa8a02f0b847ee50158cba19842e686729ffb00742b78ffca02712fc7f38670a02314f416e86848f7f1efc1d8500f8a5e154425784ad065940366c38537065a12b42a847bf803a15bc3df83b31d8a12d4298850d1add402e1d88d0906a20d547e4c52f1f9140261dd8310a00f3d941034ffb803207a47898ff11ff605da357c2b305ed19963578664a00b13242165003800a3ff60ed81d902e63fde0bb8ff705663ff27fdc2b31ff5400614f812e9fff076c0ec8ffd85a63fee10882f69ff3147409f4ff782ee09ec0b94ff5802a07040ba4ff386c20c427f8c1e900323c4c13d81769f2700ac7c94fef802a06c40b982bb02e93fb60d9857702e63fae00281949fd300ac1aa4fe78572076a38ac2b303b51bfe37f87149fcb3c140d88fe38aae06527f0c41107f537be00a8dee9fbf33fc00c808902de10740d880de8b230a0c2c881d09fbb14f43444fdb804606e40c74ec18afa3b027e2c4c91f89011625e80449fb315dc7134fd789ce38e27eac1dd056a07627e9c53d0d0d3f4614b81290582076a7e7cfc30a3e04b27e6c1bd1dad3f2e33b86049f9312bc6c74fc787be0eaa7e2c3ab1a1f343c2174fc3853e197433081db0b9a35da7e0c29903b53efe15b811f02793ef61e2836b0aa13ee62be802b1f713eee0ec82d104ea3eba7dcc19304ea07741688fb19f6207727dbc53b02a93ed60ff81d49f6707ac0ed4fb183b23ebe10b82b505ed3eb60d985770b3d3eae0c78fa985a207727d3c1e303b13e8e0138fa29f4b3e7c18a4fa3840202da7d0c3b706293e7e66c842c9f3b11e46774f9b833e05f47ccce410dd93e5e20a8f95842a17227c9c57d06a13e462a9868e9f1f107c2e14f8d8a76053a7c5c0f506721b1c39e4f89895a3e1e29b85509f0b0b5429a812502a13e0e2d484cf0755367610c8d9c9f030bfc651474784a21d1a7bfc0cd002633847bec0831ef70b0409e4f7981c23dde10981d89eeb18346eb4f73896218ea7b8c53905ba18543424f6f83ba076415a821903d912fe1618670850b12fc14281049edb08840704eff834a163477f817e9ed715a40b84f6986fa167a7b3c4e707653d960ec82d303b53d8e287851508893d8604480830432037a6c1c6b71a4e02946c180f4848706ec12c81948483090c17882409ebf050c12a88a69b33130c6cc4f5d876e3d6e1ea83b09eb306640bd4f57851207727aac2511e7d3d4e029869a9aaf355c1894f5187aa368a7a7c2fb0d393d3600d83ce8e531ca418a4f4b819a01227a4c3970d393d1e14f81da9e130eac1ea8f0906a93d160098e929e8709441144f4186ae368a64ccc991c293cfe11687071906333277cc0591df13cf635b80a299c3004c6704f3b9966057a79cc4cb08593cde02e83aa87ff0ffc3c64f3588a60c4a799c02b03293cc677085fe9e5f32dc796ccab04513cae1ad85e89e53) (ReplayFast.packedGroup 6 0x14d405c51e1899a169466b51df9b0e3d2a8e9c00b23a5477623c8338a38f11e48e38af6a3b7077c05f8084a3b30f1c2b851d788a62b6a8eac4791bd1473e00591cea3a7033465491d181720b7c0a8519f88f20d6c71ad1c9233e1ccc1db8e34a39f08048b946978d2e411a8e6c4790996472e1ed8cee9a970c4c6a591c988f20cda8e3ccef0672130c39983b3193e0edc72b4103827a01fc0814075827a01d4081c513076503fe07f8103097a012a040c081010a147409e51c583ca076a8e1c5311d9145f62388fe89eeb00ac83181bd1dae06547ba917ca383169c3bf51bf8342067c46c51bda23615441f383b0a377156c77e51b994ca114c52f51b79a120ec4297850f09e546d651d8453146946ce1f6911a9bc302046f08088a2ef0d6c8bb446f895a11ba8d8c6ab0dd146be6df8160a35b09cc12251ab836e0bda8d4c54d07f90aee15d87149cab094472a4ee585f63b928d3c15f234b37146d14e558452358438381df190639540ec51a3999e10aa3c0c2fb0f010e4602e82fb22961a7439e87310721468639e8336a33f0ecc1d884c307aa10bc66f833294a729642298a529de70bbc17a81b71de546762a58496a2f3076c0ec8f65052e45e28cdc2e10c3146661f38550a2370f0c88d519787da12246bc4f7d87860ec420b8f7ca3270b448c9518f8ab2155c8c751958c4a32728c9c2d31d81464615b813ca31f120c82a8442a31b08440e84f879a12428c7c348a385ee0964451518b8a8a151c2374f458a9a153c23748b380460652451c1b90329226e45988a301d2226a452c535029d22760118f44911b223445280e71139223607680eb111946162219185088d461e16f8154a2fb0cec8be9186a313084c06f5187867638b42d051858a1a11ba8c1c3ad087d460624183731e29021e15a80869e5b066412381908dcf057c79686e6a2ff0b84343517d842a16828bdc5110cd945e60fc82f6a2ef0d7446c5175882e0ff28b9c55703ba07640c98197037640647d751718cea18628b7c6eb0e1a3a828b6c2351d4145ae2d385549f3f3e7c18951698e16459e397875922cb0c548b1d10f08594586374870b1d43057c0cc8ea10451457e5168453144d45762d28a8499fb1dfc375819f1c2a450467e515b8b4a2a027becf7d010945661ae8312a2af13641d951558dd2057a8a9c50d0a2a0eca8a8c1a12291453e23d914da2961d6c3bc514b80ba000a8a4c25702fe39ec6d35147a28e4434537514788a6280a744c2351d11451639d87591df70ce4769c3d51df51cb6769831288530c54395872d1916335419c8d990851450e0cf8e1502fa45060ef8f289f13139c7b38f891a1144fe28685509e930bec3948f4919ad44f63a88c9f062a0e546f5513b99661c146575123a24608a289cc02506ee0d4a89bcd2701e53d0e18a839708593cee11a8f4288db08a40cf8f3b0e0911ae236854b08d544d614f8660a267094484051318512091c11350238742408a1cac3950732430a897ca810b52298a896c4c90b52335a895c77f04a244a667a8cad224f41fc0c05125996632ac84a507da0fa076a891c2470c39448623882470c4618727d0c4c30e5e3e841d950c5a18a0c4a88fc1eb1f81447614984cd19a1446e1e48550a23308d476ec293099a3b7288bcfc91a1144562738f670792396a889c3b11a120edc2618fa4a223335c394910f89860edc1d9510d88a62822885c47908561d4c3a88c8b193e0c547ae8338a21334241d884c3076e408a883c8191db541462b790509947169c6514fdf83d23f7a6f5c3011bd53cc62d28f308d1b0bec3464dd980b63762882c2d902a943de28a90f69b1b06c46c6509d86064272826c56f2099403e181900ea01b0c0c8064fbd86d23ef2881c2fb1949356617d8d58a1df104487750ed8b9e43b286cc2fd00053e460298f909f5707fc7d54f79a16e3de27dccfb91d813da62b38f689f4f07e47d34f4b80263d2a71fc56b1c7d36a617e8da8a1af15cc86c50bb8ae6435a0e6c0272175072e0e682f50395423e1be908e848715cc1214f8380ba3e0a7d6c5691f591dbe012876e8e4f0b64393465785ae195a85cc2c121713fa62be8fe8a0c715d4831468585c61a1282ec2e320b93c562be8f14a0b70bf482d501b8606406a7bac4b11ee93db62118f6c897f146c25f4ec58ade3b122dfc5190b7d44062618471088d43fe1b08312a06706540cb81af035a40ca87ec04921f70a0408150f9882e037287bc46721eb153c1e950f3860a15f42b1424585660912878c235141143be2a6854f08260cac194856b08d134de1e38d37023a0eca876c4610886001c69650eb87c607d467944f985de0bd412e44f789f2151427b50e988fe0cda873c26f0e3d43962ab83c10656438e20983b08caf195c870c5330d0d1d762d3869c88af03ec22b875d0d95437e2bd85629fbb197c32e85d11fb943761ea8f80a1b7174c2468446a1b315943168598a1af1594316859a9a1f343c1d450d58ce6197a869c5cd0cc143461e3801b1e320ecc82790cf8c3e0caa866c5d509ce34247ee8660a197002c2738f67087e1454864d0550aa1431e18790c58e561cb46458cd51b4636642164dd1841e07b2555cdd115553dee2898f7aa1871a5c21650c186020bec493503da15a40f285fc55f192942f636a81149c0b0bf41ad8e04a17708040c950b980fe))) (q (q (ReplayFast.packedGroup 6 0x2a442f491731b8e2a228b9d0391dd62a52894c2512251371e17e800b239e45cc50381ef1b8d3f7e23f80f48bd32a742f48a8a9bdf33fc10981e9000e081c6f08fdf1bde0aec11f512985fa42ae894877ea07308d484a45e9846a17a2214c42915dd395e11a90aa9cab2bc4395c2351ca9040e2768d0881ab03542b68b730ada45d408183b701c603548f29039140e3eec8ef8e570e56320c2b68b63122248961288e52a3cb15b48d3c565173545d62b680d508522e52081c33107660ec42c9810309ba022c8ba40d581aa2b2a7bec059245517a6775909481ab0354071856d08520cc48d383b3076217a426e84d31ef9469e76883b71cae1cbc90d90391523469c50340d5885230242b6833101aa022c2c983b71f763b4472b872f0852486c5eb40d59da210a45038c0906b648942148a91066203541db903881ab0ecc1d8807523ca139406a83fc8c5f15642ab862f0c2d47a6128846ca3bf47a48ef522d86ba23ba8efcd0907e20f242ac800b2236116c21f84b323bd48ae64b914100a148a602c869c9efb001c7be522781c6318a7afc47f1ebd489602c87670d1a1cf47adc3b71eb6368a84ac6e90e164252911c35b0e7a1cc4910cda31eba395a90fc45b087d44967b384e7076e4492044c00707920ecc28980889dd70bf4775521588ee094c90a817ea43b0f8c8ee521b83421ba437a921982ba450478352178ece40ea356c18103de36ba214c6ad0ade10a2356c4250662001c2148f19078e0ecc3568531011647ea90ad1450de9484e1238f8aa41306849045211832e09d40c9516388f24512863c1ef0cea16da705ce0b0e0d10a62148acaa14b0a4c8524acda18e2b342b38af8a18f15942b58ac88ecf0bf485a46cb8ece1b2a6a4c56d0ad231c2214d16307620edc6a4835b0852483c22990c6a41f15b457f5163885215b46a4835b07aa368c39c8cd50e66327c57f845322c60c3a6a4c42919bf15a457b446b88a62be2214c33108d6022c66f8d4908514826128817ea40b03dc0794429876e11e49018428a4030bf488451db86b63b3e76791c884d7150c07880f50d4e09aa8e3c259032d09ae13580faa213000c81dc73d0eb63bea6a4c5650662352423548b588f222d48e44d49876e40ec1ad8af699530f8c6d1446b8b26281c554846b0aca44246848d49238e002c6544d498aca0edc57b91a706221cac64181a11e0e45046a44ca9819a32a405c812305be14d40a851c786ba0d6c4a951098aca44228d3cfbb157544261ea91c69f77155c7cfc2011b6607347dd8d809da3159457b446b9552164c2358ed122122bfa768c3b707aa3b444ad8453046a0c543988b2d8dd61c3484a4593940e0ec41ea86ad0b2615942b585e916e6481408180bf015e24ac8ed835f182117a62b283b107aa17a49028103017e02bc596835d23b52cb61d883d512a60d6c5968da29e83064c0cb827503a12cb617e8c8b24121df22f4c56507620f5417e9205172a3d9c90585e905fa3cac48745938d5a281c1d883d507660bf4003846b1f3e3d04900920f0b2631ac21a8103017e02bc8ed835706be0ca4609459387620f541d982fd000e469c0718f67086a040c05f80af23b60d5c1af8329165a164c60b51db8016155c6d187330d5232cc01d91db033206a40c98ab8a34f08d48d38c62a41f159c60c8567241a038c7b38b2f183a164e2d28592a41b159c60452019f3e0ecc1d8920107aa001c5ca8f67086a0bf42b8832906ae368c645877d241716945d352018b0248027a0c2fd0766244490583b107aa0bf4003857124121df464588ed086a3d02905c567124e24b490480e31ece32c447e829312613e7e1d883d505fa2aa47cf835d1b461ccc3548cb323b60ec41ea835d1b461ccc354800b0aae040c05f80af007606640c98aba9f3f48241d88103015e3e7c4ad52098b4a252c7b3895c9f3f08d400585571e5e091c128819711c91ab67cf8a070aca481455486ad11e1481e10081d8a40b03340814f9f88d62aa44788f9f0ace1ab61d883d502062bdc05f835f03521ab27cfcf9f15953d067a08328a4032dcc2b38b9aa3b7001c0cf8e1523b600ea7cfc3b3098648047cf920388a62bfa900c35d11e12aae1858aaa99a31d4c66891ff9a4e47f608580f4a34f06a41af91a6823b09546b34075800e0ecc1d88103082e037c7b082f3023a01d2898c1db22620652892cd0907aa3b52855ccb7224a17d269bc5651409337e1d883b30a6245d408148b599be10ba081c00723ca021404182c10205164e1498cb088d7002c00390ab01c6281c0668d3723ca0edc8ec8593024634241ea83f122360e0c259804b033211ac56a8b7f15b608d456191d71ab111ae2358aef048247f457f88b508a62b2a45ac479046a22d28fecaab23a9048e00583ad024602e28f2c0070766047404150ab940e156406691e523b203942c991e91a120fc4855911aa3d30eb48f451fba1de0ff28fccf19078e0ecc298800723f13df67be83fc8f771c343dd51f989a610d47be855106fe42822c9c00b000e164a8f2c0cd000e0ecc8f28f7ea3ef138c1fe51f5835247ce34d9154a3e30d742298d4aa1f70334005800721f547be1ae8da2a3db114c861c4cb00ba430a87dcf4b21f6012a8f5c5450a9a0fd207fc0ff008d47a600591e2a3cf06840d4891ca3cb144c0414d139a26197a8f1c0cd23a6) (ReplayFast.packedGroup 6 0x4a9e80585e98bd23ee2734c75b0e6239a2952c72f0eb239a67348312a4ff0fb41f3927ea54711ec6f552a184a2333294fcd0925160ec294ec2fb24514a6e33185eea5330434217529796fa15945c052958c060c440ef858902b94a4e0d0825124121bb43798cb319560574948cdc104594a3e30e928d85ba3f4a945c3ad1f263f247f4528988e24a1e12a8fcaa50b0dcc941c48706a54a0682783ef1f26445c7f4527fa4fe13b426d86870aa218be243862ea4ff0fb41d9911b090e18bc7e98f47053e49be85c812c9b3f367c934524b87c6289272ec2790c7934ee16a8150873b068472e439188f20e720adcbcb0aca2f3a03ac39102b601d493a85a7249615bc1c8926f00ea056c93a8d3b00ba3c8a93ec2510d3648ea925c0750722056c93a926f172a038c925927b80ba0bf43ae5279962a038c5c952778286288293acbff0ade2e2a1cec2fd0aaa1cec3ac91dd085e0e7434e51d18996169c66b4d3b9812038c597415b872249cc0ad8acb241a330455d415ba4de47440ab927524b648340ad86bb0e963eec50385a71a7549d61c88acaa4e72b2c2b38af6a4e3041c072512988f2094489490810e7a1d6c8ee839b085d49be23c91d11c6738cc17e916aa4db1a44904526b9c1608b2934c4790ef1499e55b80e31515499611a8b2c9a7701742ab800b000e0f740a183a7014202941db80bf03de07640ee8fd5032e064c10b81ed04ea34ec0414d1b820e346a0adc2350aae002c374870b02b632ba931c0f5021e08b2930d26118a2159c60052618aca15ac5fe5227a44e2a4a92fc4531bd510a621485690ada314292ec35b2391496e57780e31529469e5ca8d4981c62c5a5d1cd49174544f65ee856517c52e8e8d38ba2872344f492d835b23a22bbc07183911529496e768807515ca0bf45778af701c615a454a8aa900ba48ba89ed1d1227a0d6c23c88b519220e84702513d9da2474422982fd08f244f48235253979a3eec5314c9185fa32448e451d180ea2b9279cc4531e713b363a6856099bf0bf47664429971a15945c4408995ce1594571407599be0224071842900ea47449258055135a15bc4e2524ba4962c5a8e8ccdf00ea477c03a808901c6337c8e88569133e2d2c029922324a649661289080a49b2a248fcc0551301420667a870d2101337e66f84292491337e92e8cdf23a310a45544f7d883a33fe8e880ba822b050c67381130dae0a2408a81dd098633fa044cf7d011247e27efc1431fbd0226044856f18113df692c925f00a6496c7be870b0dea0224899924ca4bf496c92ec2fd0006488a92dc08923f2495e2b48c62a3f310a40448b94a3cb03dc8f250959efa486a5edc53f02a110a617e8bdb01c642548fc8429198240e434d805500a6494a917c69b207110a6214920d8ad62bfa214c429159547e684a82fd00ea10a45ed80e323f2330411a899f01aa48bc4db51f9930a15ac4c8509597b6038c21482fd212a2b3481c869b00aa014c8fc8567169547e639591f8a12b10a403a89c50ace27a25edd257241a330492c823502ae022403a82fd212a2cb434d877f00a603949218a6d1f7616945ed5259811201d44f1520d88520224906856718c548369068c06a4af0224214925598d615ac604524fa49e302c2b38c64a49f15942b58c06a3cb0d5c0264e55a49e2bc2214c42923ca395407182fd20721a6c02a805313ee3eec3958a8a9cab479421480892072176417e869b00a63954926ca031f762ada8f2c08900ea49342148075207247944cf524d81c6278a214c2fd249a3b447be92230006014c214525393ee3eec5454ed19da22bfa928c69b2129493e2b28c62a49b01d44c7524b8ade2cba924caa9248f15bc565524580a6283a921c5591e8e0a7c6d784ed1ba24906161865ea46f114c823523580aa000a8ecd22b22151a5e17e8696811302248ec8569246d02268ec80890ad248d2919c21d21f148c62b6855909da3d1c14f83b303ce344a8ecd233246215bc920923f23b147e658e8fbb142547662b791f900a64762920c075138948de91b923fa2c648f6128923b8dea1c2c840523996163eec5075237811247e40298a9d1f7627e291ac075135948ce918856d218b2bdc1ad9203218948c60448aa8a45f3eec4bb4ef18e66130c64f8ef10765172610d85c8a457114c4c850a582864292887d10f0ead488666e80031cdb0edc3ad8e6d076548060ec81670325056e1148289048e076c0ca81df0332056a8fcc4792401479603a82fd0d36477e02a898ea3b7015434d51d993fa3eec5584089811215ac2b3807508f2458c900903913222be4029921b14123eec55e4089811215948b1903915fd022604483b30762130c1ea8f9c81132bdc1db808922c610a22c9d0a307a510a690d8a90811301d423c920100a6476c4c24075811215bc2b58567078e164c045842901c647e403a4cc19e76330490451cf8d6e02828bac2511761164e19891d90b2545ce2738d089efb0d6c39d872f2441372623f82551f1533fe68485e983de0f5402840d59efa01640a183d5194a325c68486d503be130c0ed82890231022621480d50bd207a404480e31e1e46440ec8f651bde07a40ec808901c63c3c8c88cff04263d942b480071f7603340578d0909ce0a8417882bb039e05ba2f4c42901aa17a42b84dc785fa37222f4caff01c617a43958aa88bd3)) (q (ReplayFast.packedGroup 6 0x1c55488f125de39fc55d528d8af24a3288cc4532231437623890dd06a94cce2298cd6a6631694560532f8e5e43fa996c579001e345a995c4b708cd4ca613c8f72a64f33d43759218a64b3bd40ea525384aa494a7e7c29f09da3f3c7ee4bd984a209545ec5323a62e1dfa738ce71085d4c861498e94a63f2bcc0718a98a5334a6470e530d80b2050c9868ce69b7f36fc0ae531da63a4a8a323c47b04a633243bf8555196e3cbc34e86c719ea1d643d382331c3a383421786050a5202643238e08a63b3cbc64e84491ba91c5e26887170529443e17d910f0d194c6e1b986330b314c662668293257301640a192b919cd4c5e38686eb00163a82947d28f0c2d435e31690d70b3e087c71653159ff626e2989c75924754c4670e8e0d0132000a987c44f08961c926eac6231ba94c3636180f4a61732dc3d38fcaa6133fec4b547af88a61eba462cffb118940f6856903d0a8e0fea78fc2471e3d4c1e23d91a31d294c162e593038c5a17c2980c3ef222e413a97fc1e902ed4bf63168616a5f7133c1d452eb80c64baa97cc3710b8d4bde17b909b25eb0a6c0ea52f3852e07ac0ea52f1801e389a977cfef1db206c4782819502ea083c16c92eda0da0bda975c00705f639fa974c5d31b6140fe73a81b302ea40fc0b952e7a0da3a3a972cffb13654b8e16e825ca51b187430b928d06a939fe3778e7ea5c30b5c34452dd8a360f4a96cc2011f7139fe1288f2f1cfe05fa967c25324754b1e2f985eb04fe3dca962d153087d4ade21d8562a55705d49558194a52f0a4c76f525384a22c92921c66324853d6611781ef1eb205d2921c22f0be548e61288c9aa45f2e5c0718b18a403114c9665131a52e15b42b48c38a1fb0bec861503983be3d1a7e9c2e11fa5408e515856d14f93c7e144822c88ab2d942b28b60826f06640ef913080c7018c967408985f649f2031c13708aa022487e80e300c60bec78f8da724713c7e09b84550b4e04dc22a86a580ba3d3a044c08905f604dc22a8abb24b63eec352805d140e07bc8b5814307be3c7a6d3c05b0eb904de04482fb026e496c02e927c998b09446f341378112155c005925b026e2b94805805902860f5491e86bb03ea02923b0c1e91b2e3c3a36bc5a518dd1a6612886988d4f0d843464455957643f496786a7026e038c17d845515291a9e0318aa88d4b155c005920088ab050c02c85570016339c34786d719564adc0b381db03b20a240f78e950232014426183d506aa342408ac48d15d1018e0318235022a0bec0319023071e1a9422a805d2486494a352c063046a1a9408a82fb071e4b62352c08900ea40e40718b3a88ab0bec917438f80b248ba08ac2511ad6077c0ed81d9051207bc6624063a046018c967811500ba016409bca07258a2b9208ac2fb0d36486c76840639576408c96780631f76281a06ac5511c8e117c21f406380b20bec3458cb30d1e050c2ab8ed100c62b9406a81df02ba066495b8aba81ab016417d8ce70dae050c0ed81d9051207bc08c8051071e0e6c6d3406385f601646528d0b19ce1b0c3458cb30286022406a92c7022a04dc118823325ba141c22a87610d4a1a9c0318dcf02ba03ec0d380ef049a0ba2031c1df00c607640f7809ea56f002c0ca8193048e4ada96fc48d06a904de02c82fb19ce1b0c0a1808901aa4b1c08a823325ba141c22a81370dba1d8296ec49d094a03c296cc07517823eec52b52d787e60fac2a852b1891e0fcc1aa45e98bd24a7a907cc832541432e005855706aa42b42ac90ca8f671cbc3a587b30621432e1f690caa1fb0224577503980ea30ca811c08924b53d0e39787591e852a4687e804a8113022496c92cf2072483c95882fb00062a441ca902295234b5c54882fb225540e681c92d8a5b7054405b52d9a59e4b6c95892d71552281c93292d91da14b6e96b84531da22aa450392d99f764a4c55d52d781124b5602d811b85f61d72044c08915ca4b3c9628a07259e40e495882fb0006014c212811b01c94b4e27683b282374b142b6811b131d40e62b69202914707e44514089a59e40e49218b8b259e40e49218088a433068490c527fa2820572044d2532526022422992652561490e9628a06a0732b9481c8aa8a26b405c89a5039a59e49fc81c9167248544d62769134a487486c18585810ae20bec9215039a2ce40e4768527fa5a6160493f52d388a63b4293fd2cf06160bec2b88af72526490e04584250aae002c0728abb20163ee41f681ff02aa49fc4c7924300a63bbc581527f801607bc2ab900b07aa49fc580901708f64b4c3ac842f09860ecc1e48fc316060ffe2d283fea5a7156438587951d2a1e341448b0309da1982968c25117814b3e03a8ad8a59b459c81c52cb80aa25c2964c1df03de3c0a451c1ff11454b1e17d80590286339c66e86d7076e0ecc1d884c307aa046483f8050a58b155c00592a89cdb016417d90b51cda3372961d2af09c613648de52c1a0ba04b27bacf7522714afe02c868ca57b0bec66e52bb823203b411652b98dae046295bc1ef1b054ad656d856515ad34de69b8a089b4f155c005805b1cc1365e0ec82891b2d1ebe23d82550f5e369a959c7590f514ac62ab800b1cd14abe68491b307654ab6243837506a534860a18d209bdf189423d8c9c9a433484216411b83d23c3c7b281d9023637ba955c247045e3cba954c3ef2015) (q (ReplayFast.packedGroup 6 0x13443b2869e9acb173489a4cf985f62e02668c6c31877043c07a4b8188f209549aa8aab022204347058e94955711e4668842e8f5b47fc3a9477b8be617ac117862304523594301467d978a15dc61d46479786310423d8255260e4c341448d8114b10e665c08ffb13a50e4e3888294859f2aac1678aaf255611e41c98ac107322aac031800f0016001c57e85771d5240fc6bd91f1160d0e4e55582cf155e4aac23c8063000e0bec1288e311cfe48ec39d875923ba10bc1ea839f0986342457542cf9556346c3238ac1255611e4031800f05f60e4c229844b160e437c167839986b638146488ecf116a0edc1cc84c307662baa167cb09059e2c2423c85a715d6451412a870b0f523a5411486050c060a94118867d0c561b7e3bd8294859f095423c877d0d3a3cbc64e8c8b1a4e1e8c118862b23ba03d430287ad01361b7c1674647a55611e45558d1b05f6094498b8afd19f215cc58486472476420439d87ab23ba16c4302531786b6068437b4cf99556018c00785630726114c58385cb16124aac128847900c648ec8408cf90e761eac0cc91c90c060d5c311859e87274aac23c8aab0d2e47543c9910b07262baa955caab271939f61288e7ca25712b430e420584b608140cb4d999f560bda555c39705f62aac7a7931695573664031800f2256437c2bd839708f2018c005800705f63d3c70285551bd61cec2298aab23924aac977835d03662552895c39708f2003c17d8f4f1c0a44ac55c8d7b1d0a37aa988c6c719ea4c426ccd393072e0bec6cc85a5262f11e41c885550e761d648ee842f07aa130c6848ae904aa4c2a6ccc39700c6003c86f857b0b4a11e417d83910aaa1dfc39d8759262e47742178d9915cd4e561ab91c8a7270e5c23c82fb0c9216941c88555228a2ad29adc59f1acf087c2e34397872e2b62324c2fb26b5191623d842f0c9219146b3822ca07f40fc9778958a72311dc215537d97424df4518538f8e621d6c8b24e3184a238c29c6c397187d3116083870d216a29749bb8d810af60a2474a8c448eeb11dc3ba5315a62a2d9a9c5c5cb1b6148d617d9234a71315dc81f53878892490a9c2c5cb0c5a17aa9c1cffb13a94e062248cb7248732ac3dc924304553aa62bb8ea8a6ff06640c75243a486193a9bec57726ed437e2e590dea6ef08047ea93769bcb36cc0e690191bc94dee8b58c2aa6f34d3c5c1507b84aa41ea9bbcd811b660b4415051cb88f213248e55375899a132c617478f87b61e3a9b9c577037a07329b8c4cd185d364e80f8d92967b2cf48618c2ca6df16946224397884a0e5a9b6d22126ce01644bd5135a26a36ba90ccc83196648629b5c17f0dea4a6694c869aa6d319dc32552b388f64aca9b3c05524430bec9104f3789963cda9b2c21d01bd4d8e29c8680a6c3172c316928ca567095c9594e6f89961d6c3a68e6f1e6d4d7e17d9344a69b0fbc0814d979b2e076a9a5c7bb0ca13ade0cc8eb6a66b0bec8ed527183de330a893d271072e496a65fc22f033232fa718c06305f6001c7188ce69e87449c65c4e8b946234e45164397a66a0e5c7a18575269633e40d08af699f34d3465c828903b607740ef81ef02ba33e4745534d8e0e1c146418cb324fe3a2a6dfc6eb1b7d45568b39154a53311ec94c42e385c61a227a1d33505f63d0c23d934d26aa48f494cc6c50eb24a629a6cf43266a0e5c23d825305f6191c91e8759085e4d3432286490c0a359465c534d9606018c7a1839723464d329aec5a518c14d6602c934785261a627a1d3351e860e5c03182fb26b24d1c9adc5a522551de62d48778a34711ec22991a31c414a563d18cb3193e4a5299ad33515754cae2f985ed22a64caa9acc00b08a608d49abcb2d1cd14d5623d825519ce1d5c3618cab01ea043c74a535384aa1a7465681111e494cd617d93352696095423d930aa6a316ec2de867b0cf21c9299acb030afa4cd41cb5347960a4d1c584534f84aa11ec88e4397872e2aa299ad33500c64d3600785630b9a2bfa9a5cf4316014d2602c8ca2a617169498545b98b7216d298ec47b04aa4c729a3c00f1a714d162d38778a66b002c22993171cd10e5e7a18397266a48f43ac8b0108f610bc2618d0907de4d1299ad3350afa2aea99ac39700164aa499a934584a2018c17d8007140e4a840fa86f319d632ac14482291e1e08bc0ba8199131e014c3a35335872e2aec005900b07da3d0c9548fb903fe405c0aa80e5020e3f3c7a78fb903fe018c7fd800b1f4e0bec0038a070efe4aac00181af00a640d417b8297133d4bae1298ccc991f323c6664397872e2b926c1c1431b050e5e2d383969c6332ac7188746872f4bac1cb52b389923f2c959842e872f0e5c55d4ccf852641646678cb88ef315543ac8778872f018c7a1857d1d522bdc7a1857d02ae2b9417d85550e5e4cd45808f2506c20e5c83550dd82221a721cbc39706213aa600580071d511de63bc84cb00ba43729a1c5a5122d4cfe99f8c48a68316945c8533f8b5231ba99ec05500b225ca7a1d2711e8504660a181189e873d0c92d50fd88a643f299dc5a70b4a316a99ccba71ff627ca99bc2fb2206339c3ab92bb8daa32ac95d4b558b4a2d5298bc235262d3d3e2d28b029e873d0c2d280630af2003c2b185d116053d0e2bc8063001e158c2e58f4f1e86480c8884f4385f62b949018f4322d54cd603182fb0016) (ReplayFast.packedGroup 6 0x2f1c695c293260d311612890dd26de333c56f4ba3822e178c6229201174615a421285d71b61311608b85e321fa2b4a5d1d3791709178e620934f1885045e5d185e30ba2045c316856500ba15cc17d8c4497472e8c08b857305f6429401593449747178c08b82fb174618b42b285d10ae645348618471089234ac30e93030cfe09cc12e4ba38bc6045c17d90a5224247b418285730b022e8c68b512185f647b418285730b020bec8a684712272256c79c913d1a2d3ce602e82fb1e71429608b8c9b85f6475c861464d85f6017464d45e3822e178c326857300560c1417d877921fa2c1c2b290de8c9b045c265805d05f643f439585650b96430c22493030c9a08bc6628ac08e571cac5834c45a1861124981822f20d631148a64f5980ba0bec3958beb229a11c489c89611e73067c3a3472b89960174395464d8b521932327cf390eb61c34968822d052630fa326c5650526193a2f1c573022e017426585e321fa3d6431685cb0aca0bec3268449260608bc8a6869b188b11c438591228c9b1594326842d188a1d6a7accc430e570a4c99b45e380ba0bec87e84550aca172c265805d21861124981822f198a2f1c14985a90c9d115662193471785045e08b84550e56178c7ac85691545416600a8174a07f00ac229823522de39a22f1c5d10ae63d642b282fb15ce114c932875b0f4239a42f180290e161a6c7f7c059140d3d661828d8a9dbb002400693889bbb094468b80091d5239d499a82890dea1c2c0ee8f590451178e22982350bc610ac89082288eab073410082051f611cae08b8455185117a63958bba88ab37743aa85650ad215cc21282fb0a163b7422a802b250a3fbc2f4915e88ab17442b990591dba15cc28585650ad2160417d8fef08a640fc22a4fef9cda4b0c7f74edd8ae6174476e802b04864a1494f8fb907da0f9c0fc81ff0aa20bdc26c8fc10532490282cc54f090e0dcc318861d09f2406412e85c704ea168276ec5730a1615942c082fb1dba114c89e903f94fa0164907868e9dbb39b49668a7c9bbb16043aa85691bba114c95a4ddda56a4b345bf4755860e362a36fc4251a120ec48db84c3076e0d3421683571bba1d42326c62d0b960a4c266857320b23b743aa875b045e340c38686df045a198c12391710c991e0614990590f021d6c386822d04a2287c88c8a3a9ceb0bec157c0550d31056e3ad870d25a208b208bc15b022e316c2b285690ae6041c21287bb207e39d4015857305f60abc22992a715090abe2b982aea07f15cc6218453055d39d61f791b71b951eee81f875b0e6245942298c7a82b70a4c08b85690ae6160417d85a51dbe1eec0ad8565020e4ddc73a908188a62b9a73ac78114c5056e0ad911916b91eee2b285690ae61eec73a92810526133417d908123c139d68eb91e08f770bec14985a51dbe1eec2858d2185f60a4c2d28edf099a10948f08e75236a11c402c90a48f772d6c88c8bc28f030a4c26680591a41045e08b84530f021eec8b18c2f18be0c1486f5163860e437c58347bb8f7630bc62f83051af51eee2b987bb0ae636c428585cb17d62a14885c059254241ac37a47bba716310a3c0c11708a6112426682930b4a1e04573864f8b964c0c9c2822f0cc608ac3dd864e8f03442c3c05145860e35a2885c293099a15cc08382fb1b624ddc2e59081a5724432839c05512f11e0617d82930b4a3b7c26684490ae61e042388e750b9618b4981861d0c2e09cc9714e7588a610945e18dcb236a016499b47818b4a13343c04dcb87de372a682ca3f07de2f1a08bce752102341457585a5022d34162b98d050b4a0aba682c573022e0abe083937720e5045e23a8473099a0a4c82c8edd1a0a1d543a8875b055e1b5464f870d045a03b491a8116a1030bec84091e117a6094499d90dd99ae43746565081a3c215cc56f850b20e739b4506503f99ea1c34839850b1a522da49508a309a530bec59690b5046a2a12285c0292551045e08b850b062a0c4c2038d289ceb0bec21587590aaa16948408aeb08561d6c2b9830721be39d40839377207e482a840c42b0eb20bec2aa933b08561d6417d85550b4a42040ab936726714206183842b0eb61c346bd9073174e10ac3ad82fb0f262cb411a90b5076e413c5425073978e2e1479d8c429ceb41cc01582431cea3fb481a507385f631127f5d11d1dba091c1178feaa07f10ac3ad82fb165a42d48784fefa6ce25a236fc5cb20e516e62dc86de9d9f1cec7ad4eb7a1863162754cffb139538c65c48a2526e6242a352c5a70d49346e1ea8de88dbf322c6418da31d6e05f2292ccb3048e4dfc0ae4403840236040e681d9053a06ec7d7439b88ee094c1cbd08120750b3e3ad873108a64592166cfef03623c140f18d9884e30bec1cb840307362b947188525072e11e468d82cf0c7e442c8cf916308a6112c38587a91d52095474a86050c0608a416682710c560a9436f4ea9801e2bec5828fd9157d38c617d839708060e6c7188ae4873711e41cd839f07423e721cdcc9307361d5a718d23f072d14960078063059e100c8258d8b072e149455c919f0ecb169c55a4525801e018c16784031b160e5c12885250eca4974705d0810e791d962d38ae28a4b0e5c0078063059e362c8cf8af688070e5c23c8d1b059e18fc17d83911bd632dc2aa844f0896335439d842f23ba472429284030d3f))))) (q (q (q (ReplayFast.packedGroup 6 0x244c532496184d60bec08b8d9f022215dc23c8581005e41040de80231dae1eec0e68247261a44747188a69114625842b2862d2176167c20f8e811f81258617d8d9f155611e421291b914ca411c34b823503561d6a489c0591921131e26688b484d70c1c0888577022e11e46bd826b0ad241040d9902b039a258422991f11cda3fac470426b860e04446bd811708f230ec82583591f7609ac263845323e234aa263c913145a0d7402c910e84d711e4135835d1fde443a135ccd10896113c900847905f6237402c814319ce1d5c88786c3098e09aa61dc1110aee045c23c8581020e4ddc61d82470f76258422991f1240234ae73688ce92c3258402c88dd150a0cce1ae833320d1258617d8757221e13341ae896099a3480423c8e6d19b20d7446e4c3b820e0bec986911d26fa4804542411182220bec08b8aab17022afa555c2fb0219248631685cb0aca15cc36386eb0e1a057c7638199048e42ec2cf861d083e12bc1c341ab8d8e1bac386815f02c23b1c11582090492093414581aa92371cf48e448c585120752088c8c50b9615942b98db105f6045c0868d9f1569043623c825112362aac088810d24d5246e128847919ce1d5c6688698918b045c61d88c505f6367c23c892108a648dc8f886970ea61d6c79c891a92430bec69548c59876045c17d8f591242114c8f89367259a241c2b488c492430bec08b8f59187611e4490835d1c690cce3a987511916327c1998f759eba0c427acc47904a240ec363870d1d8e000a79ccd270e1a0944763d1fd045930ee17d81171b3e0d6461d8ec700262622763c11706b230ec17d8d9f08f209c46958453246e1a5c3a987510eb601646938c83193e1c34932831306ae3b1c64a855b1e7239f49724f3980422d744d38251240a3d2a763ca33144a15a473e4d2b9b3e315a61dc2fb1b3e11e402a8ce70d2e1d5c3618453179e094461d8e7486b3045c13883071a56325408b8479242e281a135c35904d534ae23c801323b22e8e91a903a8ef31de43c0c56511650e662b49388822f045c23d825505f64c341cc8781060a15dc96c8ba30aca34e48ad935297470e643c092d9022e15dc17d847b04aa4c34015830504e200449aa80551746114c9838e6902161b1c07a4ba3884a25e400c8a2d228e43c49ab48b38aee3dd23bcc57720c644e41bb81bd0a6e167c2588492822f045c1cc85770f0200ac18282fb25b222cc2b28d3917461de498c8b088ef3299c3bc8a86974700ac17d92a7141522ce08b83990f024b64015857705f622cc5d190b51cd2114c5824ba385f6299c8f68a8291671e041cc802b0aee045c17d92a70aee142c5418453207e3ee49b68a2f1fda3c3a453c3071fb11eee2bb81bd11651e061cc8117020e0bec3c0847b04aa4c3488e88a70f7645346178a51080715dc20147bb8aee0c1c71387ba914f0bec23d825526aa191c22993070f5a10aa323c17905f6475c32347bba6ee29721ccc399022e1eec2ba83050aca0bec69c88a708f6095488e930d0e5628fc285914f17a5229e2b283050aea34e417d88a717da133414992b9147a00a4285877917a1229e2b283050aea34e413888a7174634ac75bc30505f61a6473a805d00b227745c78a670032329a5d1c2fb1746067c75b8c6100ba1d1a75bc2fb05261a6402e8ae8974715d45d1896318c244e4238914c974709442ba8293223a1a64238805d22722512453c2510aca0c142ba8d3905f6142c41e84712272229c5d18d211a570a4c5844d2185f61a6473a8059145e3fec4bd4ba3967a08b4144829303b62a1c0ef805919312cf60cf87070e0a320c659817b22823852453c96326b2237a41ed11d261a2a1a3ddc2fb0f021cac5e04781822e30f22f1c45322d23cea1ccc5e30732114c08b82fb0f7611ec12a91a3260e10ac98687530eb6349c3c0883d114e15a491a90c325c9229e8a78b5c907b15d42858a388f77114c3dd883d05f63ada41ec5751cda142c51785691ff64db23ddc57508a60bec96687bb21862f423ddc23508a60bec79d8cc521861c3402c8e690052299a2f1c39908a6045c08382fb0bc62cf423d930708561d4c6938781229e2eea3c0c83d1c39178e2f1811707321e04212849508a6098c08382fb0f7611ec12a93070f260a241db83b309c63b1c453883d82164d523ddc117170615a49b393828f03114c64d91a3259a30b21ccc11707321e042c082fb0f762c1423d9355229a01545c689db08523fea3ddc57505f6142c582847b04aa4c3451685691ff641cc9aa47818aea0c1413882fb0f021eec23d8255229a20f45e7819f26d520f623d8255261a4d548a6805513b6299484689428f7715d417d8be918ba453479c84712272257a3c0c2fb0a162c1423d8255261a28ec395d299259d19f6706907f1d290e6608b82630b02109417d849518822f0c23d8255107a19f4898935500aa0e6233ec25508f609c417d935525324c3402a86f514b2274c0bf908d033e24e22f1c5e3022e2e8c33e857521fa114c18284250bae1cac3c085690ac51e065c78d2b17211cae2ba8db10a1639b42b48781146119f608b872b0f76178c2ba8425022e175c33e8c458ad236c25d1c1171746114c87e911923464b346304ba382ae178c2ba81171eb219f43ddcc5d269e317a33ec5e30aea142c69087ba8bc7045c2c082fb0bc6114c5d18c450cfa) (ReplayFast.packedGroup 6 0x158c083827100524ac400884050ec60e740ee8fd503b20a746ce92da880b0c14138802900220034185857102da07641cec1ef1a862f32147c00d15c5069e0d3828b8526316a0d3c2fb179a4cec76f415b85f6056c0d3805d09960a3c1448ca30515056e0ad811705f60e7402e8404873b2eec3958c2c82b7056c0d384cb2691069e08b8c2882b7056c08b82fb034e0a3c144828b9b02295a0d3c33314a1056e08b800d04e20bec0ad85570abe175c6138a5117760a2c5bc8ffb1aa6272c4998055034a1d1a0adc11702b6069c1ce84550baf0bec147828900ba07740f79239178111565bc8bbb0ada37721cec1a7022e1a946178b7917760a4c2b68e751d51069e08b81a705160bec147828900ba076c0ef839d17810a3e265805d229a329495d8ce685174a4c5dd41a7822e003417d8c27177e01741288699051207740f7864c82b7045c17d828b02b6069c229828f21862942147c2fb001a045c229828f04e2430c5bc8bbb04a237742ad8d531266394c64490fe851f430c61341a79856017434d937a82b7045c17d9375034e114c216864f185e0a4c0ad428b822e0a2c64d85e88517045c64d8c2a834f30ac02e8454822f045c0d3828b0afa0bec147428b8afa142c50341a7834e0bec1458059080b4d5456e428b94ae045c14584050aba155c138830b228a08046c081d90512175c23d8255260e41ec22484c30ef60ecc851851b1a89175e0d38adc880b069c08b800d080a175c13891451b020a2432391d7260d191e6208b8308a600649b389d48baf045c0d392010c8d101652d8a550f5e2962145c1a7022e37944ff41a7822e069c17d828b0af60a3e01592a685170c1c015828b25020a3c2ec902321bd0a3e183827100220a3c02a89f900322592147c425228e4882145d2811fde4a042bd82fb0d16339c6598cab0d2e07bc503805107aa4a7a0d3c11706660a2c17d8117034e0a3c98c857b060e39b455091d70ec62b7a147c333060e1094511922114a615b486f41a7822e0ccc0d3828b80b2295a0d3c117066615ec17d85d7244232943458ce71a1632cc655869703de295c0a18051013e0f542028d0909864ae43ab8289051e0a2c23a81db03be057464b826d034e4c3a34bc1dd03b20a240ef822d1e5a05722ebc00d15ad0cce2bd80270402471c3aa4117822e0ccc2eb800d0d2e1b7c3a8805900aa28dc50f8a3d26121ebc2b68a3a8dbf1a5c1f7850b1a12155c261875100aa1b7c98a46978d2e20f43a8c2fb26aa2afa34bc3ef1a12130c34b8abf0dbf11ec12a907b0f5a10ba34bc3ef1a12130c82783b7001a0bec34b8abf08f6095483d842f05121d4c3a8929503b51a5e9aa8bde8baf2f04199c117001a09c417d872b06660bec39582510d2e155c28585d724fa1b7c6cb469785f61cac13885d70d2e348414481db24fa1b7e02c8055145e07a44bd469784a20c1c014904f002249f46cb805500fa27c22ebc2fb0e56094400682710bae49f46cb805903be0d6453c45d784a2175c02a927c8baf0c1c014904f0022365c03e81df13d60d660d08cba86670bec128927d1b2e016402a8a5b13aa0d640f48b82822f175c2bc81170a161a5c1998b630ada28e47428e6c822f1a5c2eb8579060e041c17d850b1b62345c2e5811708a61b7c73691e11a091a5e2eb833304a215e417d850b24fa365c02c8055145607a44bb45d79782094419982fb24fa365c02a8b7f03d22742199c3330bae1a5c55d483d80b228e234bc2510aae003417d850b24fa016453a84c7a41206843798cbb19564a42199c3330ba2131c2ebcbc1001a09c417d927d00b2015452b835984a20c1c2eb822d0512076c0ee81df03de32ec781819f06b1175e1288707167a320c9048359939e423449b43338666172c1ac84c78af236c21acc3330b960bec1ac8bc7099a0a4c2d2938123c10d6617d82511ac630fa199c3330af20bec900850b022e0d6493e805922b90d6617d83591a521dfa1acc2fb252d0cce00692011786310c61c8251052649b2135cb8f0e562d720d5c3770b3d045e5f593191475044620f8e80801b003417d81171b3e2e04574800d05f6045c5c081110aee11e408381ab114e4ddc41e82470f7609ac02c8a870666237a135c2fb0eae443c266835d12c506ae00682fb022e2e040888359035609ac02c840311be47c4541426b88f21a5c887845306ba257a0d5c00d022215dc21285d7188a30ea006c26b05f6045c6cf811112c206ac2b285cb001a0d746a58449270a4c0c15f84991226280476e93192096131a489c1110356159408b82fb04d62584006835d1a9611249c285cb26060afc24c8d9f1236244c512491b83561594088811705f609ac4b0800d06ba352c22485cb260608bc23c833106164944490891a898f367c4898a68893315dc0e68027040a06ec8d5400d8c5a172c2b28d9f0aee11e426389471a2e003420188d500b24c3434b8247089218640ca867f036e1262263d319223a3c4446a41ab92c209ac17d81171b3e04440d58fbb19a23eec17d8d9f128629941ae89128357258413582fb022e367c0888577035606cc0e684c719a3114c8f8869700b22352263c577036607345328edd2632412c62f41ab92c209ac17d81171b3e16045558479098e114c91b91f10d2e1d6c48582350355131e4b0826b05f6045c6cf811112860d742638c5f0806)) (q (ReplayFast.packedGroup 6 0x9440168d9703be0d6417d90ab02f203ec03785570a1600e601c891081f7004c92689810b4a014c557934d13f101be128802d24761d643628d9703be0bec855826b071a0c1c2d280fb051207740f78f0303021bcc6558229054a01bc23d920b029215e45d241499a72345c5d440fb84a2350c11681ef0e0e320c729920911f236bc9a1402da47e00b207cd0a3011b14741e9402d805a2b62037c0fb089e10aa016c251247600b46cb81e704d609c4212830b05f6459c229806f0112142c1f7816d02d215742ba8d0915fe4cac54984ed1fc901be12890ab1b2e07a493e83070b4a023402989ef13e601bc4f4408da2b629d453e806f8aea1d8a016c251005a11e41cb402d80de2dfc0168005011a114c07c8575154d03e692c8e68811b09ac17d808d01f20bec0bc803924f903e628583ef0aae15742ba85791a122c545ce8b9f263a16942768ba0811b00b4002825104d609c417d838d060e2a9c2ba850b24b202343ad87ab0efe39a4227844b029211ec07c86450c0a180c29384d10eda1da438c86a30c560b9417382951e7d052693e864f00a6004c4c0408d945228242b2808c80df09442f4806e81f703d421782cb0a521c5a037c25104d60bec1c690ab1b2e49f40ef8d61197608cc118819b02b211d423985a502f6022c0a482891c1207740f781810dea1ad4362872f22ce03bc22785a301f61b24366805f0e460ef4188840d00dd05260458251045a33ac0a4870682f705e40bd828903ba083c10382c7052a1c4438e417b84a208b4675870703ea05260f98d2705d21b3c37080fb029203ba0acc25105f642ac202844b0b4a27c43ad8159085e130c68483ef15b1056612884050896113c6cb81df1976066c6b0823304d60bec0bc838d0eb61cc421784c307660edc1888159051207740f7820f0302081c37a82c70d8a0a54079871321cd0566128822d0d321c1c38587051a4e320c35a8cb301e603d40ac927f02f505661288179033a066c1b3840b081a05646b081df03b2076c16982070426085427c888682b303ec36686c9046605642d1875f00de051402f49f184a217a43638cf50e1a2cb407980f5045a08cc11882cb051203ec0ee86cf03de0ba40cd817a805b05e491f802c93ab15cc86b49cf9f9e040a451c57b114503562ea80d492e300a482842cd80460b324b0c2ff2381256e17f916a927b432c7eb492185fa1a6a48dc5771de5244e17f914a8eaf0c043ab48e185fa0cd245ac3071e1920f61838d168f5f008c97747ad8aea4c6a3c3c5d522291dee17a8d8c8eab42743da42058af608123a8c56527091c3e1848f0c8dbf15e495646cb8aea4a1234bc56b21d919260108f4a8bc7005c3c344558b9e38fa11bc5752271068e00980cd0042012a044c307194d00b634b85e3005e022401640f988f64c44859408d84a2283c5148a2d0aea35ec7458a2f08f63f2c3d487ab0d8a1d643868e1d085e175c116408984e20e740148089007309440178d97145607d49508ceb0dea0a2435581dd041e081c176901905be459c0e38453046e068c07c889f011a00e21c9c13105be081a11bc2fb04a242ac2d28d97001a07d49508ceb0de60a2465581dd0452083c10382a5046e0b1c1c9870e8167115427292ae805b00341388b0f073a00b40598649170902ce2768103053e02cc09846978bc6191e12885e9833e2cf4116828903ba076c0f781df1f3205ea2f1c6470bc62acc01288e48bc7191c2f185e9004a2442326c3731b1d17a65bf85e38c8e1934012802911de178c17d85750bd211ec327c25112b60c1c6bd8e2712c6169485545e98bc6094400682fb080a113c2258251060e17a42ba8a091af6389c46f930b11c11936323864d08f630dc2f1830715b635ec56e464d85f6003412885e3080a113c22582510c9a27fc2f4c251071a4a848558d970dea16940ef86c50eb2358407a80f3085e08c42f4464d860e008447f8937127235ec49d847b261624f46b281028c8f09c41ce45e98a52134436580fa8baf130c2b8c289028204c22afc4c30261115695784db237910169c78cd90f261b1c386840701e608a41378366873b0c1c008428f804e004408bc55f1f3d0036135811705f600341ad925d0e7a33e414788b5099642d4500833315d10a3e08b8479001a0d6c45a925d0e721b0c655926304a2132c1358ab4801b09ac08b800d05f6367c571426b822e467c135839d004e008c17d811717020a3c183800d080a016453c88d90af647c46ba8a76880b0bec08b847922110e76147830704e2004400a801905f6045c5c0826b08f200341ce840500b248b48874405801a28121cec333174627aa147c26b05f6045c5c08479001a0a3c90b830714f228a49008a771a6e437a147c33315f509ae08b919f022e00345558ab8834f0c14653415b82ee32fc0b94117822e056c0d38ae50afa00ac9af403f807e3d020d3c2fb034e01743ae41a7834e0bec135805926aa442c5e8426b979a069c182800d04e20bec3958c5314ce00a4008828f051207740ed81ef03be48e4781805504d600644ee428f84a249b475b41a7834e442c5e641a78af20c1400681a70ba2158c147828915c628041828271005200440ee81db02da07bc0ef8bcd1e062a8a147c305034e17442bc856304e20a3c1ce8a3304a239d411689710e0e46ec6418e5311a90e7618285d10af2) (ReplayFast.packedGroup 6 0xd6c1b0893482130aa408451158ab213a488a84469daf3b5c22351158ab213a41b38444a21f0d548568d3e911f139c22243f78a62002c002888f06520cbc209855907ee110c2698d86826b36a423f87390f4e4a1a084c1090269228e01188a2a213153c2588f1507f9398e012866706de398a87fc21301b943f60fa86771046210c1708682a1db14c41fd48a185420b4c0ec466f914219ba7f3c56b0b9e3922754c05d099e16a47c04e3b88ba35e46dc833b076647aa6dcc329064e001c2ac84449af310fc22085591c75334e2b38c3919a6421c00282831bfa381a254c32f1b720c9a137c53309dd032e20684a9006609bc0654cdd80ae337215ac2b51a670a7417b4595843e16546994ce186fa332a458c05b1f010e1e1c383f31af122861618fe6913f0b540aa48958a2a224e20c8550911310747544665802633841608082810f0adc04345278a4e199444a80ed1125199607380e91161149e450888901d6227a27fc4ff0a4e190433246098c1237f2698c4111a61439e2e9848b088d437615982d305ed435e264869493e30074015857d03263ccc37089f121970b6497350c383c63ffc0b750bd88b21542859c10309da0a7c7ee50a59f4e0bdc14d9034a12f336c1739096a13b001483fc3b10c3f187c1d9507b878e1efa839c2fd0db239e2834c25708fe03ca268c46109a1414602a9244a04702d40ee8fd50541047608e8e949fdf12ec6b74feb891e0d527f1ca9d034a2a9a7ecc1a111c93f3e5618ad5001a2a3a7e2c4bb06a53ebe17f869c9f3308d457c4f779596480c5774f59846a2bfa36dc235160d0ba617486db02693d5e1498c1c9e970b647474f398a6235e269ac57d1fd242b469a4d0d9c1a050c6864e118a62143422c92d70aa2187c7084f378aba110a796c0750ac53c9e128818119f603d268dc5a51e4d06e666d8f190892346a0dac1b503720bda78bc8e3046a23ca788c4111e1b0de41954f098a6e0cac208816c9e03110c8e184469dff173c23081f29c07159c19583cb1c053bce2648f809ddf0d6c18741f383e6110a76ec00b01751c2638483389daf155c1aa8531215a110c8c7913e9d8f0f041d84eb780520d3c1738d089a1f16a42648d0e9d5301dc85b4e8b81ba36547bb4e77860639da742c3dd19e139de2b590de9a0315d46804e758aae0cf41954e718ace15d41b6834d075a0caa6d0c56f1b4139b634d870b1d29390e2468e989c7f005c5df4e358baa10fa718c1dd1ba2076a70ec563069600426fcc5751bf1380636c91dc875313241d44ca3800e328a6eec48d1fd1367e0038435065d2a4e00a8a929b1b11e46494d658b4e0ea26b1c2fb00051d5e23d87569aa3050c33b88089a97050c85e8ca49a8b16a47e24d378cee22ea695c2fb1ddd34a62b58db09a4b169c34a4d218d12396a68fc2510302341664182ff0b4e1df267cc2511b2d32a63b3873d195133660cf815e99a300146964cbf87aa3c5a457c1810e120cda448c5a71e6d220e4578883006622423cdc79b0e0d30be17e8c2e994f0f8c6494ca38642111264dc5771bf132262d38f809903028c378817c988b067c8f94c43a47601543b64c3f80c2007a61dcf57045530e61b68cca986b0c140084c2f80064682615c47f192530963128efe97bf00dc01a887c97b70cac1ab88e09787095c23f90ea8d1b0d743464bbf860e32525d4c7590e96002c7844ba386de0db40e74281850236125cec4b902012e1628a8468970314dc2494219a03618ea0dfc56f003a06fc10c804e967f00743708faf02ed2cf631d8f73096e110a59cc1950422065a0fec1b503fa3b5a59bc66f1fca1d3c3384b158a2e1962588c4af19012aae10e80e0952715a46a84a5388ce390c2344a2394462cdc9b88c249447288c61a84cf1671288e26584c9167d27c62b781728a3f147c339425d84ba0ccc130489b83d20752446c1e3037e05ca10cc21902e5222e2be87ae8ebf139c33042bd857a04fa3a7c45f08e909de13b875e8e0709dc08243bf877e1d3c38181e0910f09cc445476d86021a6a328c78d0cee19423b4c5750ac51d7e25981048e47223444d471d8a1a14cc2a84719833e3c040af411980b2046238bc71316362c4c2648b108e27349426784cd170d1c1686483fc8dc300747f14367a2a60d9a367c4151d851b3628783ad09e91b2628784f48ca319443dc87908c8b191427b46b580263c72327ce85156d1916279850f076118ae05b8bdb017513e615284f88b47009c0c745298a3204f20ebc2c103ad13e6136871c89a3173c0058443000a15ac0f944758b9e1112239c2290e0e322c8744405897618da1dec5f30bd612ec13f863a872f173c2308442872715741d98445088e14541b3c4ad1f0d0d661af833485cf143425682e58a5e15420f9c1f31a590b2e02b83bb075109ae8518d3f1a1108567e483c51b0e34220f9c32f1f9211120bdc53707f505b67008d2c82d30dc473b859882b30f1c1954149841e0e4a01cc053191d00b6016919f05f600e493e406fa26a040a01cc03900de2b6207dc5791ae901be016858104a209c46cb923b03d21d6407d808900dd03ee1858005002a01bc1f7904f1a12347c2618e7080df263c0298a0680730bec93e803908a649649c74039805a094401c8d9703be0d645bf4039805a094413881791b2e077c1ac806f01120e74012803880df))) (q (q (ReplayFast.packedGroup 6 0xb6c0a84fbf8a1e362427a4d158a263efa67dc0f319f606021c3c895062e345401483869a6b143482a8d349e6706cc7995311805615f400b8ee706de4c248b28350a61343bc70c4eef86b63bbc74e8336a60f06a40af43878a920e1a6a5c0591a9537be1808dee816313ac0584ca18b4e328236cc2fd0db1343602c8d0c831701740c55109897644228d8c2732361029e00c80a6a1870bd486150d78b52435a75bc3ef1d6d1cae180872a821b0bf4086514d85fe4532982c3012631353625a8d4ca60716949b452b1802e4ac297dc05d25f50d0e0718342a283038c8a04d35805634d259fc56f167d42162bb9084a38f156c8e34e098b9638227f3c4611fcd45762b2915c911f17544474e378aee38da445c015111534c62878d309e5b003c7964eab85a23aaa588c4131621056600d81588d9b14c4366488d802a22323d7c0150f5d19562b2930485730ae432a51a38ba6468a8b4c50f22d144560719114912b12d444a4fcd8aee3f32171c54105c51b7e01286de872b0bfc1ca44218c5a172c2b285eb057e4c12021c42100864d9297ec4791c094b6e012801507393c4600580071d6b15d478840b98016001c05e80b91d6a4b6c75952f984aa2eda39fcc8b0e7e0cda977c4b10aa1448621080da9d6b002c8908eb4a00f09c4565473f9906349c079803702fd084e109900686c7102c2c3820d0e7e0d8a976c50f0a620eb427780e30d994b9620e83d1079e01cc696428784820a1a830d06100914b8e20a83fa890f121c2a850618aa212cc06e80db043a4182143c1cb050d4b7e1dd8976a5b7107419552d1889237aa966caa1046a2b6a964ce471c7149ae17082d30cb53f8e29c92e091c7138c684487fa03e1a2243ecaa515da06a4476487b91c649ac7f142e58a1e0b92049c09310fe21ec04e887c9e4b0c0479252c5865a08ea278c50f0a6213c248cc9091252068448c51998a6213648cc46d987c6169436c8338a57715e4246834c996b32d46574e2b9c5648b295ad21709c21542958c37f065a12e4024500f8f7e0f041e2900f201a3422650c3db1942383a12dc25b04b20bda957c013034d34360fa8d0ca55b4d2c74a52ab805215e496f52a989ce0eba328c5a50ca14a9e4c8823513014a66005800722ca0d4a6c1c0591b054a5e2bc83070ba612342b1893d251e4a5426992c4a52b12341f683e70af215447f784b706a6002c8a5529388363a02948c5d3088d4a1629f80b5113d3b3e17d835b19be3b3c2aa433585f60d741ed83349def0d7c77b922c99c312dc670527f80420334315526d860a00ac893801099a70bc40f591788f5b00ac2be81928c6315d41b685670b321eb431884b719a5447633483d086b30bf41ac4d7783b6197428d8d769e230db47884eff8ad63bfa058c309223a0a7c6d78011026202c47dbc2df1f6d49ae0cf81a9157113fe20684fea4bb2b3c579800d153124264848b71034a2d627ecd0e90e7648b2471c8ef1fb2238a92cc2330e493f96552823515e1195632a8fe4a4a300741cc44918a92153c2484faf80ae3eba701c01b1c0549361e08550a29f3c640ac8cdb0826453a922c0050a6214d405e5241860217d2700c3011c0148de2308474a45b0bf42aa4ec787ce3b1a76bc5591dad4886159802b0afa464c59c92eca42f111c222920f8912481622e8550a3ff0f141e083ed1f7a15e494185509ef7020c7bd8084a3fb10641e851ed8ada173c23087b5065a17ac25d8d8ea3d7155c2ae85f088af129422b4feb8af23faa890c413084202e26f9c35b224237ca788c56706a60d44788856722c92e061a98b8106a1478629f80b5230d328e20d816c8d6715ac23085cf064e328c69640698d6601a28ecc4e908813bce2d48ef2a39f066437051c780ea00428e1c5a907ba3bca057c417015d47062ae8559031306540ba8193031205ca102c027040946e629784f4919b235c00688cc88e7095423951b58af606bc12c8190814f07a47fd81d90ab6018c0088f47223e020405382131bc2037c2a6813ca3630984175823ea357016c4904fc780b6169c7e351a580a603048e7868ea347001c00291a18af212348c4c447088643261aa90ad0a62143486451858b4a15528b8c5d3091a46128b5c5a302a9221e1598886a2d314c420885508b3f15d42cf92f90b35459e10882f505de3ec28b2c53702d9458e2b38017046e0e043339063095a145429b8f110aa1457e1b685750ace12342e98353069a00140058c391c22111a4eac62d0aca172c2b9928f067627528aec62d0b964c1428b85ec8ed30c143b4512b896e44aa704c57325f90a9611482a51c11453e232831709c60eca6d6cda91b5a3a528a5c5d3088a110c26984850aa1450627483c707820f1422c85511ff2432e29f83b49ff304c409582b71ff10d0e2748393222a432c1ce9141062e0d0c220514187820f1469684590aa212241f6834ca1970f14002831906a6120c7c340af815e462276dc6251db53d2e1ef85a7077633c234ac27303ba3d2c0ed418b8b52133c34a41898312062c865513f8afa3cca7fbc55b1fed036610e80d89fef076c7fb81d8a27b0d7c8d28dcea27346c401d51359e8e4b246d751318d9e1682891c12b113e04ba612c2531849448623887410625447675d84eb1e8e0a7c2df812ea2330f6c77b895a9eeb1cec3978f751b45400627690008553) (ReplayFast.packedGroup 6 0x3d440d48bb2a277151c297838b069943a668490e189ba438286ec2e51a1139ee12b8e9f1cf61812834c1a522914046029805912fd3d6e74385c905e602026a3c2fb1a8d3ba62a883d30a5e0eba3c4c4530f123ba27a8c19f12113c8e1b98550835b06b40d782f68ccb03343324b859a5a2e141954695a35a1a5278ec30105fe2fea77cd153096a1542747c1fb04063a3c86e496b80b225aa4b3c05d00b6259a770c0591e4534d60158d349be316a43bf4dc5a60e37146f84e6b85fe4cda714c05b07ba2382705c23523d1156e031855b1bd3005478e4bc380c62f0a6c9c3091af5353e7b8901106a935260148e92997f11dc81d46f183ea4a843788ef8988711e407a4bc3891a3b5a213c06323750e9621383a497370edc22483b1197e110a36ec6e90dea450a2a1c01307390c3e39d872f1eb60c3a251c01b07960ca20e7c185069a00a42ba802519ee073a084c5070946150c36e8108970710741724b7180ee39aa5b5c2c31ba1269678c83e916fd241e89d93168d0b15b46a7411983ba342414484c3023116c63128ee10c01163e1f18da88a270f6c6d4426f8d0a04a4098851304dd130603190d0855f469c26082af0b1e2dac5b885b10ae60e6c5ba458f80c6001c872858f02b20f1c78c8b7f0c3d163e8d38aa10b1e0d5c1578aa70ae615dc54e8b9b155a382c73c458f855e163c8d38907154e15cc5e18b8304a6310c4d24bc3920e2a9c2b982af000e018c696844917362f0c1ea8de908ee2ab25e1cd0909864c4c2164b9b84a62ab2483c90717352dfe0318cdb02b23c645bed153096a2c3e1f885508b632dc42bb8b58855f469c15785b105fa163c4838b610af64b045cf49078aee2a722d8cb7d0aee2d6a157d1a71542163c260806305fa0abc12985b116de48ec39d890723b626a2483c1591e320d5c7a845b18b620abc17e858f0982241c97592711441241e2d882af1d3e0664483858f0aba469c031800721ca2c3c1978d2d078a085421f84dd0aa20df45534b0f800e43940bc8253020e1574230843508b2117468483b31a7e396c1e383170afe365c98e8e811c510abe48385b105fa163c2608b9716ea09440c081ef03ba0a243af82af135d1d7e031875e920f16c417e858f020e13048d38063000e15cc5b88b9321ca09449508181145207bc0ee8289045a1c2c8ed89ab19b6056493f8459071116c617e858f0982018c37a85b1155a15cc5b88b9323b626ac3afccdb078e10d41d945b18de6094c3d386f50e7633d417e847f1b5218142d8877e8b1f1d7c6a4858e8ebf2a9c2b98aad234e2a842bb839b1539163e260855d234e49e45bd8b6f1626422c2bb8495245e163c5af44c18aba469c138875f24f215cc2bb922f09822dec5af8b13092a163e23f825704c601bc5cc81350cee0f5445d8d931a1113062b9857701c62c3c58592532476038c1388573245e15dc5858bc3141e11fc00580070e761b146d490e91ba641a41ea835711f203dc684804d009210e421a84d309ba163c06984c10aa11d7e8d38b9b0aee1d7c2b98ba48ebf09c45ca825505f615745bf8b5b08fe4c3450f89070e161ea41168fcb0c0a0a243af8b68920f11fc39d86c5266a43a46e980f313460d5c9a9890696ff0954005800716fe11fc8759355247a365c39d86c5266a36a48748dd320d225a41ea8357119e03dc1d8807700914d5617d92708ebf19d43af527188fe0954005923d24fa1cec3628da901ea0f540a0810b24e202f29a9c0f70c914d1622d8485087d4b065be85f708fe09542bf930d14524afe44b8d8107aa48361448daca34f4b049068b9b0aea018c9a2800b001e158c285843d08760ecc1a983b706ae2a7c8d392bf14554d168938b6ea647002c5788063000e0d447f58fbd0aa222641d752c1a41a4a0e1388a9ea41b3c445cd51f586d6120c1a94da784a209545b34bdf80ba1d72031c063268a15bc55440978a9612cc324809695e30dac9414a539f1a053c29f83548feb065c9088f4105de09821c7c3cd065101d657880e3152d018e1c78063198201d21c7d20d268901d603a8abb15b23eec503838f17be2b9428fc2ff1b4d0e3e7dc81ff03de3eec9a2856b15fe159c57b8f590ade09042ac85570016001c1ea87f5071e041c071925b2612294c478836f1dce147c29b83fb258247fc7a78def1601294e9a28fbb140e15ac2b38af71eb215648fa932300b63d3c9608ae4871f4d142b7856b04823d647dd8fb903de07fc1ea87f5140e2bfc1c78a948feb281c1808aef24b6038c0a687f48a3f4d142ab800b000e0ca41a88f1520aa10cc529915320a50b16162851ea69f3e3c81683508feb01440a187f4997b094c65e534b88f6095407a4d059a0a4a8286ed0dd03b54c8e2ab9322a64f4c9c5b6534983de3ee29a3c6eb12c14c9e2b68c00a4e7169c17f93270efd464605f809e8ebb0bfc3ae4df7a322153406f4cbd997a37da236c25308d9018e0319272a5f3094497c534580c62b2a93fc00b019a49fc16a80b6a687244c737533985fe017434d533780b61a6a995c25b20654b0696984ed053e3d1c33090b925812f7e2ab800b06a2155c00583551a123f241d848979a1236f47c28d80910b4d6c2cc488391062f7c4428031112d4c7617a82f103da4c6e45081daa1c3134c2a8461d8c5a382430e82dd21c14c662be802b1cc14c5e11a9306a62b)) (q (ReplayFast.packedGroup 6 0x10e470e47fd890647a424487eb1a76203c07382a105e60bc415d87fd1fa9203e6b68b8320e91ff613087eb01ce120c8f49027040e4a2c7c38367080210ee031843b21e5100607393630e9e100459847eb890647a424480e309d235b47c3851d22451f86073936303320bec17e84710cee39ec5d687e1051204723f0c1dd030609544214245848a1ff204bc017095e12b404b4755800a0caa329c2ff15c918562b585cf258e146c2888fe6871f15442c4838f0ace0e22304c01b0ad611847278589112634b21c7c01b08ba0e3a2c4c45d1bb510ce2a6854f086514b60318010886711a408440e786020bfc71880e718910b16162886f109e161c40c42c5858a203c2c18816858b16242c2884c81cf10cc24685d501ce153426a82dd0a36145c72f80631c920b1216ec65f1fc61962162ce311ae1091640285db100d08f68918ff9058a227c82e865c82130da46968327000a20ea073c433091212342ea8e3105ba0bfc17d8c650862039c30a86890ca60bac1768609021208f43aa8c01180609543f041098866039c30a8489091a1a241708ec105ba17546328653086238c417f82fb048a16046fc876902124982122c43301ce1224246868905ba0bb430485d518ca194c2188e310fd5039e16e85d5086612242468c65086213ac26184831c6211c4073865b0a5a37e421882dd08661d542388e31091a412441b82450fd70bfc3f58c56908f0bfc627484186d2009470d90a10aae20ee2088e18906f0bfc3fc87eb04fa09cc13d92210ede313c17f8831171e2d74834890a906331648a88bcc8ff30bfc62b47eb85fe177c62786d38c4a31622efc8651066177c43a452d8baa196c14482ff05f630045948c03053a14b43f581090afa00ac908825504021b4c521410985f60bfc6018baf04ae098c08447eb85fe0bec13f82730fd514b617d82ff180630042ea865b0c7214b475587eba4422ebc12b87e1907e21042ed883a8a5b0bec17f8c0304c2100612a8109908220ec2ef883081cf0b742ea84330912123463284eb0906154471882ff05f6396433982eb05e60bc40a8826101ce37e43b48c01180615a412a8b6d046a20c2073c2dd08661234241863905720b1421884011c620bfc2e28d7106d236142968c4f01ce160c43188731006211c08487ea81cf1f843fc80e7106d14b6402884910ee21943f6884f021314b40844e3188660b747188ee90baa122424684e718cb396c7f18e448bbb0c0406d91ad0602319453589e1129203042ee51ad98da453e3128c6aa0b73b1c0148d6d07de142c9808eb70a5e13b478c85571c363a427b9c30104823f944194ee986022bba759c30115d9121e24784868fa315d41b6856711091f2676384b10aa214bc7c345dd8fa217742ed87c91cb21f62718c30105f638c42ea8eb29c6310cc26c8e310cb20c0432f87e905f63ace8ab83c5181138c626c851b076510ce2198bfb0baa38c426a83410cb2146c7b34e3197f6175421982dd1cb62fec27383409adf0cbc7e48d2c88670c0417e8433186522de00380631a5910ce45b85391ade001c0318433092e12bc696905b1c6222d26b7c2fd05fe3e246144bfda49a11749548d6f065522de3088341107a018c18082fd1f1230ca2c9c3fd25510d0617f82fd18510b7675982dd05fa0bfc17d8bef0b2634f430888b70b250b767748eb30b26173417c83411c4e0b722f8c36d0d650b762e685931d663ba41a082ff05f60b7469e8bfc85bb164c774848d0a721a242e685931d663ba41a0848d0cea0be423882dd05c23b0469c85d905fe0bec2b5932718062ebc0d08e7a8683123429c82ff05f6155c1a085750d120bac1768f7317fe118496285f09d673acc0318f891dd33acc2ec82fb06024952759c2f90b9a158c2c98e318c2222de29c887e8b270bec17e88b70b2638c42738f8900c6342445a8345158538c62c98d7185f60bfc56245938b2622dc17f82fd0ad6118400d8eb31bb6393c69683cb095e15442448c288b2722dc2e685931dd238c432c88b71dd211842b585cd0b2638c42f585f304fe14bc8f68d71056608ea718c4610cd219ac78e8755057238c278ecfe723fa1aca774c2fb05fe2ffc2c9c8b709ce0ecc45b84e71d7a173432c86690b253af67f382150d653ace00d914e916f22dc5fdc2fd060230ca45bc5cd05f622dc2a784af096212b45fd8f1d0ad63af42f5911d064d2fee45b82fb06022fec75e8c0897f70bec1808bfb068a34f46044bfb895a12c425785cd17f615ac19685eb1a120ae40ee8b6b03b53a4667f80e11d660bbc7484bfb8a9e152c1e983b0916f0bfc17d830124f215142a48537116e2fec9618ee8916f49e42b59313051214dc297848f0a920bfc17c830105fa11c469c8d090afa15d413191ad1792170c6a18253116e0472989d2790a5e434a93cd279108a4934960c2fb0602302293fc5751c4d49361e2924ca4f32114938c3b123320eca917c67723b62cc2610c2fb184630845278625028620128f4c3b107660f9c8704b3185f62cc46108d511495476e2c086250c6e21da422c2ff06022b823f4c48d1fc51f2e42287cb00ca1fa28ddce3b0aa1438e871832689f713ec34f51ad989a122461651a7a09e143c6b64f519bd637d48394d358afa110c69a84469e4715d48568f2306a52ece2bd90db091a34d4221491989d20e4a484c9191212) (q (ReplayFast.packedGroup 6 0x20f4131887f18da17748a78a6b16861bc45ea45dd90ee21a42fe883e8bb721dc41685ad10dd164607383ad06ca0fb47de924d08160f1400588b723fe0d4c231855d0ae2396c344858785d60b5c86a4571860231ba205c459116e11021b2c3ef07da0bec1d6841107aa039c1b292c10816161c5278571177215f401591812212415460b8441087e038c2e985cf166a053c610457185f600043788251166a36ac67580e30ae1161e2a58e35096a12dc22d893d116a15e42ea90f304c61da42e184ad202e396a256c2fb104a20a441688231056160c2fd8c148817152c1f783ed075a07bc20585d5127a38d445a845b0af2077414e8d208817293c0f781f51f722ee21e6c2fb060200ac8ba436581ce0eb41f684110aa214541b292c0870b018c2b1436585f638d456842b18bba21c2106c4190709039e17d80e70562307418082fd17e630242468c1b0cee4d8c1e68821252621cc0c3881d095a00bc10688511f920cec684420d85f60bf42c3820d08161e7438d8364895b0f3418082fb05620bf45f980e7181212349b18c1d183619dc4108187103a1224241911b138a24ac44487db018200d4524930110a10f3615882fb0602077c1e681db03b20b4c604848d0ffa306a1e6c2b10c81047633b811c85630f041e282b11b0e445a191c3c701c63fe2172c2ff1026206c40c85db15cd0ac615884ad063e0c848b282e705ca483c684884485cb0bfc17e82e5078e30a2172c2b10a2a0c7c190916505ce34241e842b185fe0bf419182b105ca332c0028e1718510b961588323116e1644172909f1b122114222855d0ab20d44002816c85cb0c8c2c88f93056222dc19680e705fe0c04238801b079a34b424385570ab215ac1a8802505ca11145c38c471792313462591e722910b9629784ef09060b922c8c341056316441918d0921c212c41e2861909fe061c15846198c3243847c34619830e12c42d08ec30b933a040ec459186460c0417e85911996001470b8c328b230f14191832d21ba0c0417e8c33096612c40c380e706023e4c243876f26c6170c1628c6912922e4c6338bd50cee067c40e43238646164429b924d0962061c18082fd18660d141a387d1269e0b146314591908a0c8e17f8323078a2b92218c2ff17150c8e29b855109060d0429b8551090612c445b8187075a0e4c7b482b186460bf40ec8f9505610c8e17e85c905630b1461b418781ce194c0b182b1030e14dc19184a308620f1c1e283ad249a361c80684b1116e0e4c222855902da005c30c821703da0bc42c84619875a076c0ec928504223fe498e8591910a0742218c1630562061c29b83230946194c21884af1b0e438471d44a3895a4812218c1631d8a0c9c85085670396058c19181870a6e194c15884ff1f760ff2191c1870ca6058c15880e70826104476283231b720c9c25190a109d2159c98e918d086d0c8e0c384110ca60ac421883b2830f039c32981630562164425784ad1a12061c78c856709d222dc19682f907620c8c008931d086e08440c281c8886f3ec40ec8fd505de07b20c3c2b10ca6058c2c8854f095e12b4684843709d20cb407382f91ade425c00b85630c32072c0c3931d1c263ec230cc1630b2212b432982b10a9e12bc6848d6f086e13a484b8017065a039c64d931d038e0bbc1088fb08b23058c3298591078243722efcd19258d177643c85ab10bd16461d8865289ff120c244924d064a1224241924d07ce0cec90790e11b710c9676390e1075d0ac60b1865317f6403c7638d6705620c941d88d09253e0b9417386311c36072a192c2b10ca62fec0b18ec71ace14dc27f84930c620c9227fc33b068e3b1c24391ff22a60c9a192c16317f6194c17c84c11d8e0ac419d9165002e403c0e58fb90422074413d828305e2039c29b902907de48cc249854b093612b4338813f064e17bc2ee87ed2516213c43b887510da177c3eb8833055a13fa158cbfb02c6194c17c84c11d8e403c07385570ab2018c2b585670a1619bc4008537068e40a41ce8017064a0c8c0e583b31f72084482f81d10b220bc413d931d0c32419408384db0bba1fb443a85df05612006805929f004a072a260c4c1003600441a38f188fd7018c1ce472798da19dc63740d9860229b463187270ad6199c4a587e101b2278c06087da8fc313043d8c01b07391c9e1808c6d23b631aa112c84b1086089441a464185f60bf45f9443980320e720b3c0e31231058e17e82fb17e60c040b182fb091a30220b1c65302c6059c17d82fd17ee0f9c18080e726c63034244848323d21fac20d841d087200a467f443985f62ccc5268f8d02861fec40484018b56200a0b3c0e70ca60c0417d82fd02c62fdc9b18c0d0912120c611855121c247a43f59027234e3e345998a4d0286200440386411011058e07382fb06020bf40b38bf902c6303a1a5ce2d1c5e0ec20b3c2fb060230243f081638912120c32982f923d21fac0b181dd03b60844200843725162e0c1d681670aae0d2c2ba843919fe059467b81c882cf0844805850b0ac60094103816705da071a200c65302c6076c0ee87eb01ce120c8f4902705f235b47c38d0906ce3e341a28727101e1d3c3d88400901f018c95b41638ca61fac073848323d2409c244911b05f234ec40787fd05d60bbc16888a103da059c0b2816308723e1c6848367068a4adc2004439886e) (ReplayFast.packedGroup 6 0x413c0f78fb905f62ed40fa8a488dbf15e4838466d80c63b5a326c549227518ee2a2854708d1189600380630655134e83f832a875f134c71d83ae8bfb199c2ab8ee68bf702541d845b38af2174c94886170016443a2d7c45506d20c94202863d0af2468c2e98279065e188422e910f0e3a002c94842e590f60b922c8c095064a03ac17f8553030e122424684a30f5a15443da861520922b8c5748ae710f61894883452188ba483c96492b51e020d32192c45906d622dc1938329000a463a075cec7064a43841f691ba812707bc04980eb0fc912f62b78ffa812b025432944ad8512076c85c812e893b10d445b44818ba615e420890db087e018c18b929885a30bfc57186d305a221a2200c25321f903ae07580e90fed0f0e28a90bc85a303a4402427f9c8e38d211ec55d042218ec178827f206d08462ae91eb095a17aa0e7c50f0a2a1102076c4610c6e0b1462740e7802e3c82055c029069d025604a823d01ce08448b983b5015607747ea82a105a2073c41487f301da208a0e7c0e7047a02540558211076a45cc0ee8fd505420b440e788590ff603b441c41cf847a08448b983b5012a07747ea82a1203e076494981538b6616bc43940ab812a08f40ee8f851a1102562408401047a039c1089173012a0bec68484dd22fe02ac2a78419083610741e1834d069e4aec2ba8029039e33dc31d82c51252291c4e180c1093902ae10880e7047a342426e8fe908020ed487081532556372c01485570aea0d3c25e8e9119fe098c05580e7012a0bec7fd89090396149a0a9c21101ce08f417d8d0922e613748bf83b5012a054c290834d069e4aec2ae857519ee002c0e785c3167a0b1460b8591148d148611e80e71fd20bec1088d0909ba0ed40a990e122e645fc287840103de025432684bb097a148414481db1b4a24240e588150fe203a43ee452185f614846758bb48a430bec123861b25f102ae0558152880308f4073840109021416012834e890302543204401847a084404a82fb05fa10645f9837521d1084604a92c0839f08440e742b18a6a461a04ac23d01ce0c041e383c1081634042e182b1062e0d341a78579004a00a468480db081e1204926871d0a6a138c24e809510e610043e64095860229b404a872710c102562d58095101112763e787d50b561f6a240c34d1a12103c2bc8d010a8e118c25b887f1d660d3c0148025069a15e41808d010b863fa418f82c51ffa078c0e791ad0bb5103e22c90e0817335b429a80b88803216c40180950fa902e605c8088857f12fc33882bf0f490ac620580e7047a1b7c1b7866d0a8e14841e083011a02170c1e38d090bf614cc29a84e3204e3de483a879d056217f42fb8a6d0fca10043f687ce88030c0417e840110b6215c2078505093a12022fec3010bfa1f32200c09508011f963e98859012a1ffa2fec7e50bfa216a3f2c7e50fdb16ac3ea47e5812a17f440147cd94e619dc53845fd860231b42d588590bfa17e441c8ecb10b91e76180886110121f6c04a8a6c8dbf0d341a7855719a119b69268fbd069a0d3c2ab8005212117ee26e8fbd069a22dc79b458395be0a4c54744ad857e19c211ec23d08170bf456c43ad88c2173c21f4321888e11042e7918a84433a1c1108f5a848b1f8c3f285ad0fbd08f61d680e707da0c8411e8fbd0816493211ec3ad0642039c11e863f07da0914256854b0b0617762bc85d3252a4a3a2c1c54b0b063c8c8c0800b088212dc2ee458385f62b22256c3ad064208f431f83ef07da104407385510a2a110421f80e30ba6053c34082fb0b2227f2122c32107da0eb420880e70b0212b4122855107161454220843f001615741a94245875a0c8411e841101ce160c31f83ef07da1b7c12284b70bba15e42e9928e8bbb18fc17d868104c62b3c33b85dd10d617ec42142458a96160431f8441087e002c071855d0ba6173c0a783530d02098c202866d048a2cc431285dc8dbf152c31f83ef07da15f401591090e0a110421f80e30ba6173c0a786810cda091433b8b310c4a21da122c2fb183e2ccc0a182448b230bec5468d51159d160e17d83ef149112b61f782fb149212b40f78fb9095a07bc0738321075a08f431f83ef07da1044814929703b207745b8889f0b06154428a8441087e038c2e7863f245e07d45f24583804a152c1ba83d306a6004c2ae90a9009112b60738321075a08f41f783ed0b2200942c08411205a160c2a583750dbe0f4c1a982630026157421f84b7097212b40248b710425160e20885510a2a160a2c8c3ad0642039c11e83ef07da3c5444a83750b07110421f80e30ba6173c31f8681029e0bec9178c1a86430fb418082fb01ce0c8478a8fbd18110c861f6830105f60c849268c0886434b041f783ed0602104407383c71f7a0d94816832101b6186480d8eb30b0629b4180894b0182278a2c1c7d50f9a160c3eb4321864222dc25c876f2466178a1b2ce070fa20014670423d87de0fb41d6841101ce0d941e38fbd249a3c542058591047a0cb4190861919961c6e0028e068c330f540008301063e29ac4f08bd512922e4c0fa80c1033e3202190c025002e356a18fc30101b6072c4a58a6d17ae278c06081a50f8908f607383ad06ca0fb47de924d08160c04637830106ca10441f6924d096e1f442c883211ab60d24231831f01ce0eb47de840b1e2a0f1c1f783d5047a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb0c16081eb10a61fbc74589c100ca1f620a2c2fb06022914022809519da2cac8bc829719a60b0474587cb1381000626182fb06020cf402280950002154c42a85b7103a202441a87950f22050c0a2814704da1aec3dc8b2b0146192c26d820b081214242a8849b0e4908960228095000219dc3c6865110aa20743ca87970f220a4414686bb0e1a1e9c3dc80a3014a08a430286012606082c204826d0a561284284872482c70bec19e830106fa2ec42be8a45063e303c04a83b107da40a41a0819502c60d4c7dc83b309860f5402282250ca233b46068b2b0c36136c7f74225832a058c0ff809507660ec419e82fb06020a2414981db16564b9c26d82251fde19dc30d8c0c86fb01141be82891a850df617d833d060205e418f8a4503ba076c107820720320df417d8301181e1004606437d86020bec0ee817903b6083c1039019067a291418f809507620fb4814834107ce0f541d9857906fa136c2a884871f8a186a1a0c2fb067a0c040158bb1004a430404a83b107aa011400083cd254248ec6cb86ed0d76077c65980a31c2a03045b781e913810c7e04a83b1063e0254969833d07aa0d04002802b067e0ca41be434187ce0c7c718833d012a0d043da85fd1c0e1f8430c8f1506d649c21a0c33d25810c7e04a92d31c620c0417d833d07620ecc8a983d507ce0fb48cc8ef9096e3c5418f8f230e0a170c2bc8341148a2ec45958d0d18190d0678a833d012a087c1628eb2863f38c404a83b107da0f9c77c8f1506820ecc1ea92d3067a001401280af06fa1efc738831b063e3aca1bec2fb060229145d886f116550d06718809525a60ec41f680450766466425c87df008a20a40a780e90fe50cf604a8f670bf6102c1ea80951e3603ac17d8045183a2cbc1d992970986306c7ab8650864b0bcc103431d8ba6452c26e84448637006c7bd42ff8986490a173c56b08c211546c3832685cb105436785c8848b0a4c1154045808a102a10dc4131a7d054e1f48b0e81db02543df409396fe331a022c64104360114843809505fe0b9c122832505ca024c1958327234603b2049c641008a0b9c10d9087108e091404985d50ba6025432082e50436011484381ef06ae0b9c19e83690b2216bc22a831b203a1a0a049c0950c820b94122821b008a421c0f7835705ce0cf41b485910b5e115419287ad05fe38f418e845d0aa204040a984470b66002c0718263063614f42a080bd1faa14a47b091210126298a18dc21b03de0bfc2ed86d315cd054e17280950c820914192821b1c221c740a988610b5a216a172c0950c8201141738245067a0c9410d908703de1eb42ac80630ade15ac1a083690636485c2218e5f091a45ec20282e4868301140f786410436421c1738095048a0c94423856b00c615642ab82c50c6e18f424690db04f2188432b81dc867b0c9400b86671cc60dbc012804b1cea156403184170a420ca2173c641012a03ac12242d1946a235c0d28a6a848b01140f787ad012a0c04422904f14da07d45eb4045a692011401482ff048a2f340fa8a62848b061c3208095043d03ae19280ea843f17f410f87bf076639c40e54045812a19040c385fd1c0e072c3df8641012a061c2fe8e0703963b141b4856f008a08745558ff11745011617c80950c82061c2fe8e07043e00440e581ef05fe0c040228edd06aa15e41228bc903ea297a122c641012a3b141ab82ff08aa09140fa8a6714c223546128a64848b0bfc55a40458c8202540c385fd1c0e072c762836b06d21ed42b7821b03de0bfc180833d05ce2f2422a85af08ba038c21a8bcf008a16cc4b88d3f14a60b4412242e783ea190404a8ec5067a0bfc173897114c50b9e04a86410f6a0bfc180845d1891087e002801d1c0e072a10dc641012a10dc10d81870b2a3b1410f85fd0396159c3aa8e06843f190404a821b0b2a3b1421b81ef05fe0bf410f8bbb03ea29441738415084602ec00280210656159c0e542e79ace086a10fc0950c82086c2ca821f06020bf42e283b10766159c20a8327081e2b5210dc4370c8202541a080050036005c00e8f6d0436107c18e82e7072617ec1fa83af06fa361c26e8d7887eb0c0417e893516f62ef417e8301139a07bc04a819f076620443e28fd500ca41943f3437d886e0d040028641002e006c7b682e70436107c1c98095075e15441be8f8e872707bc17f82fd177607d452880bb07ea02da173c6410f3a086e1a080050c8202541c9821b0762105421883530b86159c19382e7076510c62ba85c284370e4c3208341003a001421b809505fe086c70b8351069e155c2bc8471064e211423087f9086220c4571421b843638b21c9c6410682005c00d8f6d000a10dc0f782ff05fa0e4c5dd81f514a202ec05b841507eb14fc1fa4393872638b42fd43938c8202543d28567064e0d0400382f50b822fec230845d08b2103c2a8839321ce18e444247a5812a1f3a1a0c641012a0d0419585670b8a086e10d8f28868319041a0879d86da3e3a1a0c341012a19043ce841f17f6103c1d9443783de025421b87a50fba00140c985770f9d1f763d281ef086e190404a87dd0fca064c2bb8f8e8fcb190404a87a50fba1e7418d802720fd1f7619585670f9f40b41d847a583de10dc3d683408f3b0cbc2b38f8e886f190404a85951d8a087c0f785c50ace06ec195801b086d190632080951ae2) (ReplayFast.packedGroup 6 0x187486d452b8a561642366c591243216b2000c0011be11b260008f2a8d7b000464c46bb800247ca2d8c0010b611a7600086ee8d3700048ca46998002461234ac00123491a460008e6c8d1f000476d468b80023372342c0011a351a060008de68caf00046a5465380023d4a328c0012571190e000927c8c83000491c463780023312318c0012155186e0008ede8073000401c461980024c2a30bc0010d31183e0008e7e8bfb000498645fb800248a22fcc001192d17d600090b48be300043a345db800232721ffc00107fd17260008f308b8f00043db45c580021a3a2e1c0010d1517060008ca48b73000467345b380021dfa2d7c001196d16b600085f48b2b00046434555800215522c8c0010ef9000e00080028b0b00046b94051800201422b8c0010dc5044e00081128aa7000465645418002332229fc5a70002395a20fc41f0b8d14ae3c285b88a5311843598697064e14bc364452186da159c26884610be2385c36683268a23421c35e86311c9514262308397246e18548dc44c1802e0094773836f1e120d42250c0011889126e0008cfc850b0a14151448f86a611c47714455833e3a7a222c0010d3510de0008cb0886b114c1ca40ed805203b41a943959e920e5495e83a11f4910c623b8e328847169c000823504a63cba205c23519b110260cf833c880b00ac008433b845e0cec82343f58c5a172c2b3857b0056387c1fa81690486123c0db83cd08ca1082200c4771ea10fd60158e170f5a1b3c84343cd8af6096c17b919b1d810e4e00087ad227e07bc12383ff26160f548be437d88ee374a0b6c0170af20dbc012816c86cf15e4003800b02db0d4c984848f02d90d8e1818d7a86930c143de43418c460b4219fc30501f50cf60008c8c8677112432a43298ba615a43e0431f8af63cb2180c3ad0d2e115470485331b1d0bf611a825508fe388423986e70e0e00dc89b42fb8b9e0c2471242f980023cba168cc8b19060cdc83b817e858b0c2440742c189622212151c4d1075a11548fa916906a90a162468489090615ac230861502121542141c57d04ed0a060008c8e84ef0c2434240ed81da0d4213ac51109e909b62b68ffa84bf174c5d942598aca1da2112c1931d8642ea10fc4d50e9d082e1d990a325b9068e25c84b50091061e2ea83d307a2118422c826b1cb5060e2088dfe82c70d7c1b089bc828f1a440bf41458a5e4bba082d067026103b624192d681bf094406f40e98a7a1a0206fc70902fd036e2e9844506ce4a4206cc0e321f6068c324854b0a8e0a0425c8f7f2306474a04ac0010d39019e02e8d6280cb156c3d740458c2e397431040018002194a018c71b1ca1000619e82fd060230cc04a904f012a000476380e90062036c06f821d028a1f842ab909d20ad00c604a83b101d20194018809500023b1c18f8301067a0fb4022800500560cfc1a48e510b863b141958329039618642ac9153237a44ac25b82c514d62f542008c66808b01140748031012a000418f8301067a381c08280670afa3b0459c8f151fa60dac07681d10506186c39380d8820b00c489f806781da00040228e0701d23b1c19e87e10c3101160748031012a00047638301067a011417c818709820cec826913f0c32421c3e886cf1d020a1441387c71106207c03388c681d3000404a80171cc600942fe8e75030e04143b5406586020cf418f8c6e806302540008065063e0cf4018857080cb005c33380250fd500c60328001063e0cf40b1802b0afa03a43f08d4f01b600c40c189f1043e3b0c843820b2652051a105c30104161f6c33b8c6c843f060c4f8857d0056353c1808f151fd2387c1b58f971d96051c10587d30fae1f543ed87c50b0a17e463341478602051c4a4881d10e6161443b420b8602087c0608a6b0f9a082c513421f860227944f089a90cee082e0d4881c806300040b1857d005603a43f080db00ca0c7c6a78301067a01149088031105e1f1c78a8e1f10521f340a380c11a4627942fc882c82c7000404a87bf00ca058c16c820705ea097a0b1c001067a01141808031043e155c2ba90d11d8e072c06d880b0f8e0b4410580c1136a06944f0403180ca000418f8301067a011417c818709823dc413b880b105e1f7c0a38031006e1f1c8908824828f19dc4a7406580020be42bc8065028e058c3b580ed043e13043078001067a02541d88df91d8e186210fc14702c603b4000876b067a02541128e51043e0b641d882071d8e18640f28084844b000419e8005003603a4703861906a9087e0a380450f8e058c40580ed00021dac180833d012a39441058035006220943ef836b0e05082e48e894903422432076c0ed0001058e0008095030e087a0a3c001012a05140c38275008608742fe8ec5038d05160008095020a00940a381451d8e036a0a3c0af076105160008105008a202c78c80251b22011441582f90002130441482fb05fa0cfc412849f06c5041600087e1000203a487f8d951b423dba074c3e71c3101962bc800100562bc43f08259067a02541d887bf1f723b1c73b83ed0d2a1b3c0c1918721fe421c3b5863d1d660414162833b1ee601941808fe5101901962c2880310ce03a43f14001863e0c0417d833d012a291460783b107660f541f383ed098640a41be8bb11f7207e40b1824703060894606825b04b2441415182bb00020514144864303b6)) (q (ReplayFast.packedGroup 6 0xff2024c179020e060c56c80492586012c285802907de35b442088450aea130c0398909125615e436e8759085e10b460d8471089211b465e834f045e306425d91ea8097041c56c80492586447c160813d01fa012c027413d8a9e152c00d83c7027a3d8207ec18300960b0456c80fd140d012e160804915b20c1c2ba8e271086012c40f8a4b1c162342025c2c115b215d41838e270096060a160c04915b24b0c0c180251052109c3f082c104e2013e0278a488427084c0ec42c186ea153c2ba82c1046d012656c818302f20124369850b0052413c1f78d6d094215d426186f11212208420c841d069e02ec0f784710d41208625091a707a6413a378cad90da61284024818304e220e2369c6f115b220dc938924d0092208c495819f0da51bc64118ad90092060c41a86f100b220644108952906b1f2440f896d1067015432147c98a9e152c3e887c906c9208e00681828de31bc402a89768de320443b686dd11b103f6183805910321db400182cf01fa3b4441e8d39104a31d207ec5790dba20944ab404b884a041c02588cd033e211a025c05900060b3c41088f280932b6441b8107004a012482783ef234e012c7be85508097413c25091a721e9012656c883703060124938924d0095013e40c8c1080971bc4565404983062b640bc86f1004a153c1ba8e8b009e012400b881f12da208c52340498092012c07e91670391013e1ba823722c612cc02781990da727f402c86d28de31bc4419896510462812419c81915ed1e4e4b2883514151bc618385751c4e08dc831847107ce3a2c3789271076e20cc21291470f2520ce90188328de3418c1ea8377046e12cc02781990de2211e21290f1228e4552039c3ef209e00a42a38271034e01cc67f484587de151c8e98828894335b427183ef209e00a482d8fbd069d0c6e11a84a082b3006c1e3907f02b102a6054831a9087006c1e38f190766159c867483f84a218c230fc83f0c3d210600d883e8c3f155c82b801b078e187c78c483f8aae415c66d8f1921ca2df241dc0591049060e0c18aee9073007c044483787da238a41ac05510490a0602c8280904b11149674183904a060c7b3855d0af2035433484e71a12428c1a2843f1063454c0c3466989ce4b0c3c383b30a8e0b5a06ac55d09ce18cc68490a3068a0fb406a46338906487a0c1c4e7030620bc33483b3076e0f243198d0907aa20bc2ae81790afe4d147c38153106118ce2738183105e19a41d983c9076e428c684855d04f620d488d427b8aba155c22d8633087e17ac8f58d870cd608ec17a827b20f120d61ea83f10a6e20c621f84491062295c419c059257920c63788a40905f3af41d646698306139c0bc8f67214608542bf82eb8aba4d141e985450cd203543088658842b428c2ae857304160f4c32f86590a8a4b820c1c4e70aba05e417582151f121e1c1d98007001634241e392cd0a7a20bc2bf818310650856273855d1f123d9c8518831078a061c45b8215087d20c67c492cd0016001c1758179106215fa419c611087d20c62738d091ece1574415882f030610fc308820b0cb1060e1db844922a635340c184b91ab206640d0819f009a24da417cbf119822fd2415c48b231610fa175c4e70aba15cc41587870766342429e82d78d120bac16b8d129057139c2ae882b1f12001c7b38d092146423c1e28d3f1cb520ae2b984e710560ecc68490a307e220b42a583d2905b060c24b827e9057139c68490a307fa151c8c5853704fd164e7b18592905300942a1482780b2111437a92eb15e51fa64478fd70baa139c86d84890fd1209640b8c330a16207c536482380aa2042410c19f0da71b4c776481f83ea207602c86408fd3319428b865f0fd2196240dc2570bf9206602c8810902f22d440ac0631f11204e02b8f80901b1cec4064811888a486a407c2571c1a1ddc37948078b4e0e423bbc55d19aa1dda2b8c5af100e15c2406c513263d202e1af91189007169c4014809876e0d5c31248079956424a3fbc3970fee48da3c8c5a70f2120161dd80570dc5200e1ed87c4900348447d482608fff11e436c47fd9cd61a623fdcdc10bf11fe601585111c3e385c20a817a8fef11c42618ca0843700ac8af821a8fe709542a947f1804e331a3f7c7d9085d1fb6758922c8fcf1f6477147e588f63b8a3f1c7b716a51f7e12a87dd846a0be23edc44908411f6666a85ae8d9f066436747d7846a1f5622291608fa70f7c77946cf8b8e16b41448cb3264906f60de8fcd11660ddc83185650d9e16723e7c4c91e491f361dd8e608f97132485747c7991647ba3e2cc931c9a3e0238dc3090e36097a3e1c2350b4e1f062d785b319561bac750403f9f4608040e6821d007e00423dbc5b30dd616bc655916c8f4f016c04a47a58b521e420d5c1bd03551e762e782588f2b1f0c2c847918e4e144a3c2c2550d011dfe2a8837101d9187624685d30c3a002c9b0477da54a15523b4c3fb25a221023aac01700c60c0c3de4747a62e1bac2d9472799161642299c5d30a96151c27a934489030a1424685d321b6110c22c85331d91086e142848d0ba647d41a990ad06aa011472384811c76086a299c53300891c762a684f48e37018c68b470983be17e2381c5670606362a377c05b23851b8e86c8ecc8c9b12342e990db1e02193422146d3888a1bd2326d0c91d920094326461d891a) (ReplayFast.packedGroup 6 0x157e89a8c528a47111437a82e9046a159c1818d8b0a0e30b493f8c5c8a0f094c35644fd9b5e3d1c05881ef03be3c0c535406b80d6281a275c0b114d90c3618686e880d72b2c40c8a9500d644d457b442da26a02c4623441fa26a2b8a035c40710322a547a381df016201ac73586f50e1619f4577805b0bf21af420f819d15b1107e182865d160235ec78b42a7854e078437f8294880f0124572430d8e5e1d6418a831308560c3421643a591d6197456943838282157a186c52309fa127c203869e85d31c247a3424ba07205820cec3dd00b60e540018e291bb21d3418683a480d70124035898900b6206454a8f47226a077c4c684450d7a17e437486f50e1622fc11792a702ba19f42b28199132615cc33f865522ba1c3c1c1846682fb05e40368ae0814b3d1c0ef86bc80d7012440c8a95083e206454a806b00a6000c3a691351e962b22035c81900d62a52036c4eb029101ae02986530b8a1bd438586b700da01ac1ee829f1b5e07bc052814101873f44082406d8b020c1493f804f0cfa3b446c58b0480d7014c2e186b10ca61bd40018731158636bc7a383bb03de077c036806b062a05f40c085f9055a141c061819d04960ba220fd13515c636bc7a3820f03be014c329804f0dd21bd43858ae702ba19f40cc8ae92176107c33f4149853e36bc0a48f4690831a7466640b181623a6241cc3db191120d6031932c9057000c3a683db112120a61ef85a719e1209e6c58c2c90472b4c8b18ac48e830d740018c2f0e6211c43a0915890430174401481997be207c0248a62902317546fc47fb891a436c8b884430a9e43b475f47c98aea1c3a3c9ccf50e1a19f23c3c4c321b51d9e2618fc68e5b1714641920915c51bc623f82571f151b564b2865d13fd1b4e0a18dc88d43169c349467f8ae641ba334c567064d19761828efc8c2715d469c45e786ae00ea22acc4108aa24e22c3c235183114e6182927e896f046c572448580ba01649654375860a275c93f89da825b1754273812c85cb14dc1a283fc855f1754892807280ff13b4969810300fe09ea08ccf8900c622d42ea811901aa19a2096cd0907660dd41e288b71b0e10fa024c2af00924b4c08184ed05ca01fe14f8daf1e8e02d403f812c88db11e412890ea85cb05e496983c909da0a7c6d79089238a081a16bd2d3200201fc7a342af84f601260248a94850f094423c8cf284f713b414f8daf1e8e2dac85982e10cb9089e3e4804a84470b5c72d422184a200e210ac0530005072e129863082a73d74470404b906e012a08cc5791079033e02a805912d101260248aa881971d6439d84771df502a61ae8f74812715d42854073855e3cb2025d24d24e101260bc810700920cc402580cb0232153c03984e70baa3e247b38f2d000e002c04982210afe12149a2843f0f0e12dc25c820d0c2619fc0e58287223e0bdc84d80cf03ca088a049c4e71a1217542a7854b04f6054c2c3878680e7012c06580930092041c0398c09042a02a44a54213981635ec606420d819a068a0a9c4e71a12151c2a7854b0ae609ec344878681530c1c054411982320ec468484e3223504661f881532236455a065c04b0092032c7c4800b000e139c8518d091ece1d7c08c8dc713fa0cc40bc9095042a23641fe8547041a2a440c1c077042504662738f670792422468483d5076e3e2403190a30ebe175488f8331060e362c86683fd0512151c29b853d04fe1e1c32c84490bce0b946e381191b5a293208cc215062a1cb439883570dd61c342d08cb90306237a065c09300960124501806100b224842e285c10e161adc69386d504a2050c2f8864101de066c0f781dd02320a241ea822711c2032c05042eb929a35ec4a74183833207140ae81df1ffd02a6072908c81270434024407380360f1c78c90ef076602a4049404b931e012402a804b00e60c2c23683071022013c412924f18da362c631404b80920154236833102f22044025804f18c6139c2ea8f891ece428c0c18f2d0afe0bac609404b809601242368331060e2bbc2738f891ece3424851806307a60fc46c5854b105911b6024846d00aa204457b446d80aa000c65f8307009e2c046bd8afe80e73e24031807281fb094c340407399d203f2025c049009614e4039810d0d4225d44b9921b0e7611b2350c8190ece278439e846c8a730154039881121b21cf4086846d1b8e29aa236cf8900c603f2039c073060e159c6c5853912f6094c91d873b01fa25cc90a846d033e005c45e453980b201cc29c446da59e1cec3ac846c8a730c1c2b38d8b104a264a039c53900aa0c1c2b38d8b21b21cf407e807300aa436429c83070ace362c65f8a0a8a73015418385671b16436439e810d104e03f627385d51ece0dd4132404f888a1c2c11a87fb195d012e0278a49009e012407e89850ca6486c41d8c15021a301c0258f8881fb013c024810d107614e407e8c0c8a7317442b98f2d1f123022236d3911bea39e21bac3c10a2a139c0c342c18a72396a10ac35d1eea1b72027c049009e425457b418389ce17547b38d09076e0f5495e8e9b192504f602a805912e9013e1858049009e03f627385d51f123d9c10a8f2c809f16040248307009e362c57791df21b20b3c768404f809e4cf4027882700e72094538404f809e01643c9404fa1b232fc580404b89ce17441988f2d1ece428c68482eb1056))) (q (q (ReplayFast.packedGroup 6 0x97c015891b061200448c085751a6a12240de813b06e2145c7c9850707aa18d428c84c3071a4cec458451980560c24071801108ea448c00f85bf02720bdc8c98fb48277154409d801e8a2f0dc47c984151f7216840ff8fb703763f4417b42e7805615f417345078c72375c0dd913e88ab038c22a44fd84aa186226bc55101c6135c22085192245115626b874e886b381c70b8461091204241fd4431888a1a62173ce1f1c2e12248298fe107f610541738510885b1124394413b81c6151409d84d72245101e0368aa48683244c54a420d80da08340248b8a83f7118c0fd8a90841b0d0407241a78016001c10640b181c602c2036c1a7152a01b41a0cdaf03de347a0d3c34100db0944263806c81db015c3ae40a588ee1fb2036c06d00922b8a036c06d014a03b4031800f1b16101c1288341152a36bc0f78181101a1bd2036c0a501da101c0368f11034e102e54a834180ba190a0d3c0e315a901b605280ed00da2a540718ad5224e2b1a036c0ed080e017408d806c814b101c89480ed06823c44031800f1b16029454a8add053e36bc7a3825108f607bc0ef880f1ad64bc456d40a58682101c05281a708590d0680380ec841b083487d42e380061cf43a683db0ac220246d1425980ba3e020fdc0d307a10436171865a81db03b47a381df1b5e07bc058840b086a04342b383031b1602940768f471b5e07ec024840b068211540ef81ef04b210c222ac0290aea385c716851088633e6c47543418ace0c0c6c58f4703be36bc0f780b124fe2b9421a825995b23e6c21888f4821b102c0768f4703be36bc0f780b10092096408683411f3614fc4a643419e8e077c6d781ef06823e6c4734341872a3e6c22988f2821b02c40248ae11e8e077c08380490c7e043212ccf4703be36bc0f780b10b9a09645728ad9068210d67cd894a86830d046d7440b81da3d1c0ef80a5053e02c46d78049016a102c22a84351fca11b69a38160886b02941ba880715b610d456144558162102c7a381df0c7e31241ba8107021b2b145739081046a0432205c0b115ca2bbc14f8daf016a2b641a0c1ef0aca0d042b985a707b614aa1a0c5a706822c02061c67f022242ea05ad063255e02d4061430d8aea12243bf410d861a0582076c10d01da012454a882115c90436024810d01da31241d2d27b15290e86027892c873f077c1d240ed952a2f7c076804918520c1493f8251073d03b6052810d009230a42ba906306ee08dc1f58ae10baa03b42468e5f09aa145c16e410d952a0e84086840b00ba20ac052842d80ba159c18191d1229a1db422484710dea0e04216804f1b161152216c0291c0d102e54a810d00ba20ac1d08a95021a069e181805d0ace1db437a870b24fe362c33e8c3c821b0e8454a810d034d0e7e6cb81df1ad632ec0cf894286eb0c0c36841a7814a01240d3805515b200a46638988834f01240d380a506ea458c1cf43758606102a0d3c5d90ace0c0c2c080a5009210b402a83750036069c3958826885b012405285cd060637e4205c6d108d90e8654a83a1239a0e8454a80a500ba10b4006804f00ba2fd401485750b4e102a275c289196646ba216c5cd04b21a945f9440b800639ba1d0ca95021a0e821d2c23519690e860248a95014a10b41d08bef124a0c1493f8e0b18010e861d08c29005215d44c4853921024a9437483a508162b9a1d0c05507420e7e027839f12850e8602a8565074211b61cf8932885b0124411841f801a2a521bac37513950e861828612873f1db436e40a590322a54052839f226a28121cfc0a510322a5403580e3140601ac13880a50016001c4fe8eb5073e27fa052c04910322a54052865500b6107a052c04910322a5403580a501c6190c1c8c05b15c102960248819152a01ac031800f0016001c13880a500b62b1475a846d0d62209a052c06b0722012440c8a9508da0294291439184e211b4036417d80b6014c4df406d80c6003c6c58445009e1bd4385867d17ee49fc60f406b8092206454a806d02fa01ac27e842d0722169c216406b82fa01b40358819152a13ac1cfc04910322a5418185670a0e0e7c6c58a7e873f159c3ae839f068311dc12985410b2216bc3ca82890eee0d021cfc3a1073e338a283c29f1b5e3d1c6c581ef03be299c1298477030235ac3798a650eee34e20bec17d10322a5489a806d14e910b689a8a6082fb01ac03685670606206454a817d085a15d41288f471a2e34e40ef8d6b150510b63818a5a82fb0c0c0be89ff033e49fc65e8a0882fb232c8b189fe80db157c0248819152a01b40be842d00b605e486c874d0ece05220bec46d0abd01b60248819152a01ac2af846d02fa01b402d850680db159c181804910322a540bc8d8b00da31320bec25302fa39ac37a86ac8abf157c02d865590322a54283cdaf03de1902052c56700b60c0c40c8a951cd61bd4283865522c615d402780a51a2e34e44af465580b6000c3a68567060602946c5893b0e420edc414455f80d6012440c8a950d3e014c35e86550dfe1bb42af46ff86160c0c02485791b5e44d468b81ef13ae498421382350e3224fa376c2531b5e3d1c89a81ef03be275c0c0865d0dda390449f46bd90322a54035856706060124358882722c615d468b8303128a34e47058c5c8d63159c18185070de632ac7448ad30aea34e4573469f8a461cb232ad135184d) (ReplayFast.packedGroup 6 0x18c2be870e817f04640188405020202fc2bc848d21b6390c2618a950ca2195c02c8143051204cc2e08d0b03ba073c0f79191010502fe0188119080a040405880be820328cc0358a24817f046454a8031080a120413185d500b2050c2fa86370b821cc42388d0b1c72110c26184d50892194432b82890266447c0ee91c50cba07bc103809f05da49ac05f81c70ce6020c22d879d076e04042938315121118de2fe863704aa2f42202c305080918f62fe8dcd00a118de036881b171d187606e82f5043a3a0c3b74613953a08d455e44819f1a229471c43698a5a3fea151c5d30af20c148af82a3070a1202151c579091a0a8c8af85d301c6436c22184e108b2135c022836925761a1c94782ed0c7917b61498552884f109c2f645f19d6a134412f4427884e222a2f6c02503621dec2be8ed91d4e06521b2c2930a810c6e34e92a080031e4c0004031863600c428f8365107d0c6e01882510b4e0c6c04a80b11b2e07a42d0459f803a15bc2e78e4f08c2167c21a82bf21224b1c21f88990479056e00c81e902b50dc62f883710c6d108e2d48c1c81fb03f474f8371845e473a18dc3410a3e0d940188423063618741b84423863600c428f84230aae15d43098a2f1462169c2f646dd80ae25a22f6c67704a6173c2ca85910c32340c3d184710c02188c2a982f9052608bc54a85ed01c61b46331844709864c0a309c031140a06844b08cf51d3e282a211c51f0636108c515459f886a0a12211c03124e6173c2ec83051da2158a18dc31b0af215d4018851f084625843098a2f145a28c42d382530b3d184e67a86eb006206840af82351d3e2a0a211ca791452108c53b4511a65e15521b8c2510c250d962d48a8084bf0dc4288836504be340218dc38d26761b4418d803104a23414309c031012a16cc19e805d19ea2a540718613004a46fc4678e5314511b4618d838d267602541c6805d152a1b4407186128da3457c2e9800b0ff50c6e018825106360c141c6933b0b66244c54a80e3004a35f435ec2f9012a015c953431b8062094418d425f882a097a18dc38d267600c418d88410c990c6e18d803088233f546e141cf839e104218dc38d0d7a0c6c02d912f150a1f7451846bd800233d43868f4288230f3c20c84110699193654188df1c1628ba18dcba718f60c6c4ae448189021932358c3bb263100c61a080308d5b07bc02843418b4e16cc05883408d4b09542fe469f805615f47f490ad07f643b48c58e34806309e4015857d060a00c4244c5d309111a2e2be85d3060a00ac244cbc30ac500c613c851f006215f42448277141a29fc2d4867d94fa09542cfc6770b6112262448a8114fe16a42be85cf0056000438685910f463a541498a9501c64a248c44489950200ac2be85a9091228bc3db8a82891316a4015857d091220040cb448983de16441ff87a307aa4a247f440318a3e00c453a40d7805615f418291f51dce130400b836f0912018c7c98a911afa0fec06b90f88a57006c74942d980323a4a13cc51f147100c60188abb032700ac1cc91a3005614ac2ba81b303260b642b4891b04c209e42cf465b97d24c845f540318062196c2ba867d01622a540158a2b0e362e9438782550cda19fe23885fc8cfb00ac2ba830501622a5438d805d0b02389c33e87850fae31e233ec2351da21c3a32dcb63006202c454a805d0aea0c14713804f17c5195622c8bfc86e313fc1b8461d8ae618721b3c06306cd14a62b585288423155c10843658a9e0d9230ac4610c2918e62bc93228c6b018c94c421b8afa086a288c5750a2112d61e090e282d315d40b440978a9e025a15fc51b057d0c8e2748322870f12d41c346338a8e4422179c2f32185187e2978f38859b156c16646138ba646822e4c5cf0c6516fe00d861e875f0f141d745a180ae259a2afc57915e114ae2bb8f328a4716a497d451780123fda1a1c3431e35141e0318d9e88bf15a4842406d82ae01b2134c26924b109661dd868a82372f9c08d85a90a0e2a54267845f25560f5412c445f8a2e173c2b28293099e01742d48575005209641ea8355061a117c92185b88a2f0a4c26785170b8e2d9a28bc293099e16a421b85c717d1141e2ba802901c6141c2e7845523120c36241830c8a0f141c54e44eb8b5a13ac21b45079a92468c2d48abd0fbe2afa1cfc289073e076208dc0310236141c2be82850056281402d8aa71f321f5208dc0310a0e046c2468471005615f428b85cf0bb23b4487945178a2e29ec96a8c168a2f145c2918e6b1f324582291c4fd14f1146611a91608a2f13f45cf411b805615f41c68fe9215a0fec87683d50a2e2a5402e8ea90236305a28bc0e30641141e0188a370ffa2f8209dc05b009d00c61c6813b00620dc68af8575086a14442448370806300c409d44358ace15d4268843486e30dc400292e31c2d0dc61b6856719463942018cf1122be381c1cb8d0100620014208908f04bf15d428887d11c5a0bd431c413b827627ec02d87fd02362ee209dc38d0276457c173413b82762a5412f8a8100ba10c20d5c5750355097e1c6933b0bf504ee0de8371027506f6071825f230200ac2ba85068277038c12f802b12360c2400891810aea34d42388489037a04ec28b862314fe1724540437181c6097c8c0802b0aea0dc4283c5590b9e141c0b481ab0612038c008813b09121384190437181c6)) (q (ReplayFast.packedGroup 6 0x18c204dc08f0082017c04d91a31415026e12a809b0b4a186417c855308e208d4149812b0afa059c508412b800e00141a98355231242b41f685cf1df2476450d409b800e3e240028a3f0afa402c1f383ed04d2173c542915b0f6d023e02080438062298a020c05f0082010a035c0311715010e003806b1f12010c128920b0c61010e003806b2346001404d8ba50b4a0c1412a842d0c321fcc04a84710512014c0218b0b1346076c6da8f1a808719dc7c4857d07263c547f490ad00860f541f680e907fe3be404c808f0882220427488a481373e245d3406ba34600c45c7825500d62d741408a95016218da035c03123462e3c12a800700d62e442d2842d0c320e4c54a8471033234d478a85cf037a0d5c5c6868f171101ae00385d5016234d433f8a948083010402f800700d6026c95086f319563cec12881f500720a048d183cf02562d5c4fa8c7f09d20c42095c179198608a46cb82890466077c0ee8cbb041e066c10382c7052a1c4427c409b8082017c003806b02f200c43438013079e10ea03dcfb9201607bc1ea83fe8083017c8d18007000a00c4020826300f63e2404d8bed0b4a0254029805913722c9405984e902ce120c82a84408137095409586770b4a154c04a828903b607740f7820f07fe081c04d82df05c222aa095c0071f122f9a05fd1230a3a1c142a88483088101ee5e882550a4e2f4c0588a9500b20402020c05f000e00142be8041017e01ec2d280f11f72402c8f083e7049a13a478d82c50255093600380050afa402c1f383ed04d2173c7dc81ef07aa01448d187e280f715f48d18007000a09347dc900b03de0f541f383ed00a209a45ab85cf09d23c6c63f9123009e01ec02989f486231724059424d8afa001c002824d20160f9c1f68b5109d23c6c89182c58a3a01ec1e942699a6a120c8f48f630aa1093612a857d000a01642e293491b0502fe02f8041234600c405f8ae901e316943f983930b660a240cc8dbe817f00c45754041a346001c01885d51f1234d42388041013f02c454a40418afa001402c81430bea18f42fe85c50e620f541f283d9048e095412686b71a4e3e4c89f8197180603c41ab8199008207bc18983110d76251404f8503094a031413440858af2174c1c2834c80bf021402f80bf058a0d1c50f86df14610d1e1a383cf153910b602c82930d210d1e5bb8b6903ea0d1c071881d16350d1e95086f31956442c58d84e91e36436c5d584ad1d290b1604280bf058a018c0718347150210b436fc5a5107d10b62d2830514220a4c3f986df14790d1e1628085017e0d1c1e7842c8a3308ac26bccab0b5d10b62d284250bf6499a1a3cbe701c609441408b50858b021402f80bf058a28342d2839d004a27ec2d685910b6632cc641834d22861e4c46f42c5810a017c16284d70a320e7478d83b709d216946848347085a11022c3c471088114661e78518869b15e424685d321b64a5c22184dd07620d3475f8d8e8a33169494e8a8a89af017c28c839d09d2436c0428263222a059c78d8d091b62428c1a383ed0b9e135c22091230972090485c81d923c2161c3914519858a021461a80250b4a146458e849b11f9146602c82930c2e1a443288787176d0b16042805f017e0b142748f1b02ce44541ce90db004a098c6848db1068e0fb42e7844122462e7436d824121721c8c44f81da858b0b1402c8a9a858b171464192a1158108860b391151b6102162be805f010a018c97480bf00be08840428a0d01c6282c2d282550aa60a4c4fb422180be02fc11082c50afa021403192e901c62a2402c82930d222e92202c5a50fe50b1605f805f044215f437f840500c64ba40718063005615f46d88fb920160b142e7843d03de0f5478a83b300a20ffc1ab83b716a60c4439785188dff02fc02f82210afa021403180e325d200ac2be8fb9201607bc1ea805107fe2cca110c08501c6088458d86eda53e1a767dc83d50d590886071806316a200ac2be80590b8616e46598cab1b62173c36d8ea0810b00ac1ce405f817e00c4042805f01c62a5450080590b8a320c11082930c2e2ad2110d2a117a5017e042803100be1a744d38a2504422d7234ec03100be021405f83050d0e28cc53482510b4a10243de88d48d0f00c432b85a50b66025467a8053254226ca32bcbd30442277a02fc085017e00c402f8a2516ba18de1e78b908523095c342405f80c2021405f80310c6e28cc53482510b4a0be42a98095067a0a4c148805f033613e231bc0bf010a4cec01885b319ea4a8455a45e584aa149e3428ab488772f4c4a38251267610221e7c2510d09021604280bf080a038c54a8485079e018c2be830520e10f3e0188ae905171114385828b1d29071e2d285fa810b1014031802b1d262a542be80bf00620c140428a251722016414984450e16158c74a85d3171d0216015857d006210ec78a8fe9215a0f548298a0100b2014422281ef0dd21eb41e7819900863bd404240bf817e071c273852700c634248588f67116a0b944188e348a4f3e240e3448189ce1754182857d005643cc5e18063127a223c16e85e50fd1071e2ea81c70a4e018c87941c7817e10140588a95090a00c40e384450dea0c540358bcc820312040e340bf823202fc08085278062038c54a81c700b2120622286f5039e0c569508b5c839f01b455a41c7946601b45124101817e) (q (ReplayFast.packedGroup 6 0x10e3c081aa80830eec3a282ca806300c4042805f008600c40208069011a00742b7834309fe03ac50883c7017e456c307408d80d2010c046805f1422045436f8a1c80d3010c018804100d2007427f80eb078e0f1405f85f10256456c5408a7f05263a5438584450cfa04f2034c04300be01a414984050dbe28f2034c04300be010408a8a4f147e2a1c12b92cf0ec24cd44be405f8062120406b805f00d1035e27f80f101d501a60218031090200ac2be8a8100f629fa021c0d700d200c4021819b09fe03ac1e3804101e20edc10d834324a63ff40ef86851332161447d40d780d200c4021819b09fe03ac07883c7017e0d0c59389a124a600e2034c1c70062010c02c84ff01d60f1c05f80f117ce0dc402040438062035c0468115008602140348b57079e2c92034c0d701d2023408a80430082095403485a5079e0402046c031008213a478d80e3222a0ed48518ffb07da02348914101823207a4080899880d30454018804100d2365c79f81e30512077410382df16a213a4071813080d304540188041164e13a478d80e3222a4b6c1da83b71ff6248c1f689bb2246014c060813300d2440a074c04301ae00c4042804101d22ccc5db911504a23fec01c89c681d303a40218291176903a602180d70062021408a8041166a2ee4611911504ae3fec01c89c88087035c0188085022a010c5a8802b0afa01ec5a740d78062035c042c3050109035e07480d700b234aa08cc1d903b60b4c19288a081af035c13181150232207c5f6411984aa050c02c8107022a00c408c81ef00a21a441ea82891a120ec40ed84dd114a4a4c81488a90b5622aa08cc1dd05121a42074c0d704c604540188119052603a47aa8bb681d3169433b8293020e050c97c92ad098634241f680e9029e22aa08ccbb91076308a08ac0310232139c7c48f671a1242c403188b507a60d1428a8e3481af1bb4018406b983a0ffc60d405fa346174c2468579008200ac1cc8ddd1e2a2f0c94690ad111618cc1c54043805600c4071805e8063010c0358115054600c4574806b022a010406b856f003a4cec30740d78546056c12a80d682b7010400e85f081af056c018819317a62f3c06b8bca8327010400e8031060a00ac99d855315d60a4c6a08b4082b70a8c2cf8040822b00c403580410ade1754058870f168243cc2bc8059022a0dc45e8411590762ad2035c06b079e073a035c031008201ac2b48193022a073c128815b0cad073e08a804100d6064c2b4803117a63fec4d981bd80a610c208ac04100d615a43e4410180a60252035c10126760c6c0354101820200c462c85d500820c142bc88351aea1fea080c06b02024bac641933b0b2104060358031016220ec5a0406b80d600c40808bcd00621a2c601803100821a2c63085a5005616cc2aa85f520d62d0402982d913b904060358031179a00c408081150d3d04062be8041060a1d8a035c06b006206f40808bcb179e073c5e941018bee010421381f508e204020fac02b0afa40f47f441018056010401886a516820b6499d8100837b01ac01880410b9e06f45e986770b4a09542c885af0fe6186417c87a30f720a4c238822f0c022d0431180e30da2357a0dec2830081040604a809b80a62622035c06b013600c455a409b80621a7c23886a501622d02035c031008217545e6856d21e50106020806b01360d0c27f80eb0336086c1e383c501e202fc0de812b020228ac0fa82570c9907d68df915b0679040651e8101143d026e0188a6300d7026c0fa806b0092482c18d406b80d607d604d804100da07d41a1819b037a094432184c700b22d2a10dc0eb09fe3b1c012801706de14143368d2d07da0f0a0fac09b008207d403682a300622ba20fac04103ea026c03682a3086a097a0fac09b00da0104151803100da20ec54a80e303ea15ac1428461072e1854241823c83eb0a440368c551982317a04dc041013607d410d84ff01d6066c0788b66843701040188b5d171e086c15141f5813601040fa834309fe03ac1e380f1017e2da42168b0a83eb026c03541cf84aa035e33b85a50b61026e020809b01ae13fc07580f117ca066e27f80eb078e02fc1e28ec70bba18e495d83170639035e04d80410062066c1518bd105ce00c402082a318c200c42be828518ba314c2d2874701ae25120cdc04100622f3410d8c58813701042fb809b068613fc07583c7078a02fc078819b037b148412f419b8bee04ac080c19b195604020cdd3310b5d04ae2b5828508c21a5c1b5823c820317dc710865b164503c678a8fe907da3ef205fc12d1fad026e020809b016202fc2fb803105ce03c205fc09b016200c405f80f18bca2f4a05fc0b101c60104018857d00560a1466380f1017e014c4ef40bf81e21b6c3c2409b952a010401880bf013604ac08081c717a504060808a948257018c2ea90f3039d02fe02c803110220a2a04dca950bee010401880bf0a1204045e98bcf0b4a026a080c5f7008215f401580d70fea07bc015857d00b209546c185c4817f016401881010baa34d423886a481370a4c21b405f82ce017a047c57d000a1a74805405f89d23c6c94f90a307da02fa020c05f0082023c0038031144a3e2451886df143e15f48d18a2f000e00c45128f891462169400287f305120a4c5078fb9201613a48f08130811f010402f8007011e3e2404d825122b6) (ReplayFast.packedGroup 6 0x2a540c9814f00ae0184020801706de00940188305016a004431288b7076e14540e28469012e0d3c1ea86a0838b0dbc1828017004a02d400888b70c4a14540fd40b5802e0dbc01280b50aae34b433384490a2a07120e3c01706de00942318a91083a187205ac01706de00940188ee7016a0d420a7c3050082005c0128031029d064e0698a950202010400b8025060a064c008898306de22dc22486250a2a00940d381c58b4e0edc89685551bd6335c3a5847109860d3c1ea8fe119e214f47e18a3e8327005c0128031060a053e29693108203040402041158a9e10745484101802e00c41a4806326222ada020c0310202449c01283050e86053c08081150082169c01283050062449c6be8193004a071402b83bb0aaa435c3d9857515f907164c68995046e11c43f341938d9a260402b83bb21ae2aba0a7c025060a00c408091271afa169c0188555088a015c4c54115806204048938025060a1d0c020810d80da2aa2080c1010082108c41f4101820201040128305021a00546d7836903de271402b8640821b01b45b9410181a62cba06ad09b03b902d629b8b810a9e053a020c031022a449c08080d5004a0c1405a85791afa071c68b898300ae010205ac031022a449c08080d5004a0c140c98d7d021a071c05a8ab9046e418c23883d51306015c6a28ac0816b00c48938daf053e2ae42ba823706ee418c29c80b50a6e4b8c2cc859d038a37f2086c025060a00c48938d7d038e04344c180570776435c560404180822b02086c1c7004a0c1401891271afa3d1c00881df002a073c2ae810d0c9e184c12c846d1345043614f8daf1e8e37447e8866b0219073e01883051a72193c3098e69254a1bac3cf816116ce37b45b241c780622f5a0c9c0d3152904565da810181aa034c0e38101022a2a54018912702b74b640ad4115822a0094182888b0062449c6be85a703262602020c5a9008104562d38025060a00c48938d7d022a073c02d80570afa0cc46f286d4839f1ac44ca92d90fa6259208ac57d207e00941828031224e35f408a80571a72264208ac57d207e0c1469c86b11321010626483bb0082399c6874101838e035408a85a7060a412c60e81010992256c3a587591dc611c47f483d50756015c4c24101983a00941828d7d099215f44ad874b0eb22ea4771805b08e23fa41ea83a3076e27f40fe82050cca040208ac1c7022a169c075802f0b6616543638749159e27f4951847b04aa1e540798ac9105237bc281862708ad010e11b87bb0c1a010a0e3c1c70b4e00941828031224e35f40c9898a838f00c4563415b804a056c7dc419380ae1ac206ac5a70326009418280631afa155c4c780d51769064e012830500c635f44c780570d622b2a0adc8a31fa2461c8f08fea829f12cc2a59060826739cc6f540d382b6005c1b78bdf020e053c01883050266064c0698c9500c622dc0b68449039e01b40e3935d026600c45ef814f02b6041c0c980d3002e0c1464a806302da0dbc45b8449039e01b46678aea839f2e3c667820d1721064e182815b002e009401881ab17be056c09981cf0eaa064c12b8b8a83eb0c1429641cf97be056c099801706de053c0e78d2d089207d45ef814f02b604cc0e7801706de34b4224821b0499095e3338ffb002e0dbc6968515004a00c41e890ef083a0d3c3b585e303823612126c01706de34b422484c10aba199c01285b31bd6335c386847109860d3c7f0853d0cc20a2414e854104562e3c1178ff5167d086e03681f58b66335c67a84cd14d24bac63041cf86de00942ab8ee706a211c429b8768838f01b42248cd7099a2baa099c15b002e2f7c0188305026632540319311179906ae296816c8267056c5ef81331799066e2be903e82b7056c006814e832701b499d415b97be2ffa0a7cbdf027b00c462440d38ade0dbc1968ec50a2a00947fd83d11b120fac0694133802e0dbc0188f151f2614dc87783fa822b00c43bc40858b4a0d92018c03100520c1404285790911040612d81b5227d03c622286e91b9d03a63cc80d780c63fea06ac0570f99034e0698cfe810b03c40188029010a0fbc8278d6d234e13741da8cff083a03541e9807719f1021604280f118b2094406b933b0c61035e058840a810b021407480d704aa040499d81ca820315d40188029060a17542b1879300c619b43d58471061a18142a684d50cea2c5472f40e98062021406b810125b215a408a825505f208bc08d80e91799046e00c92fe8203021406b8101022b00c496c87648203095417c80850202046c06b85810229046e2ba8031005208044008db2822b046c55a41018062100c3ce8612811b169c9a04085822a094c0468085107e00c4014933b1b2e142c1f7904f1ada469c0b384dd01aa33fc08080d31b49021608a825300620234099933b2416365c1f783b503be02142638f991ac104ce0e581148257095417c8dd50bb5045601892d915750406018802907de0ed48279197111233fa078c031157603ae2be8de481d33ebc4db408d81d201b412980b1011a1e4c6cb896116822e2c0f4883313b103a601892d9011a2f342d3803125b202c42aa93391641035e049803081ab00c401483ef1d8e086c6b687e109ba3a42046c03107de45ca042c0310a1600c401483ef1ada469c1d880d509ba33fc20e90e10906116c1a780698976084202fc2510bd9))))) (q (q (q (ReplayFast.packedGroup 6 0xfc0d291cb122e2da406f8ba0834b242c5ae8b8901bf069406f403f8af6009c01f8db30282484a152d1dd0e7232ac7ce84c308f2022c0eb82d9239613145b482511f160a9411642d992160b645ae42df87b62a8a16cc47904a20b5e39f859083af080424c829703ae04ba102c20507aa0b4e9058e00840b11e468484c324161fba0fdd1ab12b5030602980c0821f14c48d484f281eb014c49040c981ea081408780c916ea2db41ed82ca821f2e5c3c88b86819303244038b8e819311e431f825505960f6c1f083d7058e0dd4064890b16ba1e4c39f873d0eb61eac38391c903f6411c21786031d2a129c793810f09f50b2e7ce8dc91b5a043c14482c515290b1e1ed924a858b3e741c18dc8819308041ba87f11b5e032454a4205840a2e645cb87a5170d0816198849508f20a0412a820504c60a2c38b84f711710a2e131828108f209bc5c88b6907b63e7437885d71b5909be12a8331092a19dc08e88bb051209ba140cbab23962e3a102c281040a3604144811d1b5a0f6c5c8428187c604d44038b9081eb0a040248285051611e481d80f50d8e2dd45ac8b0d26964afc93b428b972e2d7c58992bf144e042e1f186d281eb0a14024847920761b1c386828b1b4e2d9c58580f5021608b2145c47920760a141628b190516009c2fa8a2e858b11e481d870d0d8e09549a58e95058a042e931810b0ead0b161428b1685474a1c06587a885030a046d382a305572e645cb8b5f08fe3f2c3c987aa8547369c23c903b19ea1c34116828903ba07bc0c08295852a2d9a140c28117322e5c09a92bf07c6289a140c281052a11e45d586d9145d0a56065920b0aa90a0695f8aac8193032423b91cd171d0326140914d0806242c4d38b8900aa0322140c29105021b745124291994e324c1ed8a2485171ec45528ba508ee40ec8fc8002850b0b5c13d4283899a0a4c3ba4205840a2892140cdd900a6269a13cc3e91ef109a61d88d0909ca493212fc04904b7412c5ac425987b63aa208ec47f023909361ad824c84af0d74126c59119160cdc74e8ee484972ddc09a8b7484830f3c5ae42378892130c23a421b935e42345174213805a2c2a107c379094508362e98f812202324a102c78f146107f602e82e28183030479e85c483f711dc752833883eb038c2749236839f0f8c75641cd8092482a0dccba508ee06e481d8215135907262aa875908f23b4c70041c589d20ed478d83d52282161c19c41ab8aaa1cec3978eee834f0f8c70041a387c628aa0c9c4610ad612d418e416d86ba3dd42aa40c986be30ba020c09500020e3402085790056016c0648a06829f0ccc4fe40c9840207346d98f41048e085c46285528003169c0b6819301d601b400080b50192016c0a78005005230e454384490fb240120a7c0571e22331c4c940c980061d6c3a680c9000a394461c83b70892053a064c36d1c0e385c23883d5019105b62d3816c8327169c0b680eb0d9a2bea0b6c0eb04a6102405a80eb071a0104959806d11ed053e21583a708e2053a075c0eb157e169c07587a725b2282a0a7c3d51a0103ae0758029005609e2075c14f01d6169c05a85550eb2068a0a7c51f0b4e03ac05a92d90f9e2832075cabb00020e3408a857d0f8603ac000830b0afa0c145668d3915f103ae2be8193016a0e3402081a901d608d4483916f0dce0a243ad878b0f42091c74685e1227e2ce41ab866303a23c547c982ed08e237ec7ee40eb8afa000496c8d3d0a3e2822064c42b074e11241db866880030324036800101d62c242d4849a81d70e3402088f48003094c2f4806d071a010400088f6819303ac0648575016a00c4182816d029e00a41ca864f0aca34e40d381ab0aa9069e3ac8e6b147e1f9451e414f81d6053c0d381ab8b522b020d3c0b50aaa1d6455f81a38fca2b020a7c0eb0192169c29c80b50c26053a0b6c0eb1561053e2ba93430b662a54375824a81d703240b685a7034602d40cd802b0aea4d0c2aa87c1152a4a9411784491cd606ac07585af0f7215543ac802b0aea053c02b897b12f2069c4be41ab8b661bac2ba8a07039a08040cc81bb036e4bcc0ae81df25ed069e33b83930992123c32585972535068e05a819b0b4e14e420185551cd628220b6c5a7019202d42ba802b0f6e05b42aa8e6b15a22b3c4fe84c907260804367416d880614e43d38a4a819305b40c981a315720d840d485a712b625842c886ab0e5e39ac37587731fe640246e793070b160ee415585bd03c21c0435f80c90075068e0b68ab083270e3402088e502db4b642d385551cd6281a0a7c555005615f496f87b2826700c41828212822b159c2ba83050806412c29c87f881a7007c93640b580622bba056c4450e16424c2fc409795ca010602080970ade095a04bc0d3012e010400b836f004a00c418281330022189445b8367034e0edc28a81150202169c0bc8263089202d46f5805708e20d3c1f992d7015a119425c8241254e1c8a099c5a702f2005c1b78025006215543ac87551a5a199c224842b08e20d3c7f085470c762a440c181c681a7010400b836f004a025c0bc81f51a5a199c28a84c10b4e034c85f8115034e0f42069c025002e07d4018816d17b2034a080c1a31521034e0129163002e07d426086670aa60a240ee81db041e33dc5b881c90ed502d60998692812f010400b802500620c140d5810101a6) (ReplayFast.packedGroup 6 0x3e245c5407380fe033c0718073152a01742d383db1f02133c5d3407380fe017c06780db24162e2c0d186c901c601cc2e9810a83470f5416383b11a120edc21e8cdf00e5033e06781c50b4e1e9c51540cf838a482c0f680cf0346090451241a380fe0cc40dc85910b66320c51585f525422c2a067d20b038a017c03f8309019e1ad40d18b8b00fe0cc40dc85910b66322c8f788cf0bea23e2067c1c5019e482c04a40cf80fe0cc40fe80cf0372269a0fec07f0662414402981b9144907b690581c500fe0cc45c88a31037217ec58d41c5838a036c2d383db0116017c03f830903da42342c880950d92322c02b8e0f134626ac23f82510d7a364c10d41ed8b4e0f6c02f85550e7647bc48841c580fe0c24013801101b6169c1ed805f038a42345d385550e963e0c54a81cb8402052420841c58402169c1ed830b003e1b242aa80950e7601748f78e0f152a243c23f92f3093224520c9c35d1eea1a6206dc07f2416036c41f8b6281eb11fc94340db819a2e2a068c0690389017e03f805f01620c240688b0d01b62db41ed805d124230ac401923d16ea018c12d40db81622c3418484e71f120124684806316b20f5412f8b75257e1b4c51040d180fe017c068807f00be020c5c540d181622a5402e85a707b607f43e240839f121d7c096406988c215ac4178db1075e12d40c980690939017e02f80db153e01fc0418a9500ba169c1ed81fd0419020e03f808301c6174c0e5805b13f1020e03f83db0b4e038c1988375041a015c0f685d301ea006c77f85550e76383c6d1847106ae4a4422184e108b20e3c06883cb2116006c35c8083008a34548bf81dc83e7174c00d80e303e61164102929109c20e3c1e58f0c840b122c1078e0281eb0f6c2d380e3041a015c4d189b11186094435e80e301ea0e5a0f6c0e30fe2260206dc0db00bd072e2d383db071a0a448808f808293360414d820103b20bd410b825d0b45036e1ed81cb155d017e5c5807f00be07b410280db16ee288458685a51dc1036e03f920b174e07b458b80db0ebe052206dc29301b6130c3288a2a840b017c199807f241607b45d38b170526186c5b141ed81c613a406d405f80be07b45c88b8f058e04d20f6c33100fe06e408541c5866215ac23085cf105e07141d788b7096a3cb4034c4dd00d21542085c10b0346072e09a8ba4838b15ac0f6410b97562c6c0858a308373038c27483b51e36428c1fe90cb0a6e0c8c190405fa41601fc0dc8b8b038a072c5d5805f163107b623085cf246e0e5c1d78db109ba125c2588210838b038c1da83d504961c9c0e241b980fe2a8c5b180cd804e36041008f9f03b23f540b3857705420bb41778fab05aa07440f680b7819a3e8a046d20d058901fe05b807f04e22e5203fcb9500fe02dc04681b9016e27e40ce8b8a83730a140068b168293033c04a408d80fe0b4c03f80b7241602340a48e00811b00b414a808d1c01052e2aa84531f424cca067c0cf20a2265a0a4c30707aa0f8c1d88d09076e130c66f9333145235ec516413187663424851902107f902361ea83e3076234245188a2f076e130c2d2847719be1e242178775145228b43a982890aee159464587a303b60df42ff9293119e188c6aa407f972a01fc05b8479001a2a5404688071b5e07bc14f8d8116ba094479388af19f605041ab835d01ee3f44098812912161924832408d80fe02dc0068a9508f2023497e925f0292201c23c8b89171a10a42b9862d02962d7412882d10e0e1d4c19d822882970804147849903ae1084922850d09dd052623c828b0502009c10082cb07aa0f6c6de8b911712052c1378e3704c101fe23c8307016e0034016814906662c2c03f8b690b4a381492f81b8829302dc0068331092a05241428213257e2c620a4c149257e225c5d583d50b4a38020dccb611af62d9205bc0b716e5032623c82a2816f02dc06441a5a1a635da064c0c9172903d623882d68193201c5c540b78192018c00780b701ea01248258b6281eb018c003920b0372134c1e381a51352289c07a8554834b06940dcd20b016e0ccc10282a4816f2e5413180b705b102ee12a8fde816f02dc03181b9145502de4d2807f001608046c081d91ede3f5405b80bb053a07b41f89167262a45aa131c263050e2e5c5cc8a2707c604d2143d20b034e018c0038401145d098e1988495134a037c6d382ab0293098c6d38479207633d4386822d051207740f7820303021a0c5b38d3716d1037e00582011b023dbc05b8edd02420b5481140c98192037c0a48b6f050e201c5b6428794420f8c23c83390e7a33d49508b590af61ce465586c319de130c1988d0921460ff429b853d0db22ddc2e882850c422c34123926282932e5418180df01920a1c16391dd1f3a1ce439e84c319aa33d416982df2096052454a9269062a289216fc80724e90b4e163808d1c010a1e0d18e0123ba3e7464584c314560ecc7c883c7131d06960d182d281bf032406f8b6f08f206945b683db0b4e472c6bf8b77161a36bc19981ef050e2d620d2c47920760ccc67a870d22662d6206fc0df066606942038b5e834b1744845833306ea11e416c82df23ba3e740d287370986132c2d38d9b152a0a7c6d790c70cc10b660248b6281bf037c5cc85a505b10b5e12885a505ad0b6619982a5907e2d7a06fc375060611e4102808d05be3e743898717054a)) (q (ReplayFast.packedGroup 6 0x23c007806b0086034c01880b3224e010c015857d1f72402c0fc839d03fe02bc063807b003e03c436582432366021c17b40f180622bca063c03115e902ce018802b0afa303c805934907aa031c4e080b3165601642fa87d70f2e1e3409940c7818e010e01880430ef1034e035808f001e03c406940998b4a19dc34c83930b2a025435586c50332366c04c83d50122179c7c940998b6e02649a540f1805615f4078807b005600c4893839d03360c1400f80b302b235ec0068a9682b300c492e40f181e226540598a9b00b23d3c04a40f1805600c48938c3f0739034e06380d3130a4c140598a8c81a715f4015900b07aa3ee40f789c90166014459a408783d6021c0ed40b39f7207e40ff857d0056402c66980b305ee0dcc31981bb2261031e2be802b20160f547dc81ef00a60304498807b060a24bc6bd83a080d7023c00780c7016a003c069857d0056402c1ea8fb903de00c403591270cba26340a9899480d715f4015900b07aa3ee40f78031060a01ac4e288a30d6a334c07240d3801e15f401580d3160601ec07841538b4a00ac2be85550b2a1f049528d9b046208cc227844b0b6a4d442db40f18062449c580815b083d034e0de8ad0818f02d47dc857d0056402c0a98fd3018e0164565920101a62c0c54a8aff00f602cc0e28b0081a700c40698aca818f3ee40f7857d0056402c1ea80c1071a0c143eb84450b82000c374870b1a16028c06380c502b24e3c750844f046603c457e807b15f63b4486f8c7081e3170c64f80f1077e3fca0acc4311839054e4ae857d0056402c1ea8fb903de05642d285550b2a1f046cd8231046616d42db85bd0b7619e433d815282b300ac2be830512522564900807b1da2255486f895682a724ac98792a4821316944ae408f801e023c0a9802b1d6a006c70f8e170a6e11c42b3857d022a0fec1b1810902d200042248623016a10ac3a9875b0f46000c02989df0bfe27720a9c08f024905462b3836d1c3e385c44283ed0962124c3038db0811f15f401581510afa00ac3f0808e82a3005c3f584c082930adc6f0412780363bfa07cc4ed25a603e40974115805615f401885671c3e385c219817a801f003c554407980c60562025cbf304e230ca007c07915b2003c031904b000e00c4936800100962ffc007806320963ee40ff88370d1200c40728155139d012e0078063209600042be8ae500163b1c805804b06d618d203cc0791551023e80583d51f7207bc4c780c111e101e65038ad900f20a14015839d011e2a5203ccad900f2049c08a8a00824f15f469e802b060a0454573804f00a6004400d8988822b0454020407995b200c403c89fd140628040cd8a090a72010203ccad9060a05e403c8235024a160429c8ae701d63b446c5412580822b9203cc097005615f43ea802b060a01647dc8011152a007c7a3829f00f204a4158812e8243014c02740418b4e0102085c22f22dd03660588a14819b0ccc038407f958a095c4754071955201fc038408d8b4a16ca038c00900e2023401880d91b0208041cf408d8bb20232038c07118ae02360048031011a17542738f671a12428c1f8882d0a96088a038c071019a2b9206cc05f16f1033600485cf0062139c1028f891ece229c68490a307e220b42a5845b07a638d458880d9041901c6554808d267601c2046c0cd0013002404682011b5e039206fc5a7189102de2d38940811b0024100811703b2360414e8daf1faa009c6b48d9d0c5501fe2d3807080fb11e42aa8deb0e76023203bc35d02a61a32004d2d900fe002499f807d00e308040138d8103b20a240384009801201dc06f407183be01c203fd2d915b201fc4038aeb1b020ccc144811d15d102362249395116d01fe0138aa9040207740ec828903be01fc2d2807080ef08047ea81d903ba009c0f2807705420bb480c8fab05aa02dc6974077840207640ee8121024e3e8c03b83b280ff01fc0048271183901fe00489a501bd01f603f8b7a80e316b42928552807f05446de4009a5b22bbc004807d152a0ccc01f8a2315ba2b7c2c19082807f00fc14191cb15d100fe8e68aea8013002456a8af500e22b841ed8135007d01c695f803f86662bca004c333001200fc2648d810512171c8e58adc807f002401f8ae915a611dc27e403f8b4a0a3c10081dd021601c47ea814905120a6c00f82f71fb6091c2a94009851e002456f8479024a02347ce8b090986075c01f412587aa0f6c44b8aea80fb0804013914503ba3e7c7ea857705420bb41778fab05aa36da038c20103b20774038807d1f4604941d9424186be38aa113c0551241087636485910f8e252210dc0230a85084e1db8728841f005c2ea84611c9e22dc1bd837f1c8e09fc24586110c12447432c420d840207646c0829d004e02c47b388890c5508167c489a502590456113811483fb005c77f41ed806206e206dc0db00c638fa055c57d060a0dbc31a8ce4805300a41f7850b1ada413c8db85570c8a02ac1c3861f19b60c6405c40d1804a0c1400b80d106de3b1c0088eb7116d072e2b58ddb0ea2108433841c58af218bc9c541a3803647ec78c410b9f3e16fc0e540db86de386c7638eb681a300941838ec7002e0dbc3f08011116e18940318101038e03745c2821d09721dba067c331037101ce2e780d080bf01fc039834100e6017c03f80cf055e2e2a067c07300fe) (q (ReplayFast.packedGroup 6 0x1446bd8555019623d2028c555019623d473b88e71d9e23ba01ec001001e014402980a3007902be607801f13cd028e36b8109060e35ec19885a513e6007c63e8c1d1b76073c1ae8ef0807b0004019803d001d02664f0801f180d01864f5801f182900f602885d902120f8c2d28c730077014c0d4835f00c2368c0ef87330e7245e40ed86a919661dc46558267051200ec01e93070b1a08b406284ab0466078437e86fb0d461c7c127862880a30c1c0288d7b0dae000c65f85a518f9014604c8003060e176465f80a300a23b4486f85a518ed028e05185a512b1028e0018cbf00060f8c2d280af1cee258a01ac00f006a00ca048c1a906be00ec0488da2813f0a1418f806e806b00d45724061a27a373c0d4835f012244e201ac03500c60a1201ac3070b9a437c037400f806a003c05d803300022804030853f140101860588a850b52164464588dd0662025402b897907b638cc40591ef14ee292c2b381f308fe2a0a01ac51f006a003c01980b1017608d499d84ea806b02ec573400f800202ec007803500c208d404f88d707b6169c40585ad0b2216bc21b8a6b1966322c65582890aee05840af91ef1b4645b40ef8199148a0d5c00281d50ace1674821832a813f000405d800f100e00d2030c09f14dd00d652f8a6511aa47c45218303046a0bf423c8a671b8a29842b3904b14d21694920843705f238046f58cb305920a3412483e107ae1134228816102be0824392400f801e018401a82350066041c051805b1cd617e435d86810f4e1c2c10485a9195e0b2415340a3806600d411a80bb0002028c62480010ffe316a051cf4703be05843728c8b243a3122007c035017600cc051813b046a013c029800f13bd028e11a80a300b60ba2051c09b009d00d60198001017603ac0678daf1e8e07bc0ef83e318ae016c73585c50dd21adc0ae80a3006a38a2075cc6b18ae1bbc63d40cf8a3e250a05dc0330002033c57f80eb0176480493286d70b6502ee05d8aca81d700cc069c27b25a60f2408184ed223e0a7c84486731fb902ee0698033017629f4932915b0b65034e00080330176034c046c2350662007c93280ad00a602344f940d380020cc400f89ef00a6031e7ac80ac81774b4c1e3827a81670b8c3fb4073810601ca047c00b1f1101461af8c90806700040198051011e2a544658a0113fa017419a408f80a200cc04789f70016000403d8f8922b602842e788cb04ae27f2050d0f10ae101ee501800d13f901460008a9500b2171435b8ca71952127c1f1814300a211f405081ef03e207dc20681dd03b20a240ef8651022617e428082ad04621c92019ca070002023c03d8a95000a002c05980bb1dfe01641f1835906620fe402780c700b2171435b85b90d8632a41f1866f01a601840a18051014207bc0f881f70066077407782891a2209240898d071159031e002800b1dfe200c2ea8c9b18a102ee02c83e306b232a41ab85f50e9a0c2c002804f1b1a493c19583b710522b82059c00b000a02cc77f80c680f7000419880bb00f6020c039801f01a603ac04a804f16a9034e1f18059009e050c34a899080f70cc403d80d3003e03ae029899e81a70f8c02785c5191636a46c68b471cee2d2203dc331003e0f8c03d898b02861a5205dc3310176020c039801f018e241409088c0818f016402788f28177240c059c3e300b2363447640afa4460d64498408f811e00040578a950662016402e8055119628044b285a5003e05b44fe40af8862023e000808f141a23dc54d85f50e7a01641f18ca9194e0d648f7835708e22bf456885770fae2c1c34b8d8d15e9023e0478a06815717547968f88813f201c532409991da0264576408f8156023c04f8b448157000402c85b90d8602bc2bd8577017602aa057c001011e3bac38586e91d4208d405780590aaa2bfc2e68d3d1e5a037c05b8741159502be02c804f015e174441e8f2d1f1223b404c8e54815f0164775870b015e1ba4059828903b607740ef81ff02ba433443e88a71fc902ce775870b0dd201641168247032e065459c81ff033205740ef8fc105ee06ec34880aa815f17e409b86ba81572bec47a809987c60d62047ca9500f60002043d011000501ee02c806b88f2329a000c0011551010e0718ce4808315ac2308cda8003000456c401f80360f1c78c80790f62007c1d98f1b07ee103c20b8f7a803f0f1c78c83b30a62068a007c5a50ae10006007801f0086010403580b5005615f403d85650002090c2e5862d26c227540b484871f2608948ae8357033206dc1178d570fb60f3203dc19b141101ae02080b500d600ac2be807b0aca00041fa862d26c2290c0b48471090e3b8c8ae810b0eb500060008a0080f704544fe406b82f2293c534811506c603aa020c0411401010e021806b0062280c015857d060a066c506807b141635ec504406b806229b42be802b20160f547dc81ef141a054c502404380862924015857d00623b1c0a8857d1d8e00ac3f0802f1f72402c0fc83ed150201ec53f855f1cee47fc2a883b309b64c740e8913f048e43c437381a914e9010e5248ec7005615f480580ab11b5007e00f800f015e023c007801f008601ac09e8087015e066c18280991af62b9a04cc09915d102be28f8aea810f025c04388eb011f1f2c05a4087812e23da035c08f003e02d40078ad10f962b12021c125003f) (ReplayFast.packedGroup 6 0x24c01482bf0121024e018850b0126413c8d390f707a6153c02c409f8cce386c06d81c680d715b403540919ffa079c3df83c101460244232924d0472406c2f7402d95ca00b4007856d013e0c1401880970156263c5658aef11e2015c1dd86a700062bdc3a68575015e34e458140af8b520ea2055c09f001e263c02b80af067e2c0204fc09f131e2b2c4028ad8813f003c2b6801d131e037c56c40999dfe393c230858901c60f2c0758d2c80d70054446802500d602260f380b080d7027c0bb402583823572007c179001e0264012801903d23fec7b281d90aae0222012c00f013200c4012806b131e2bfc7bb8acb059e444c1f78215140d01ae05a800e804b003c04c80310ade00743df8ffd004a0edc44481df00d6263c4788585140d0266076800f097a00c45728aef1eee0e54565400f801e00b60f48cf8801f2b64016856901da055c00790c52491003e016856900c6156407681572492263c5778af7222a003c54a402d805a2b62030cf6709ce175438790a30416197c0308e350cb218447f1402d81da045404c802d15950266076811501560054565898f0132194c99a8a0724b62efa055c0ed022a0c1c09180c901da04540bc80ab15dd048e0768115159623c40c98b02819340ac0648af3158e23b405492ce822b48fc08a412191ea161450540f187820f0c07841158f7e403c00e8aef131e00d40858b03152a0a4c02a861681db2b94076898e8113142c1038e9705e501ae0188d6d07de1284044806b02461912089c29f020613b46d7820b0262080c7ee40c98192032c2ea84e7006a3d9c851820b00c20b7471a40ab89ce3d9c85180610baa139c0558e3504161964308857e8217038c2749141088104260188d2d065e362420c909f07a2467471a410184263d9a01ac56f006903f6245843e81f311e44e940dd95862b3c0e789fc804b009400a856f1d8e0dbc06d8e1b170a4ac425c81bf01b903d65208a550a22234a078c32f1a5a0dfc92640c38386030c54940ef845e146206fc05701bd00d60968eff006903ae0698388806b17540968035111d037e1ed86e3076e2f6a06ac5cd08c23bfc7278d2d025a362420c909f07a244741d6854b0bd6125c316838881a7151c25784f50759033e00e8efe8197001c7c440c986120ca2063c22f02d641f2062c251028d02fe24285a11681024684d809103b102ee97e8a768077016c02b89748027004c01d896c81730a7c07c40b1856a0352057c5c5190603f2056c5230f060912051c54707e209a204fce8f03b1026637a870b1cf902460ee81e305360bda014c031005101a62e98068811b1dec0004087819a0002038c071000101fe018912680f3055c000400980120002035c3f10171018628a818680b3155c11e400fa46a003a028c3090b9e15ac230882f0ac612d41d790e1042212ec0a28696809f11840e540438a920f4a01dc055142500ce29a8154803f11fc3cd8e94801f1cc439e8df28003000402f800f140d004e02c80531335003e0098033001e007c01d84b700b2016c0298a95113a262201dc03b0eba2ffa01dc05902fa227454a401f80260004019833103722b2c0218003015a488c7ac82fb15ed004e009801f0722037c04a401f800200cc0098ae5033a2b2a009c00f000200ec027801f0dae0c1c08380230b2216cc645809500a6262c009821b238e2cb47f2858f21be4c7a00fc01f01a5013e0d385a5243a1cf4932804f003e2c0a027c0d318f500ee01980010076013c02c8b44809f014402780950dae318c4538c6a80a3000c9118c088077010c0018cbf060e013c01d8aff160235ec57b404380b22a5201dc00324462b2a01ac45d09ce02fc16086548067003c019803b006a0e940004035806600d4000804300e6298a021c03500660284531808322b500d628f800f006600d401dc303008500d6000800f0046005c0198ae500e60e7403c9011018d00ce01a8a030002201c0194035800207ec019ca07001e00cc572801704360f1c03184d2806700cc6248033006a014c4c540358066003c0008023002e0e7401d854f06fe3a2c08088b6806700cc0008035013601aa01ac001006a014c13d80511cee264c064899480a309ec000803500a602344f7403584f600d201dc0030e7a025400b802301be1b5c8e384d307820f149268e8b09c63424844826b07aa06946d1829906ae06d47114033800200cc8088921006a1b5c2aa40358006025499d80ad046a32fc57f8e77160100ce000800f002e0c0c0118aef15ca471c0438cbf20962c0200fc5cd013d003e503800f0066000400f803b006900f67199101107100ee071805b07ba173c6ec8471088e130c6444035801e007c0198001007600d42e780e30b4a1b64238844709d201fa01dc3e30b9e00d4058803d00a2251c2ec82fb00763152028c5cf044100f60718221180a1d044a3403581c607d41cb8461024e11c475d86d913be014c653401f8a3e000401a801f15c24cec0d3401f801e000401e830706620254029805100c202446bd8555015202644f2801f1819026619880af0b221e8c07a40918aaa014c198873b0d5602a4048809880c3014c18380611af60cc42aa80cb0152264c00f8ace80c3014c18385d90662155439d86ab019602a40488061159a437a028c3070bb20cc40288951118e0f8c00f8927043a04d41754051860e)))) (q (q (ReplayFast.packedGroup 6 0x37a40004081801a3b3a033c35d06be291a009c013000e003c51c8de30599004e06785cf0062004c5098a1500ce020450b4067801e0bec51c4013801e28e417d800d005a003c51c80cf0b9e00c42b6801314ba0a4c2d78cab048a08bc68e803508920bfc23a4013801a173c06780670026095c5234013801a173c0678081012a09b40094067819e173c0168067149e020453d4067801a003c51c80cf0ada0a4c03380ef00fd019e00685cf11a223648bb8067046e3b92046c2550d81011e0068a4b008e29640188a6f005615f4886877c808f292c0238a6f011a28ec00680b90aaa1cec05040b9801a000482080ba814323741ae91c8811b0034007808c808f011c0008a3b0127003441f4047801a292c0498a7706b63f64541800f147615ec2e98046812700340078a3b208223741ae8fd91506174c12b800700160e62046c0a11551019e006835b0b5e4e1c772403d9c9e03c4870848b075900d600680f4805b00b4018803514a22f7c06c402d8baa019c031802d1c6600f4238805d1d322862016c067005a00042b4856f00c600d42ea8a4301022982033c02d00ce0c248254067805a0004033808d006a00341ed801d0ade1554719873b0e9611c46d18e9906ae0cac1db85611ff602fa033c02d0002019c2bb85690e1d019e00685550e7616cc04683db1c6611c474c80930d92019c50b40938a262932046c03514c5011e7968080806b139c40a88b5006a112471a90a305ca342201ac00d0062011c016803502022902041c00d1c09011e01680830062139c2ea8047214634241ea83fd0a7a48343304083806a00042ea857b04ee3cb40414047a2e60f54006802d006a293402386c914f100b60168a388107175401884e7111e3f5c8738f450b2611ba040c00d049901fe0d8905880f73b5423591d480c3003404a404981060142012cffb010d00360128f4f01560034030402f87a601fa006c08d0092021c7a780c905e23e9c006802f00ef00640f48f0f1bc237dc0404061804a0124043807b2146130c2a78f4f00c2032405c83b124e20f5403b80cb03de2d148da8b4f19c62cea03bc07b004a02e41d884150092021c209845f1e9e153c938809300c201da05cc0250092021c03d80931e9e0184851928b0832106c22f80b900ef03047e78055004a01240438093001a01dc56540c1804a01240438093011a00344e889e902c632a44bb40b980f6012420d80870832117c01290a325160edc0498f4f00c22d2c5a280b91336467c4ce40b9801a030c2c2805303be000c0ec873103de3fcc06583e317e5024e2a78549249a1efa03dcf4f004a012404380c905da02340a6800d00f64a7c1d88d09076e13641e98ffd03be024c4bf858513ed024e012830700923d3c043856f2096032400e8de3035e1b848d88ffd03be403c046800d005e02e44b280931ebe261a05cc049010e3d3c012856f060e412c7fe81df011a0184006802f00aa16140018a03024232fc4ff407b811a01240438f4f004a032400683d501b6155c2b780df242202e40f780cb019a030404680250092021c7a7806100f5037e024808701b615bc0468f4f004a00ac05c40db8092021c06d80050056400c02480871e9e00940648de3011a0bc4030800d005e01fc1fe80b9078a13c42a3853d202a2e14817838881b7009402480871e9e03241ea808d001a023c05c8fb903de032c06680c1140d0336046897700921ab47dc40cb801a030c060899e8187023450c40b9a3ee04c2046c049010e3d3c01280c905da00340178fbb0402009c7fd8daf112e09e4315404980922aea044c18502dd01260068647001e07340124035806a081400040478aee205a01ac0cb20f600d2012c5a715c900560d8855b059a00540ba808d04e608042d1400d9e9e01240438049011203241788061017200344a580150ab600940238ff48173012404480c91fe241ec2ad80a712550036024800d004623c2006c049011203240d782ed018600347dd92810402044c0c78273112e18ac7fa8278801b022402480c3019a24ac13880b900920334006890281933e9c05b40c39f4e3ff404782b52069023e183801d002215bc8258061035e470403780e4809301240444061860e023c074806080932aec00780488113030c04480c8816f036c81a40898186022406680b681b70a6469940cd8ab60b347fd808c8113030c0668fa71f7608046c081d9011202dc7ed88871fe9033606180c9801e1d92061c10d018603343b240c380021d9205acb7101fd011e0d88015004608fc046827d04e63f6c5df8047204a040c07240b181c6049a057c079155102ae96984ed02060a7c6d78f4723c249ba030cf890106018c030407f876641141d8407980fe2aec19980788147172c694409f9a7a083c0fe40918ba63ae203fc15700e22aea035c06b1422014c4cc406b80aa25aa01cd22b131500b603680299552003e007826d005a003c2b6806b0052027c96d807f159500a6035800f005a0c1c07d8b0104a6263c01c8a07104a00a49a68055152901ae0358091005a003c4c78ad916020e6c577827702ce2a5499a92ce80d70244185802d001e028c0618ad915ee0d6c055806b0226281c6548a9481573d3c76740a3805a003c04883071af62b644788af706ba3dd437a9224812704844c94091805a003c56c8acb00e648fc5774029a09e) (ReplayFast.packedGroup 6 0x2cec0908a56801b00f4768803d001a495a01ec56d15fe00b42ad856d0ade00344a583611eee04ea016c02d007a003c5e0403d809e012401e800f0ada0d6c050864f061d013e024803d001e15b45f18569001a2f52024c00f0ad22f74016803d001e2f04020c0630ab20d6c05081430e762e6c187403d8ade003c558402d801e15bc5da803d00c64b6c2ab850b014e00b201ec00f0aae142c035402d83d20462010c027020a00cc0aa8545027d007e09280c123ae0aa4618401b82a205c200bc4790201004e23f8132800740c42cd4001800618fc2e7856b08c21344018801b0092000434b8397075a38f418c80e30a1e01e40698aa9005a0afc00b8fbf0bd6165c7894001803e006c00080030c7e173c2b58461002600842a285490a5e1acc03c8aa9057e0f442ef8f128027000c31f84af002614a2010c0010062125a00fc01b0002118401887b500a9006e0bc8001000611840188013002e0e0400d846102f2005c1c08013001e2aa400080030c7e01cc2948a9506ae0a4c00f819f0189007e149801f04b2251200dc00f155218fc00d819f11fe021449d401b8b06031200bc0130002000c31f85cf0ad61184018857f1b62142429480071c9e005c1d683bd097e0ae40ed4017800618fc00085cf0ad6118496386152025004e00085cf0ad6118401880e308aa07d477f9237088614bc24b854f095e3c2a000c4610ad6000407180cf1552173c221847108aa02c400b90990be608ec85382bd0566004a00bc461000618fc00080e3019e2aa42e7844308e202440588ddf166e0ae41618013825207540a081ef1e4e01e2000c0030c7e01a4230853300020c043a8848b009e006a000c461000618fc03485330a5215ac2e78031002e11c42458609003642642f585f30c161834117803d076e3f2420c8389000236cc0098aa9152a08ec8538079056607540f78021031600c456940218006173c2b5846104ca1cdc39e874919ea148c7838c4e8027000c2308031001e2f3401080ad163d000601880030c7e01a42948533002e122c01e841907120c641db85cf08c215ac304801b0be642641ab84d100020aec11d800f179a004c06680ff1d522c7a01ec0030c7e15ac23080311fce1c74254401b800618fc294801b04ea3f9a00dcfc90a363c7200bc0030c7e01a4294856b08c2173c2688031072e0eb471e800725da226407884190132478c00080170ce20ae47d94017a13217cc37c81831ff6429c7a640038006005c0678086802f000c00b85cf08c213440188007116e393c00d8087005b10642b592511bc60e240328f050af612fc10c85ea8037118445b80e30036005c2a580d28037005c02840038006005c0188bc7003601cc5e6401b8006005c0188bc70b9e11840168007003648dc22189bb098611c402b8ca0805b000c00b8031178e3bfc0718b2700ba02ca00bc0030ad613440208071002e393c01e8001005a2f32000c0011e0a06c46f180b4805b000c038803d005a005c02084611d7615ac01880d5163e027c06c403d88c215ac00b8d2d06f60dfc13f84d1006200f424b80e70a7614dc64240d588c215ac03880171a5a0d5c72783b701fd01c606a80710a3e00b206ac071005a01042308ebb02422d02020c461111e0104096407189a20c0c03880e9015d01c62308ebb0b9e15ac268803101aa001c91b8443043e137c0388d871d5e33fa038c56b00620354003820508c20c9c10f92e509a248dc6988ebb09be33fa02ac07100bd000e007810d00622b7c001805115d5000e230805507b6000c1ab86b3116e130c0fe8127026e2322001c4d11b46238439e805d000614ac54a4055805215ac23084d1033e014402a801b1d26393c6968a95076e0d5c07d8471075a130c575805d1a4903ee12886f681e3038c7df850680ab03ac001c0f1000623dc0148cf5033e3a7c63e400386c6000c02a80f101f627b45a6805703ea315207dc8f719ea489202ac055000503c60fe80e321b22a6c02ac05500ba01cc4ef40e783fa005c2b58461025a042204fc56b002e34b41bd837f1c9e0edc2e784d119b618245e6805d013e244c3a680fb1aca04d41ea84c3147210fc29d8c84813f173c0188bc704fe11c4245812b178900f600b8eff116e0dfc2b5837b007a027a010c021179a039c0a98a948043174c0108017238e0cbc07884dd01f9054e2e9805d185e000c1ab874d116e3a8c6b24151845e052e076822a8217042c78d400d801a052a0a6c00d2221051e0068240828b00340b6407d801a01f2052c00d0149050e00681aa827b003412b413b801a3b92095c00d025504de0068812826b00347424133801a1a6a097c00d1ded04960068728824700349994121801a17ea08ac00d05f1040e0068cd6820300346f540ff801a1cd207dc00d074d03d6006855281df00340e440ed801a135a075c00d0b65037e00692a281b7015403040d98062118406a809f021100ce0978033025103361f183df1775017e03c805f16b5032e0068e2a80cf003419e4035800215b453e855714da00d4015806708a600343be4067800215bc4fe4035801a00042b68a7d0ad215bc2aa872f006a2904526806711a100d62298f3522ee00d2033c00d0ade15a403340c382e605c4002906d047d03060068d46817706bc8368170817300342c8406780ce41ca035c06b00c102860068554812b)) (q (ReplayFast.packedGroup 6 0x8c015805700b600ec45e880b12dd003e55d8009001e155c8bc81db035e0a2400d400f9576002400982f12066091c00781da80272aec8bc8009957600241008117003a0594028400983d2001c004800d8136298a004c05700b625da003c0070012004c018805f003e004c183801703da001c004801f002600347fd8307002e01aa00fc013003e02bc7fd800da22a003200fc0070012004c00f80a10e7600c45e0891f164202a41da8bb507aa3994085401f800e002400980310142260c1138ab280030004082401d800235a200bc0011aa5004600080108027001c5eb80098012021c7d3834b0026012400180368027004c0048025003a007c0148f9f02ce005a014c1ed14ae028450c822712ed007e043808b03da010a00ecc63010e004c0048025002a007401b801f14da252c0168c32803f018c043401d810e0024012804314da005e0008087002a3e9c183804a8027002404380312502004c0218a6c80130004043800d006e0bc40d7800900564a7c7dc913f087247840278104801f0a2407a4009810e003488a855b0ade15a46198c09010205144a440078002109455d8009003a03ac3868007087200640f480c70079001e2128009002e00742b4800f0ade001c050873b0aae00347dd856d0ab204c427284db205200bc2a78491008a037200ec001001e10940048fa7004a00a400e801f006e01041478021804e481c0b281e71b31007e00e84250012003c00b8033004200940d7805d003d00ce010801d002e053a010c001003a10940048025002e003c183808b008604c401b84c309b60bb417881af027e008486f857b018646d40e98032804300840304003835e15dc001402180a626f46dd89c6803b00042128009004a0c1c7fe801d03ce004401a8043006e0bb40d780210dc20a240a8403580021094004801d228a003c01a4029884a002400780291f3e02ac021803581de27fa014c425001203240d7800f060e412c0128015002e3e9c2ae806f008600a4075801f0e1a1b84047822f031a30ea014c2ed004e0804014401f8262293426180a51481005e000800f084a00247d38307002e019404a80390ad215b401a801903d23c3c6f0811f076634241db83d500f6007a01ac4250012005c01c800700ca0c2c00781310986139426d9029005e00042a78425001215b42b485590aae0c1c04a8491008a00d4050875902460184217805301f100e60008065084a002400b803705e20bb4185800f004a044c09884c309b64194017854f08ce01340198fed03a6400c05d805500b2048c023806100720532026c4250012005c185800f004a019409884c3006e07741448425001206bc1858123009a00146f180470206018401cc05300710136026818e80cb10940048017006e018e0d7805d840201466c085a3009f0a24026c24701e9005e000842500123e9c183800d004a005400b804b804e35a4903820102ca3eac014c8970c560fa40704017884a00240218049001e281404089fe801f10940049281001e041c0218a068027000401584391f724a7c2be803705e202ec8f081d30209003e000842500123ee494f91e1005610e42be80eb0e1a003c7e881051e3e40ca007d281008627da005d035010d001e918800c800300040058aba8003001c0008425001215f40728013035e00da003c00715b1002e005825100cd002e0008425002e003c0bc8007001621ec01481a100ba2b5a00bc251001600041388017098e2b2200bc00f25060002003c04b002e0144003404b80a20004005827100960134564800108f2051a026c00104e2239a025c001084a002413880630f5e01fc0d8857b045e013c0778807180500de85282972069005e0348bcd01de0002005c00b00ca2aea005c06d002e001c128800f000209c4212817f153e012c0cf85752542239c4fe850b012d001e128806d030205fc050819903de000423c825104e2002c003873b0d8a0cdc8ee8c4301e60d5c1ea8141013a03dc01b80bd009a2342036cc830171005e038800b000e3ad4007806d002e2a82036c00108f2032a00bc01708920e0400580071d6a09442f488e8802f002c0038eb5002e01cc56e857301da000400b807315ba01b4128800f04524b34051912d15a501ce06f800080e30d5c45b8449002e002c0038eb515b1005e00b800080db003c550806d15bd01a6403800080cb0004212800b000e0e64004405d81a2025a028c07d0003024c000404f8016001c23f847323ca0232009c0630016001c0c4400180ca2bbc04380e300a200040278a9880030194005800715de0174043839900a2489c071847f0026020c03a800115190146032800b000e021c1cc807300e22bf4043806904aa0142038caef00ba0194039808700e2095423f801301060144583800115a10146028822f022901ce577805d00ca0a4c08e8071810e013c58040698016001c1cc804f15f5019603c9267153a035c06d898280bb00c456c404f8016001c0318fa7009e05dc38a80559f4e15ec995404f8af6013a028c063000e05dc0ba8217035e02da027c1e7265501267d3800d03660d2c35785770366166c81790312069010e0068ffb20220182020c131021e0ec4322850f008500360069246807b02240ec402d87c604ba006c02d0ab63eec2b480630ab2003401e804114ea04f40908900807b00b400680311f76) (q (ReplayFast.packedGroup 3 0xc00580bf03d200640a4931a80132aec00481e900323c4c08d8517045e00440c280171135002655d800900023e9c00380bf022e008400e4009800a000455d800705da0bc47f882a11b0202fa002c0011576001c06482ed035e000c7898015017e009c90382010c5642dc2a48417007d000e55d82f100023e9c0038fbb0ab601dc05f400195763e9c0028577036615a4789800903ce40bc00182f703fe064416d8000800715a4001903102223eb2004cabb000a06cc7d38f6a800b2aec7d38009240e003c0028023001a378409c8013035a05bc11781db002f0a240a5401383fe4bd2006c00f157600249038007001a) (ReplayFast.packedGroup 0 0x498061015e2aec0038fa7000200140048fbb0ab6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32601 : (runProg 6 (evenMask 217) (s32601,get4 s32601 0) p32601).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z6213 := (m.poolC false [9, 53] [15] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6215 := (m.poolC false [9, 53] [63] 0 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h10 h50 h51 h54 h55 h57 h69 h74 h75 h85 h89 h117 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u16 := (R (R (R (R Z6213 u10 10) u54 54) u74 74) u118 118)
  have u80 := (R (R (R (R Z6214 u10 10) u54 54) u74 74) u118 118)
  have u64 := (R (R (R (R Z6215 u10 10) u54 54) u74 74) u118 118)
  have u128 := (R (R (R (R Z6216 u10 10) u54 54) u74 74) u118 118)
  have u11 := (R (R (R (R (R Z7183 u10 10) u54 54) u74 74) u75 75) u118 118)
  have u25 := (R (R (R (R (R Z7243 u10 10) u54 54) u74 74) u89 89) u118 118)
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s32601 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z4235,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u85 Z1186 85),(R (R Z7045 u10 10) u74 74),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2030,Z7745,Z2030,Z2030⟩,(R (R Z3021 u51 51) u57 57)⟩,⟨⟨(R Z294 u69 69),Z4783,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u96 Z1456 96),(R (R Z7166 u54 54) u118 118),(R u96 Z1456 96),(R u96 Z1456 96)⟩,Z2210,(R (R Z3258 u119 119) u128 128)⟩,⟨⟨(R (R (R Z613 u74 74) u75 75) u80 80),Z6787,(R (R (R Z613 u74 74) u75 75) u80 80),(R (R (R Z613 u74 74) u75 75) u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R (R Z7285 u10 10) u54 54) u74 74) u118 118),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u48 Z2352 48),Z3533⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R (R Z6903 u10 10) u74 74),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1860,Z7536,Z1860,Z1860⟩,Z2628,Z3771⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4367,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u96 Z1247 96),Z7085,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2074 112),Z7767,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3051⟩,⟨⟨(R Z322 u3 3),Z5202,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R Z1515 u89 89),(R (R Z7206 u10 10) u74 74),(R Z1515 u89 89),(R Z1515 u89 89)⟩,(R u48 Z2248 48),Z3328⟩,⟨⟨Z656,Z6815,Z656,Z656⟩,⟨Z1756,(R (R Z7418 u54 54) u118 118),Z1756,Z1756⟩,Z2401,Z3616⟩,⟨⟨Z993,Z6945,Z993,Z993⟩,⟨Z1891,Z7556,Z1891,Z1891⟩,Z2679,Z3849⟩⟩,⟨⟨⟨Z183,Z4507,Z183,Z183⟩,⟨(R (R Z1357 u74 74) u89 89),Z7128,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2131,Z7794,Z2131,Z2131⟩,Z3108⟩,⟨⟨Z354,Z6716,Z354,Z354⟩,⟨(R u96 Z1559 96),(R (R Z7226 u10 10) u74 74),(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z2292,Z3424⟩,⟨⟨Z724,(R (R Z6858 u54 54) u118 118),Z724,Z724⟩,⟨Z1799,(R (R Z7463 u54 54) u118 118),Z1799,Z1799⟩,(R u112 Z2437 112),Z3658⟩,⟨⟨Z1029,Z6994,Z1029,Z1029⟩,⟨Z1951,(R (R Z7600 u54 54) u118 118),Z1951,Z1951⟩,Z2885,Z3878⟩⟩,⟨⟨⟨Z247,Z4647,Z247,Z247⟩,⟨(R (R Z1409 u75 75) u89 89),Z7146,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2170,Z7817,Z2170,Z2170⟩,(R Z3157 u117 117)⟩,⟨⟨(R Z405 u80 80),Z6747,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u96 Z1607 96),(R (R Z7265 u10 10) u74 74),(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z2334,Z3465⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z6882,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1834,Z7495,Z1834,Z1834⟩,(R u113 Z2518 113),Z3715⟩,⟨⟨(R (R Z1119 u21 21) u54 54),Z7016,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨(R u55 Z1994 55),Z7622,(R u55 Z1994 55),(R u55 Z1994 55)⟩,(R (R Z2968 u50 50) u57 57),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4251,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u32 Z1212 32),(R (R Z7050 u10 10) u74 74),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2045 48),(R (R Z7749 u54 54) u118 118),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3031⟩,⟨⟨(R Z298 u69 69),Z4921,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1466,(R (R Z7188 u10 10) u74 74),Z1466,Z1466⟩,Z2226,(R (R Z3262 u119 119) u128 128)⟩,⟨⟨Z621,Z6796,Z621,Z621⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7292 u10 10) u74 74),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u48 Z2362 48),Z3559⟩,⟨⟨Z979,(R (R Z6909 u10 10) u74 74),Z979,Z979⟩,⟨Z1869,Z7540,Z1869,Z1869⟩,Z2648,Z3794⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4399,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),Z7089,(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,⟨(R Z2105 u9 9),(R (R Z7771 u54 54) u118 118),(R Z2105 u9 9),(R Z2105 u9 9)⟩,(R Z3075 u64 64)⟩,⟨⟨Z333,Z5254,Z333,Z333⟩,⟨(R u32 Z1522 32),(R (R (R (R Z7210 u10 10) u54 54) u74 74) u118 118),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u48 Z2260 48),Z3351⟩,⟨⟨(R Z665 u69 69),Z6842,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1760,Z7445,Z1760,Z1760⟩,(R u48 Z2405 48),Z3632⟩,⟨⟨Z1005,Z6952,Z1005,Z1005⟩,⟨Z1896,Z7564,Z1896,Z1896⟩,(R u49 Z2698 49),Z3856⟩⟩,⟨⟨⟨Z189,Z4543,Z189,Z189⟩,⟨(R u25 (R u11 Z1363 11) 25),(R (R Z7132 u54 54) u118 118),(R u25 (R u11 Z1363 11) 25),(R u25 (R u11 Z1363 11) 25)⟩,⟨Z2136,(R (R Z7798 u54 54) u118 118),Z2136,Z2136⟩,Z3125⟩,⟨⟨(R Z377 u16 16),Z6730,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u32 Z1573 32),(R (R Z7251 u10 10) u74 74),(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2312,Z3432⟩,⟨⟨(R Z748 u16 16),Z6863,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1810,Z7472,Z1810,Z1810⟩,(R u112 Z2474 112),Z3665⟩,⟨⟨Z1037,Z7000,Z1037,Z1037⟩,⟨Z1959,Z7605,Z1959,Z1959⟩,(R (R Z2892 u118 118) u128 128),Z3999⟩⟩,⟨⟨⟨(R Z269 u2 2),Z4683,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R u32 Z1414 32),Z7151,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2185 u74 74),Z7822,(R Z2185 u74 74),(R Z2185 u74 74)⟩,Z3190⟩,⟨⟨(R u11 Z519 11),(R (R Z6755 u10 10) u74 74),(R u11 Z519 11),(R u11 Z519 11)⟩,⟨(R (R u32 (R Z1642 u16 16) 32) u64 64),(R (R Z7270 u10 10) u74 74),(R (R u32 (R Z1642 u16 16) 32) u64 64),(R (R u32 (R Z1642 u16 16) 32) u64 64)⟩,Z2339,Z3495⟩,⟨⟨Z926,Z6887,Z926,Z926⟩,⟨Z1845,Z7500,Z1845,Z1845⟩,(R u113 Z2552 113),Z3737⟩,⟨⟨(R u85 Z1127 85),(R (R Z7022 u54 54) u118 118),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2007,Z7630,Z2007,Z2007⟩,Z2989,Z4147⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4279,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R u96 Z1232 96),Z7069,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2058 112),(R (R Z7754 u54 54) u118 118),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3042⟩,⟨⟨Z304,Z4938,Z304,Z304⟩,⟨(R u25 Z1479 25),(R (R Z7195 u10 10) u74 74),(R u25 Z1479 25),(R u25 Z1479 25)⟩,(R Z2237 u75 75),Z3320⟩,⟨⟨Z638,(R (R Z6801 u54 54) u118 118),Z638,Z638⟩,⟨(R (R Z1735 u2 2) u50 50),Z7403,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,(R u112 Z2377 112),Z3589⟩,⟨⟨(R Z984 u81 81),(R (R Z6914 u10 10) u74 74),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1874,Z7545,Z1874,Z1874⟩,Z2669,Z3822⟩⟩,⟨⟨⟨Z158,Z4423,Z158,Z158⟩,⟨(R u25 Z1309 25),Z7094,(R u25 Z1309 25),(R u25 Z1309 25)⟩,⟨Z2110,Z7776,Z2110,Z2110⟩,Z3086⟩,⟨⟨Z343,Z5357,Z343,Z343⟩,⟨(R u32 Z1535 32),(R (R Z7217 u10 10) u74 74),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u112 Z2274 112),Z3372⟩,⟨⟨(R Z670 u69 69),Z6847,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1765,Z7450,Z1765,Z1765⟩,(R u112 Z2429 112),Z3641⟩,⟨⟨Z1018,Z6958,Z1018,Z1018⟩,⟨(R (R Z1920 u69 69) u117 117),Z7590,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,(R u55 Z2801 55),Z3861⟩⟩,⟨⟨⟨Z193,Z4587,Z193,Z193⟩,⟨(R u25 (R u11 Z1374 11) 25),Z7137,(R u25 (R u11 Z1374 11) 25),(R u25 (R u11 Z1374 11) 25)⟩,⟨Z2142,Z7805,Z2142,Z2142⟩,(R Z3131 u57 57)⟩,⟨⟨Z383,Z6738,Z383,Z383⟩,⟨(R u96 Z1599 96),(R (R Z7256 u10 10) u74 74),(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2319,Z3439⟩,⟨⟨(R (R Z773 u75 75) u80 80),Z6868,(R (R Z773 u75 75) u80 80),(R (R Z773 u75 75) u80 80)⟩,⟨Z1814,(R (R Z7482 u54 54) u118 118),Z1814,Z1814⟩,(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3697⟩,⟨⟨Z1041,(R (R Z7004 u54 54) u118 118),Z1041,Z1041⟩,⟨(R Z1974 u118 118),Z7610,(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u113 Z2930 113),Z4023⟩⟩,⟨⟨⟨Z285,Z4715,Z285,Z285⟩,⟨(R u32 Z1426 32),Z7156,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2189,(R (R Z7834 u54 54) u118 118),Z2189,Z2189⟩,(R (R Z3208 u118 118) u128 128)⟩,⟨⟨(R u11 (R (R Z534 u3 3) u9 9) 11),(R (R (R (R Z6759 u10 10) u54 54) u74 74) u118 118),(R u11 (R (R Z534 u3 3) u9 9) 11),(R u11 (R (R Z534 u3 3) u9 9) 11)⟩,⟨(R u96 Z1648 96),(R (R Z7275 u10 10) u74 74),(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z2343,Z3501⟩,⟨⟨(R Z931 u81 81),Z6893,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1850,Z7525,Z1850,Z1850⟩,(R Z2574 u118 118),Z3758⟩,⟨⟨(R u55 Z1158 55),(R (R Z7029 u54 54) u118 118),(R u55 Z1158 55),(R u55 Z1158 55)⟩,⟨Z2018,Z7735,Z2018,Z2018⟩,Z2996,Z4191⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4303,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u96 Z1241 96),(R (R Z7077 u54 54) u118 118),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2067 112),(R (R Z7760 u54 54) u118 118),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3047⟩,⟨⟨Z314,Z4971,Z314,Z314⟩,⟨(R u85 Z1501 85),(R (R Z7200 u10 10) u74 74),(R u85 Z1501 85),(R u85 Z1501 85)⟩,(R Z2241 u75 75),Z3324⟩,⟨⟨(R Z644 u9 9),Z6808,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨Z1751,Z7409,Z1751,Z1751⟩,(R u112 Z2387 112),Z3596⟩,⟨⟨Z989,Z6933,Z989,Z989⟩,⟨Z1881,Z7551,Z1881,Z1881⟩,Z2675,Z3828⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4483,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z1348,(R (R Z7102 u54 54) u118 118),Z1348,Z1348⟩,⟨Z2122,Z7784,Z2122,Z2122⟩,(R Z3101 u128 128)⟩,⟨⟨(R Z348 u69 69),Z5693,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u96 Z1549 96),(R (R Z7221 u10 10) u74 74),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u112 Z2281 112),Z3385⟩,⟨⟨Z705,Z6853,Z705,Z705⟩,⟨(R (R Z1791 u3 3) u51 51),Z7454,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,(R u112 Z2433 112),Z3647⟩,⟨⟨Z1023,Z6969,Z1023,Z1023⟩,⟨Z1925,Z7596,Z1925,Z1925⟩,Z2840,Z3870⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4627,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1395,Z7142,Z1395,Z1395⟩,⟨Z2164,(R (R Z7810 u54 54) u118 118),Z2164,Z2164⟩,(R Z3152 u117 117)⟩,⟨⟨(R Z400 u80 80),Z6742,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u96 Z1603 96),(R (R (R (R Z7260 u10 10) u54 54) u74 74) u118 118),(R u96 Z1603 96),(R u96 Z1603 96)⟩,Z2329,Z3452⟩,⟨⟨Z894,Z6873,Z894,Z894⟩,⟨Z1819,Z7491,Z1819,Z1819⟩,(R u113 Z2508 113),Z3704⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R Z7011 u54 54) u118 118),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R u55 Z1987 55),Z7616,(R u55 Z1987 55),(R u55 Z1987 55)⟩,Z2946,Z4043⟩⟩,⟨⟨⟨Z290,Z4731,Z290,Z290⟩,⟨(R u96 Z1446 96),Z7161,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u11 Z2204 11),(R (R Z7846 u54 54) u118 118),(R u11 Z2204 11),(R u11 Z2204 11)⟩,(R u55 Z3225 55)⟩,⟨⟨(R u11 Z573 11),Z6779,(R u11 Z573 11),(R u11 Z573 11)⟩,⟨Z1659,(R (R Z7280 u10 10) u74 74),Z1659,Z1659⟩,Z2347,Z3510⟩,⟨⟨Z936,Z6898,Z936,Z936⟩,⟨Z1856,Z7531,Z1856,Z1856⟩,(R u113 Z2615 113),Z3764⟩,⟨⟨(R u85 Z1175 85),(R (R Z7039 u10 10) u74 74),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R Z2026 u119 119),Z7740,(R Z2026 u119 119),(R Z2026 u119 119)⟩,Z3005,Z4215⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z4239,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨(R u85 Z1188 85),(R (R Z7046 u10 10) u74 74),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u48 Z2035 48),Z7746,(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R (R Z3023 u51 51) u57 57)⟩,⟨⟨(R Z295 u69 69),Z4785,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u96 Z1457 96),Z7170,(R u96 Z1457 96),(R u96 Z1457 96)⟩,Z2217,(R (R Z3259 u119 119) u128 128)⟩,⟨⟨(R (R (R Z614 u74 74) u75 75) u80 80),(R (R Z6788 u54 54) u118 118),(R (R (R Z614 u74 74) u75 75) u80 80),(R (R (R Z614 u74 74) u75 75) u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R (R Z7286 u10 10) u54 54) u74 74) u118 118),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u48 Z2359 48),Z3534⟩,⟨⟨Z967,(R (R Z6904 u10 10) u74 74),Z967,Z967⟩,⟨Z1864,Z7537,Z1864,Z1864⟩,Z2645,Z3773⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4375,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1250,Z7086,Z1250,Z1250⟩,⟨(R u112 Z2076 112),Z7768,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3052⟩,⟨⟨(R Z323 u3 3),Z5235,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨Z1519,(R (R Z7207 u10 10) u74 74),Z1519,Z1519⟩,(R u48 Z2253 48),Z3333⟩,⟨⟨Z657,Z6817,Z657,Z657⟩,⟨Z1757,Z7420,Z1757,Z1757⟩,(R u48 Z2402 48),Z3618⟩,⟨⟨Z997,Z6946,Z997,Z997⟩,⟨Z1892,(R (R Z7558 u54 54) u118 118),Z1892,Z1892⟩,Z2680,Z3852⟩⟩,⟨⟨⟨Z186,Z4511,Z186,Z186⟩,⟨(R (R Z1358 u74 74) u89 89),Z7129,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2133,Z7795,Z2133,Z2133⟩,Z3109⟩,⟨⟨Z356,Z6717,Z356,Z356⟩,⟨(R u96 Z1560 96),(R (R Z7248 u10 10) u74 74),(R u96 Z1560 96),(R u96 Z1560 96)⟩,Z2295,Z3427⟩,⟨⟨(R u11 Z735 11),Z6860,(R u11 Z735 11),(R u11 Z735 11)⟩,⟨Z1800,Z7468,Z1800,Z1800⟩,(R (R u48 (R Z2471 u16 16) 48) u64 64),Z3660⟩,⟨⟨Z1031,Z6995,Z1031,Z1031⟩,⟨Z1954,Z7602,Z1954,Z1954⟩,(R (R (R Z2887 u118 118) u119 119) u128 128),Z3881⟩⟩,⟨⟨⟨Z261,Z4659,Z261,Z261⟩,⟨(R (R Z1410 u75 75) u89 89),(R (R Z7147 u54 54) u118 118),(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨Z2176,(R (R Z7818 u54 54) u118 118),Z2176,Z2176⟩,Z3158⟩,⟨⟨(R u65 Z450 65),(R (R Z6750 u10 10) u74 74),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1608 96),(R (R Z7266 u10 10) u74 74),(R u96 Z1608 96),(R u96 Z1608 96)⟩,Z2335,Z3488⟩,⟨⟨Z920,Z6883,Z920,Z920⟩,⟨Z1839,(R (R Z7496 u54 54) u118 118),Z1839,Z1839⟩,(R (R u113 (R Z2521 u81 81) 113) u117 117),Z3716⟩,⟨⟨(R u85 Z1122 85),(R (R Z7017 u54 54) u118 118),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u55 Z1996 55),(R (R Z7624 u54 54) u118 118),(R u55 Z1996 55),(R u55 Z1996 55)⟩,(R (R Z2970 u50 50) u57 57),Z4107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4259,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u32 Z1218 32),(R (R Z7051 u10 10) u74 74),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2047 48),Z7751,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3033⟩,⟨⟨Z300,Z4923,Z300,Z300⟩,⟨(R u25 Z1472 25),(R (R Z7189 u10 10) u74 74),(R u25 Z1472 25),(R u25 Z1472 25)⟩,Z2227,Z3317⟩,⟨⟨Z632,Z6798,Z632,Z632⟩,⟨Z1712,Z7398,Z1712,Z1712⟩,(R u48 Z2364 48),Z3560⟩,⟨⟨Z980,(R (R Z6910 u10 10) u74 74),Z980,Z980⟩,⟨Z1870,(R (R Z7541 u54 54) u118 118),Z1870,Z1870⟩,(R (R Z2651 u50 50) u51 51),Z3800⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4407,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R Z7090 u54 54) u118 118),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,⟨(R (R Z2107 u9 9) u57 57),Z7773,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,(R Z3078 u64 64)⟩,⟨⟨Z334,Z5257,Z334,Z334⟩,⟨(R u32 Z1530 32),(R (R Z7212 u10 10) u74 74),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u48 Z2261 48),Z3357⟩,⟨⟨(R Z666 u69 69),(R (R Z6843 u54 54) u118 118),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1761,Z7446,Z1761,Z1761⟩,(R u48 Z2408 48),Z3633⟩,⟨⟨Z1014,Z6953,Z1014,Z1014⟩,⟨Z1897,Z7566,Z1897,Z1897⟩,(R u55 Z2795 55),Z3857⟩⟩,⟨⟨⟨Z190,Z4551,Z190,Z190⟩,⟨(R u25 Z1371 25),Z7134,(R u25 Z1371 25),(R u25 Z1371 25)⟩,⟨Z2138,Z7800,Z2138,Z2138⟩,(R Z3126 u57 57)⟩,⟨⟨(R Z379 u16 16),(R (R Z6731 u10 10) u74 74),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u32 Z1575 32),(R (R (R (R Z7252 u10 10) u54 54) u74 74) u118 118),(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z2313,Z3433⟩,⟨⟨Z764,(R (R Z6864 u54 54) u118 118),Z764,Z764⟩,⟨Z1811,(R (R Z7474 u54 54) u118 118),Z1811,Z1811⟩,(R u112 Z2477 112),Z3668⟩,⟨⟨Z1038,Z7001,Z1038,Z1038⟩,⟨Z1963,Z7606,Z1963,Z1963⟩,(R u113 Z2921 113),Z4007⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4691,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u32 Z1419 32),Z7152,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2186 u74 74),(R (R Z7824 u54 54) u118 118),(R Z2186 u74 74),(R Z2186 u74 74)⟩,Z3191⟩,⟨⟨(R u11 Z522 11),(R (R Z6756 u10 10) u74 74),(R u11 Z522 11),(R u11 Z522 11)⟩,⟨(R u96 Z1643 96),(R (R Z7271 u10 10) u74 74),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2340,Z3496⟩,⟨⟨Z927,Z6888,Z927,Z927⟩,⟨Z1846,Z7522,Z1846,Z1846⟩,(R u113 Z2556 113),Z3739⟩,⟨⟨(R u85 Z1129 85),Z7025,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z2010,Z7631,Z2010,Z2010⟩,Z2993,Z4175⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4287,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u96 Z1235 96),Z7072,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2061 112),Z7756,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3043⟩,⟨⟨Z308,Z4940,Z308,Z308⟩,⟨(R u25 Z1485 25),(R (R Z7196 u10 10) u74 74),(R u25 Z1485 25),(R u25 Z1485 25)⟩,(R Z2238 u75 75),Z3321⟩,⟨⟨(R Z639 u9 9),Z6803,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R (R Z1736 u2 2) u50 50),Z7404,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,(R u112 Z2378 112),Z3591⟩,⟨⟨(R Z985 u81 81),(R (R Z6915 u10 10) u74 74),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1875,Z7546,Z1875,Z1875⟩,Z2670,Z3823⟩⟩,⟨⟨⟨Z159,Z4459,Z159,Z159⟩,⟨(R u25 Z1312 25),Z7099,(R u25 Z1312 25),(R u25 Z1312 25)⟩,⟨Z2113,(R (R Z7777 u54 54) u118 118),Z2113,Z2113⟩,Z3092⟩,⟨⟨Z344,Z5592,Z344,Z344⟩,⟨(R u96 Z1546 96),(R (R Z7218 u10 10) u74 74),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u112 Z2275 112),Z3375⟩,⟨⟨Z671,Z6848,Z671,Z671⟩,⟨(R Z1787 u3 3),Z7451,(R Z1787 u3 3),(R Z1787 u3 3)⟩,(R u112 Z2430 112),Z3642⟩,⟨⟨Z1019,Z6963,Z1019,Z1019⟩,⟨(R (R Z1922 u69 69) u117 117),Z7591,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,(R u55 Z2807 55),Z3866⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4615,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u25 Z1375 25),Z7138,(R u25 Z1375 25),(R u25 Z1375 25)⟩,⟨Z2144,Z7806,Z2144,Z2144⟩,Z3134⟩,⟨⟨Z386,Z6739,Z386,Z386⟩,⟨(R u96 Z1600 96),(R (R Z7257 u10 10) u74 74),(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z2326,Z3443⟩,⟨⟨(R Z774 u80 80),(R (R Z6869 u54 54) u118 118),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1815,Z7486,Z1815,Z1815⟩,(R u49 Z2500 49),Z3699⟩,⟨⟨(R u85 Z1070 85),Z7006,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z1976 u118 118),Z7611,(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u113 Z2933 113),Z4027⟩⟩,⟨⟨⟨Z286,Z4719,Z286,Z286⟩,⟨(R u96 Z1440 96),Z7157,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u11 Z2193 11),(R (R Z7836 u54 54) u118 118),(R u11 Z2193 11),(R u11 Z2193 11)⟩,(R (R Z3210 u118 118) u128 128)⟩,⟨⟨(R u11 (R (R Z536 u3 3) u9 9) 11),(R (R Z6761 u10 10) u74 74),(R u11 (R (R Z536 u3 3) u9 9) 11),(R u11 (R (R Z536 u3 3) u9 9) 11)⟩,⟨(R u96 Z1649 96),(R (R Z7276 u10 10) u74 74),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2344,Z3503⟩,⟨⟨(R Z932 u81 81),Z6894,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1852,(R (R Z7526 u54 54) u118 118),Z1852,Z1852⟩,(R u113 Z2603 113),Z3759⟩,⟨⟨(R u55 Z1166 55),(R (R Z7030 u54 54) u118 118),(R u55 Z1166 55),(R u55 Z1166 55)⟩,⟨Z2021,(R (R Z7736 u54 54) u118 118),Z2021,Z2021⟩,Z2997,Z4199⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4307,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u96 Z1242 96),Z7079,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2070 112),(R (R Z7761 u54 54) u118 118),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3048⟩,⟨⟨Z315,Z4979,Z315,Z315⟩,⟨(R u85 Z1506 85),(R (R Z7201 u10 10) u74 74),(R u85 Z1506 85),(R u85 Z1506 85)⟩,Z2242,Z3325⟩,⟨⟨Z650,Z6810,Z650,Z650⟩,⟨Z1752,Z7410,Z1752,Z1752⟩,(R u112 Z2388 112),Z3613⟩,⟨⟨Z990,Z6936,Z990,Z990⟩,⟨Z1885,(R (R Z7552 u54 54) u118 118),Z1885,Z1885⟩,Z2676,Z3830⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4487,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R (R Z1354 u74 74) u89 89),Z7104,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2125,Z7785,Z2125,Z2125⟩,(R Z3103 u128 128)⟩,⟨⟨(R Z349 u69 69),Z5697,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u96 Z1556 96),(R (R (R (R Z7222 u10 10) u54 54) u74 74) u118 118),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u112 Z2285 112),Z3388⟩,⟨⟨Z706,Z6854,Z706,Z706⟩,⟨Z1796,(R (R Z7456 u54 54) u118 118),Z1796,Z1796⟩,(R u112 Z2434 112),Z3649⟩,⟨⟨Z1024,Z6970,Z1024,Z1024⟩,⟨Z1931,Z7597,Z1931,Z1931⟩,(R u55 Z2846 55),Z3872⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4635,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1404,Z7143,Z1404,Z1404⟩,⟨Z2165,(R (R Z7811 u54 54) u118 118),Z2165,Z2165⟩,(R Z3153 u117 117)⟩,⟨⟨(R Z401 u80 80),(R (R Z6743 u54 54) u118 118),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u96 Z1604 96),(R (R Z7262 u10 10) u74 74),(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z2330,Z3456⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R (R Z6875 u54 54) u118 118),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1821,Z7492,Z1821,Z1821⟩,(R u113 Z2509 113),Z3706⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z7013,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u55 Z1989 55),Z7617,(R u55 Z1989 55),(R u55 Z1989 55)⟩,Z2958,Z4047⟩⟩,⟨⟨⟨Z291,Z4734,Z291,Z291⟩,⟨(R u96 Z1450 96),Z7162,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u11 Z2205 11),(R (R Z7847 u54 54) u118 118),(R u11 Z2205 11),(R u11 Z2205 11)⟩,(R u55 Z3226 55)⟩,⟨⟨(R (R Z591 u10 10) u16 16),Z6780,(R (R Z591 u10 10) u16 16),(R (R Z591 u10 10) u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7281 u10 10) u74 74),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u48 Z2349 48),Z3528⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z6899,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1857,Z7532,Z1857,Z1857⟩,(R u113 Z2616 113),Z3765⟩,⟨⟨(R u85 Z1177 85),(R (R Z7040 u10 10) u74 74),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R Z2027 u119 119),Z7741,(R Z2027 u119 119),(R Z2027 u119 119)⟩,Z3009,Z4223⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4243,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1191,(R (R Z7047 u10 10) u74 74),Z1191,Z1191⟩,⟨(R u48 Z2039 48),Z7747,(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R (R Z3025 u51 51) u57 57)⟩,⟨⟨(R Z296 u69 69),Z4816,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u96 Z1458 96),Z7171,(R u96 Z1458 96),(R u96 Z1458 96)⟩,Z2218,(R Z3260 u128 128)⟩,⟨⟨(R (R Z616 u75 75) u80 80),Z6790,(R (R Z616 u75 75) u80 80),(R (R Z616 u75 75) u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7290 u10 10) u74 74),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u48 Z2360 48),Z3553⟩,⟨⟨Z968,(R (R Z6907 u10 10) u74 74),Z968,Z968⟩,⟨Z1865,Z7538,Z1865,Z1865⟩,Z2646,Z3774⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4383,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u25 Z1255 25),Z7087,(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨Z2083,Z7769,Z2083,Z2083⟩,Z3054⟩,⟨⟨(R Z326 u3 3),Z5241,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u32 Z1520 32),(R (R Z7208 u10 10) u74 74),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u48 Z2255 48),Z3337⟩,⟨⟨Z660,Z6840,Z660,Z660⟩,⟨Z1758,Z7421,Z1758,Z1758⟩,(R u48 Z2403 48),Z3619⟩,⟨⟨Z999,Z6950,Z999,Z999⟩,⟨Z1893,(R (R Z7559 u54 54) u118 118),Z1893,Z1893⟩,(R u55 (R u49 Z2692 49) 55),Z3854⟩⟩,⟨⟨⟨Z187,Z4519,Z187,Z187⟩,⟨(R Z1359 u74 74),Z7130,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2134,Z7796,Z2134,Z2134⟩,Z3119⟩,⟨⟨Z359,Z6718,Z359,Z359⟩,⟨(R u96 Z1561 96),(R (R Z7249 u10 10) u74 74),(R u96 Z1561 96),(R u96 Z1561 96)⟩,Z2306,Z3428⟩,⟨⟨(R u11 Z741 11),Z6861,(R u11 Z741 11),(R u11 Z741 11)⟩,⟨Z1808,(R (R Z7469 u54 54) u118 118),Z1808,Z1808⟩,(R u112 Z2472 112),Z3661⟩,⟨⟨Z1035,(R (R Z6996 u54 54) u118 118),Z1035,Z1035⟩,⟨Z1955,Z7603,Z1955,Z1955⟩,(R (R (R Z2888 u118 118) u119 119) u128 128),Z3987⟩⟩,⟨⟨⟨Z262,Z4663,Z262,Z262⟩,⟨(R (R Z1412 u75 75) u89 89),Z7149,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨Z2179,Z7820,Z2179,Z2179⟩,(R Z3181 u64 64)⟩,⟨⟨(R (R (R Z455 u74 74) u75 75) u89 89),(R (R Z6751 u10 10) u74 74),(R (R (R Z455 u74 74) u75 75) u89 89),(R (R (R Z455 u74 74) u75 75) u89 89)⟩,⟨(R u32 Z1628 32),(R (R (R (R Z7267 u10 10) u54 54) u74 74) u118 118),(R u32 Z1628 32),(R u32 Z1628 32)⟩,Z2336,Z3489⟩,⟨⟨Z921,(R (R Z6884 u10 10) u74 74),Z921,Z921⟩,⟨Z1841,Z7498,Z1841,Z1841⟩,(R u113 Z2550 113),Z3733⟩,⟨⟨(R u85 Z1124 85),Z7020,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u55 Z1997 55),(R (R Z7625 u54 54) u118 118),(R u55 Z1997 55),(R u55 Z1997 55)⟩,Z2978,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4263,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u32 Z1219 32),(R (R Z7052 u10 10) u74 74),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2048 48),Z7752,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3035⟩,⟨⟨Z302,Z4924,Z302,Z302⟩,⟨(R u25 Z1473 25),(R (R Z7192 u10 10) u74 74),(R u25 Z1473 25),(R u25 Z1473 25)⟩,Z2229,Z3318⟩,⟨⟨Z633,Z6799,Z633,Z633⟩,⟨Z1723,Z7401,Z1723,Z1723⟩,(R u112 Z2375 112),Z3561⟩,⟨⟨Z981,(R (R Z6911 u10 10) u74 74),Z981,Z981⟩,⟨Z1871,Z7543,Z1871,Z1871⟩,(R (R Z2652 u50 50) u51 51),Z3820⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4411,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),Z7092,(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,⟨(R (R Z2108 u9 9) u57 57),Z7774,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,Z3080⟩,⟨⟨Z335,Z5290,Z335,Z335⟩,⟨(R u32 Z1531 32),(R (R Z7213 u10 10) u74 74),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u112 Z2269 112),Z3359⟩,⟨⟨(R Z668 u69 69),Z6845,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1762,Z7447,Z1762,Z1762⟩,(R u48 Z2411 48),Z3637⟩,⟨⟨Z1016,(R (R Z6954 u54 54) u118 118),Z1016,Z1016⟩,⟨Z1899,Z7588,Z1899,Z1899⟩,(R u55 Z2796 55),Z3858⟩⟩,⟨⟨⟨Z191,Z4575,Z191,Z191⟩,⟨(R u25 (R u11 Z1372 11) 25),Z7135,(R u25 (R u11 Z1372 11) 25),(R u25 (R u11 Z1372 11) 25)⟩,⟨Z2139,Z7801,Z2139,Z2139⟩,(R Z3128 u57 57)⟩,⟨⟨Z380,Z6733,Z380,Z380⟩,⟨(R u32 Z1576 32),(R (R Z7254 u10 10) u74 74),(R u32 Z1576 32),(R u32 Z1576 32)⟩,Z2314,Z3434⟩,⟨⟨(R (R Z771 u75 75) u80 80),Z6866,(R (R Z771 u75 75) u80 80),(R (R Z771 u75 75) u80 80)⟩,⟨Z1812,Z7478,Z1812,Z1812⟩,(R u112 Z2478 112),Z3670⟩,⟨⟨Z1039,Z7002,Z1039,Z1039⟩,⟨Z1968,(R (R Z7607 u54 54) u118 118),Z1968,Z1968⟩,(R u113 Z2924 113),Z4011⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4699,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u32 Z1424 32),(R (R Z7153 u54 54) u118 118),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R Z2187 u74 74),(R (R Z7825 u54 54) u118 118),(R Z2187 u74 74),(R Z2187 u74 74)⟩,(R (R Z3205 u118 118) u128 128)⟩,⟨⟨(R u11 Z531 11),(R (R Z6757 u10 10) u74 74),(R u11 Z531 11),(R u11 Z531 11)⟩,⟨(R u96 Z1644 96),(R (R Z7272 u10 10) u74 74),(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2341,Z3498⟩,⟨⟨Z928,Z6891,Z928,Z928⟩,⟨Z1847,Z7523,Z1847,Z1847⟩,(R u113 Z2557 113),Z3741⟩,⟨⟨(R Z1147 u118 118),Z7026,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z2014,Z7632,Z2014,Z2014⟩,Z2994,Z4179⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4291,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u96 Z1236 96),Z7073,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2064 112),Z7757,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3044⟩,⟨⟨Z309,Z4946,Z309,Z309⟩,⟨(R Z1490 u21 21),(R (R (R (R Z7197 u10 10) u54 54) u74 74) u118 118),(R Z1490 u21 21),(R Z1490 u21 21)⟩,(R Z2239 u75 75),Z3322⟩,⟨⟨(R Z640 u9 9),Z6804,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R (R Z1737 u2 2) u50 50),Z7405,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,(R u112 Z2385 112),Z3594⟩,⟨⟨(R Z986 u81 81),(R (R Z6916 u10 10) u74 74),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1879,(R (R Z7547 u54 54) u118 118),Z1879,Z1879⟩,Z2673,Z3824⟩⟩,⟨⟨⟨Z160,Z4467,Z160,Z160⟩,⟨(R u25 Z1316 25),Z7100,(R u25 Z1316 25),(R u25 Z1316 25)⟩,⟨Z2116,Z7781,Z2116,Z2116⟩,Z3093⟩,⟨⟨Z346,Z5632,Z346,Z346⟩,⟨(R u96 Z1547 96),(R (R Z7219 u10 10) u74 74),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u112 Z2279 112),Z3378⟩,⟨⟨(R (R Z694 u10 10) u16 16),Z6849,(R (R Z694 u10 10) u16 16),(R (R Z694 u10 10) u16 16)⟩,⟨(R (R Z1788 u3 3) u51 51),Z7452,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,(R u112 Z2431 112),Z3644⟩,⟨⟨Z1021,Z6964,Z1021,Z1021⟩,⟨(R (R Z1923 u69 69) u117 117),(R (R Z7592 u54 54) u118 118),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,(R u55 (R Z2810 u51 51) 55),Z3868⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4619,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u25 (R u11 Z1376 11) 25),Z7139,(R u25 (R u11 Z1376 11) 25),(R u25 (R u11 Z1376 11) 25)⟩,⟨(R Z2159 u10 10),Z7807,(R Z2159 u10 10),(R Z2159 u10 10)⟩,Z3141⟩,⟨⟨Z392,Z6740,Z392,Z392⟩,⟨(R u96 Z1601 96),(R (R Z7258 u10 10) u74 74),(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z2327,Z3445⟩,⟨⟨(R (R Z775 u75 75) u80 80),Z6871,(R (R Z775 u75 75) u80 80),(R (R Z775 u75 75) u80 80)⟩,⟨Z1817,Z7487,Z1817,Z1817⟩,(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),Z3701⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z7007,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1977,Z7612,Z1977,Z1977⟩,(R u113 Z2936 113),Z4035⟩⟩,⟨⟨⟨Z288,Z4723,Z288,Z288⟩,⟨(R u96 Z1444 96),(R (R Z7158 u54 54) u118 118),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u11 Z2202 11),Z7840,(R u11 Z2202 11),(R u11 Z2202 11)⟩,Z3211⟩,⟨⟨(R u11 (R (R Z538 u3 3) u9 9) 11),(R (R Z6762 u10 10) u74 74),(R u11 (R (R Z538 u3 3) u9 9) 11),(R u11 (R (R Z538 u3 3) u9 9) 11)⟩,⟨(R u96 Z1652 96),(R (R Z7277 u10 10) u74 74),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2345,Z3505⟩,⟨⟨(R Z933 u81 81),Z6895,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1853,Z7529,Z1853,Z1853⟩,(R u113 Z2604 113),Z3760⟩,⟨⟨(R u55 Z1167 55),Z7036,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R Z2024 u119 119),Z7738,(R Z2024 u119 119),(R Z2024 u119 119)⟩,Z2998,Z4203⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4311,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u96 Z1244 96),Z7081,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2071 112),(R (R Z7762 u54 54) u118 118),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3049⟩,⟨⟨Z320,Z4985,Z320,Z320⟩,⟨(R u85 Z1507 85),(R (R Z7202 u10 10) u74 74),(R u85 Z1507 85),(R u85 Z1507 85)⟩,(R u48 Z2243 48),Z3326⟩,⟨⟨Z651,Z6811,Z651,Z651⟩,⟨Z1753,Z7413,Z1753,Z1753⟩,(R u112 Z2389 112),Z3614⟩,⟨⟨Z991,Z6937,Z991,Z991⟩,⟨Z1886,Z7554,Z1886,Z1886⟩,Z2677,Z3831⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4492,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R Z1355 u89 89),Z7105,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2128,(R (R Z7789 u54 54) u118 118),Z2128,Z2128⟩,(R Z3104 u128 128)⟩,⟨⟨(R Z352 u69 69),Z6713,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u96 Z1557 96),(R (R Z7224 u10 10) u74 74),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u112 Z2286 112),Z3394⟩,⟨⟨(R (R Z720 u74 74) u80 80),Z6855,(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨Z1797,Z7459,Z1797,Z1797⟩,(R u112 Z2435 112),Z3651⟩,⟨⟨Z1025,Z6992,Z1025,Z1025⟩,⟨Z1937,Z7598,Z1937,Z1937⟩,(R u55 Z2847 55),Z3874⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4639,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R (R Z1407 u75 75) u89 89),Z7144,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨Z2167,Z7815,Z2167,Z2167⟩,(R Z3155 u117 117)⟩,⟨⟨(R Z403 u80 80),Z6745,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u96 Z1605 96),(R (R Z7263 u10 10) u74 74),(R u96 Z1605 96),(R u96 Z1605 96)⟩,Z2332,Z3458⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R (R Z6877 u54 54) u118 118),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1822,Z7493,Z1822,Z1822⟩,(R u113 Z2512 113),Z3708⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z7014,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1990,(R (R Z7618 u54 54) u118 118),Z1990,Z1990⟩,Z2962,Z4059⟩⟩,⟨⟨⟨Z292,Z4737,Z292,Z292⟩,⟨(R u96 Z1451 96),(R (R Z7164 u54 54) u118 118),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u11 Z2207 11),(R (R Z7848 u54 54) u118 118),(R u11 Z2207 11),(R u11 Z2207 11)⟩,(R u55 Z3229 55)⟩,⟨⟨Z611,Z6783,Z611,Z611⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7282 u10 10) u74 74),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u48 Z2350 48),Z3530⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z6900,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1858,Z7533,Z1858,Z1858⟩,(R u113 Z2617 113),Z3767⟩,⟨⟨Z1180,(R (R Z7043 u10 10) u74 74),Z1180,Z1180⟩,⟨(R Z2028 u119 119),Z7742,(R Z2028 u119 119),(R Z2028 u119 119)⟩,Z3018,Z4227⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4247,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1199 u119 119),(R (R (R (R Z7048 u10 10) u54 54) u74 74) u118 118),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u48 Z2041 48),Z7748,(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3028⟩,⟨⟨(R Z297 u69 69),Z4845,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1463,Z7172,Z1463,Z1463⟩,Z2223,(R (R Z3261 u119 119) u128 128)⟩,⟨⟨Z618,Z6793,Z618,Z618⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7291 u10 10) u74 74),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u48 Z2361 48),Z3555⟩,⟨⟨Z969,(R (R Z6908 u10 10) u74 74),Z969,Z969⟩,⟨Z1866,Z7539,Z1866,Z1866⟩,Z2647,Z3793⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4387,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u25 (R (R Z1275 u9 9) u17 17) 25),Z7088,(R u25 (R (R Z1275 u9 9) u17 17) 25),(R u25 (R (R Z1275 u9 9) u17 17) 25)⟩,⟨Z2084,Z7770,Z2084,Z2084⟩,Z3061⟩,⟨⟨Z332,Z5252,Z332,Z332⟩,⟨(R u32 Z1521 32),(R (R Z7209 u10 10) u74 74),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u48 Z2259 48),Z3339⟩,⟨⟨Z663,Z6841,Z663,Z663⟩,⟨Z1759,Z7422,Z1759,Z1759⟩,(R u48 Z2404 48),Z3620⟩,⟨⟨Z1002,Z6951,Z1002,Z1002⟩,⟨Z1894,(R (R Z7560 u54 54) u118 118),Z1894,Z1894⟩,(R u55 (R u49 Z2693 49) 55),Z3855⟩⟩,⟨⟨⟨Z188,Z4539,Z188,Z188⟩,⟨Z1360,Z7131,Z1360,Z1360⟩,⟨Z2135,Z7797,Z2135,Z2135⟩,Z3121⟩,⟨⟨Z360,Z6724,Z360,Z360⟩,⟨Z1572,(R (R Z7250 u10 10) u74 74),Z1572,Z1572⟩,Z2308,Z3430⟩,⟨⟨(R u11 Z742 11),Z6862,(R u11 Z742 11),(R u11 Z742 11)⟩,⟨Z1809,Z7471,Z1809,Z1809⟩,(R u112 Z2473 112),Z3663⟩,⟨⟨Z1036,Z6999,Z1036,Z1036⟩,⟨Z1957,Z7604,Z1957,Z1957⟩,(R (R (R Z2890 u118 118) u119 119) u128 128),Z3995⟩⟩,⟨⟨⟨Z263,Z4679,Z263,Z263⟩,⟨Z1413,Z7150,Z1413,Z1413⟩,⟨(R Z2184 u74 74),Z7821,(R Z2184 u74 74),(R Z2184 u74 74)⟩,(R (R Z3184 u54 54) u64 64)⟩,⟨⟨(R u11 Z518 11),(R (R Z6754 u10 10) u74 74),(R u11 Z518 11),(R u11 Z518 11)⟩,⟨(R u32 Z1632 32),(R (R Z7269 u10 10) u74 74),(R u32 Z1632 32),(R u32 Z1632 32)⟩,Z2338,Z3493⟩,⟨⟨Z922,Z6886,Z922,Z922⟩,⟨Z1843,Z7499,Z1843,Z1843⟩,(R u113 Z2551 113),Z3735⟩,⟨⟨(R u85 Z1126 85),Z7021,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z2004,(R (R Z7626 u54 54) u118 118),Z2004,Z2004⟩,Z2984,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4275,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u96 Z1229 96),Z7068,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2050 48),Z7753,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3041⟩,⟨⟨Z303,Z4929,Z303,Z303⟩,⟨(R u25 Z1478 25),(R (R Z7193 u10 10) u74 74),(R u25 Z1478 25),(R u25 Z1478 25)⟩,Z2232,Z3319⟩,⟨⟨Z634,Z6800,Z634,Z634⟩,⟨(R Z1734 u2 2),Z7402,(R Z1734 u2 2),(R Z1734 u2 2)⟩,(R u112 Z2376 112),Z3563⟩,⟨⟨(R Z983 u81 81),(R (R (R (R Z6912 u10 10) u54 54) u74 74) u118 118),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1873,Z7544,Z1873,Z1873⟩,Z2663,Z3821⟩⟩,⟨⟨⟨Z141,Z4419,Z141,Z141⟩,⟨Z1307,Z7093,Z1307,Z1307⟩,⟨(R (R Z2109 u9 9) u57 57),Z7775,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,Z3081⟩,⟨⟨Z336,Z5330,Z336,Z336⟩,⟨(R u32 Z1532 32),(R (R Z7214 u10 10) u74 74),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u112 Z2273 112),Z3361⟩,⟨⟨(R Z669 u69 69),Z6846,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1763,(R (R Z7448 u54 54) u118 118),Z1763,Z1763⟩,(R u112 Z2428 112),Z3639⟩,⟨⟨Z1017,Z6957,Z1017,Z1017⟩,⟨(R Z1919 u69 69),Z7589,(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u55 Z2797 55),Z3860⟩⟩,⟨⟨⟨Z192,Z4579,Z192,Z192⟩,⟨(R u25 Z1373 25),Z7136,(R u25 Z1373 25),(R u25 Z1373 25)⟩,⟨Z2141,(R (R Z7803 u54 54) u118 118),Z2141,Z2141⟩,(R Z3130 u57 57)⟩,⟨⟨Z382,Z6734,Z382,Z382⟩,⟨(R u32 Z1582 32),(R (R Z7255 u10 10) u74 74),(R u32 Z1582 32),(R u32 Z1582 32)⟩,Z2315,Z3437⟩,⟨⟨(R (R Z772 u75 75) u80 80),Z6867,(R (R Z772 u75 75) u80 80),(R (R Z772 u75 75) u80 80)⟩,⟨Z1813,(R (R Z7481 u54 54) u118 118),Z1813,Z1813⟩,(R u112 Z2481 112),Z3679⟩,⟨⟨Z1040,Z7003,Z1040,Z1040⟩,⟨(R Z1971 u118 118),Z7609,(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u113 Z2927 113),Z4019⟩⟩,⟨⟨⟨(R Z273 u2 2),Z4711,(R Z273 u2 2),(R Z273 u2 2)⟩,⟨(R u32 Z1425 32),Z7155,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2188 u74 74),(R (R Z7826 u54 54) u118 118),(R Z2188 u74 74),(R Z2188 u74 74)⟩,(R (R Z3206 u118 118) u128 128)⟩,⟨⟨(R u11 (R (R Z533 u3 3) u9 9) 11),(R (R Z6758 u10 10) u74 74),(R u11 (R (R Z533 u3 3) u9 9) 11),(R u11 (R (R Z533 u3 3) u9 9) 11)⟩,⟨(R u96 Z1645 96),(R (R (R (R Z7273 u10 10) u54 54) u74 74) u118 118),(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z2342,Z3500⟩,⟨⟨(R Z930 u81 81),Z6892,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1848,Z7524,Z1848,Z1848⟩,(R u113 Z2558 113),Z3756⟩,⟨⟨Z1148,(R (R Z7028 u54 54) u118 118),Z1148,Z1148⟩,⟨Z2016,Z7733,Z2016,Z2016⟩,Z2995,Z4183⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4299,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u96 Z1238 96),Z7076,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2065 112),Z7758,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3046⟩,⟨⟨Z310,Z4969,Z310,Z310⟩,⟨(R u85 Z1500 85),(R (R Z7199 u10 10) u74 74),(R u85 Z1500 85),(R u85 Z1500 85)⟩,(R Z2240 u75 75),Z3323⟩,⟨⟨(R Z641 u9 9),Z6805,(R Z641 u9 9),(R Z641 u9 9)⟩,⟨Z1749,(R (R Z7406 u54 54) u118 118),Z1749,Z1749⟩,(R u112 Z2386 112),Z3595⟩,⟨⟨(R Z988 u81 81),Z6932,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1880,Z7550,Z1880,Z1880⟩,Z2674,Z3825⟩⟩,⟨⟨⟨Z161,Z4475,Z161,Z161⟩,⟨(R Z1333 u10 10),Z7101,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2121,(R (R Z7782 u54 54) u118 118),Z2121,Z2121⟩,(R Z3099 u128 128)⟩,⟨⟨(R Z347 u69 69),Z5683,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u96 Z1548 96),(R (R Z7220 u10 10) u74 74),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u112 Z2280 112),Z3384⟩,⟨⟨(R (R Z697 u10 10) u16 16),Z6850,(R (R Z697 u10 10) u16 16),(R (R Z697 u10 10) u16 16)⟩,⟨(R (R Z1789 u3 3) u51 51),Z7453,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,(R u112 Z2432 112),Z3645⟩,⟨⟨Z1022,(R (R Z6966 u54 54) u118 118),Z1022,Z1022⟩,⟨Z1924,Z7595,Z1924,Z1924⟩,(R u55 (R Z2813 u51 51) 55),Z3869⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4623,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u11 Z1380 11),(R (R Z7140 u54 54) u118 118),(R u11 Z1380 11),(R u11 Z1380 11)⟩,⟨(R Z2162 u10 10),(R (R Z7809 u54 54) u118 118),(R Z2162 u10 10),(R Z2162 u10 10)⟩,Z3147⟩,⟨⟨Z398,Z6741,Z398,Z398⟩,⟨(R u96 Z1602 96),(R (R Z7259 u10 10) u74 74),(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z2328,Z3446⟩,⟨⟨Z883,Z6872,Z883,Z883⟩,⟨Z1818,Z7488,Z1818,Z1818⟩,(R u113 Z2506 113),Z3703⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z7010,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R u55 Z1983 55),(R (R Z7613 u54 54) u118 118),(R u55 Z1983 55),(R u55 Z1983 55)⟩,(R Z2942 u89 89),Z4039⟩⟩,⟨⟨⟨Z289,Z4727,Z289,Z289⟩,⟨(R u96 Z1445 96),Z7160,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2203,Z7842,Z2203,Z2203⟩,(R u55 Z3222 55)⟩,⟨⟨Z565,(R (R Z6763 u10 10) u74 74),Z565,Z565⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R (R (R Z7278 u10 10) u54 54) u74 74) u118 118),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,Z2346,Z3506⟩,⟨⟨(R Z934 u81 81),(R (R Z6896 u54 54) u118 118),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1854,Z7530,Z1854,Z1854⟩,(R u113 Z2605 113),Z3763⟩,⟨⟨(R u55 Z1168 55),(R (R Z7038 u10 10) u74 74),(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨Z2025,Z7739,Z2025,Z2025⟩,Z2999,Z4207⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z4315,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u96 Z1245 96),Z7082,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2073 112),Z7766,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3050⟩,⟨⟨(R Z321 u3 3),Z5196,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u85 Z1512 85),(R (R Z7205 u10 10) u74 74),(R u85 Z1512 85),(R u85 Z1512 85)⟩,(R u48 Z2247 48),Z3327⟩,⟨⟨Z654,(R (R Z6813 u54 54) u118 118),Z654,Z654⟩,⟨Z1755,Z7414,Z1755,Z1755⟩,(R u112 Z2390 112),Z3615⟩,⟨⟨Z992,(R (R Z6941 u54 54) u118 118),Z992,Z992⟩,⟨Z1887,Z7555,Z1887,Z1887⟩,Z2678,Z3848⟩⟩,⟨⟨⟨Z179,Z4503,Z179,Z179⟩,⟨(R (R Z1356 u74 74) u89 89),Z7106,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2130,(R (R Z7790 u54 54) u118 118),Z2130,Z2130⟩,Z3105⟩,⟨⟨Z353,(R (R Z6714 u10 10) u74 74),Z353,Z353⟩,⟨(R u96 Z1558 96),(R (R Z7225 u10 10) u74 74),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u112 Z2287 112),Z3397⟩,⟨⟨(R (R Z723 u74 74) u80 80),Z6857,(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨Z1798,Z7460,Z1798,Z1798⟩,(R u112 Z2436 112),Z3654⟩,⟨⟨Z1027,Z6993,Z1027,Z1027⟩,⟨(R Z1948 u54 54),Z7599,(R Z1948 u54 54),(R Z1948 u54 54)⟩,(R (R Z2866 u54 54) u64 64),Z3875⟩⟩,⟨⟨⟨(R Z218 u21 21),Z4643,(R Z218 u21 21),(R Z218 u21 21)⟩,⟨(R Z1408 u89 89),Z7145,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2168,Z7816,Z2168,Z2168⟩,(R Z3156 u117 117)⟩,⟨⟨(R Z404 u80 80),Z6746,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u96 Z1606 96),(R (R Z7264 u10 10) u74 74),(R u96 Z1606 96),(R u96 Z1606 96)⟩,Z2333,Z3460⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z6881,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1828,Z7494,Z1828,Z1828⟩,(R u113 Z2513 113),Z3713⟩,⟨⟨Z1095,Z7015,Z1095,Z1095⟩,⟨(R u55 Z1993 55),Z7621,(R u55 Z1993 55),(R u55 Z1993 55)⟩,Z2965,Z4067⟩⟩,⟨⟨⟨Z293,Z4743,Z293,Z293⟩,⟨(R u96 Z1452 96),(R (R Z7165 u54 54) u118 118),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u11 Z2209 11),Z7852,(R u11 Z2209 11),(R u11 Z2209 11)⟩,Z3250⟩,⟨⟨(R (R (R Z612 u74 74) u75 75) u80 80),Z6784,(R (R (R Z612 u74 74) u75 75) u80 80),(R (R (R Z612 u74 74) u75 75) u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R (R Z7284 u10 10) u54 54) u74 74) u118 118),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u48 Z2351 48),Z3531⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R (R Z6902 u10 10) u74 74),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1859,(R (R Z7534 u54 54) u118 118),Z1859,Z1859⟩,(R Z2626 u119 119),Z3769⟩,⟨⟨(R u85 Z1185 85),(R (R Z7044 u10 10) u74 74),(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R Z2029 u119 119),(R (R Z7743 u54 54) u118 118),(R Z2029 u119 119),(R Z2029 u119 119)⟩,(R (R Z3020 u51 51) u57 57),Z4231⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32601 ok32601)
