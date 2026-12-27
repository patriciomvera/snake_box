import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s38812 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195205) (lf 747675610851360782) (lf 57349)) (node (lf 11342766245) (lf 918844288233209928) (lf 11342766245) (lf 11342766245)) (node (lf 4899528711) (lf 9297996777246626889772) (lf 4899528711) (lf 4899528711)) (node (lf 663585) (lf 141300398391364) (lf 663585) (lf 663585))) (node (node (lf 25840603766799) (lf 3539321) (lf 7453367393773962166294) (lf 25840603766799)) (node (lf 16174686381) (lf 8855139796094808195088) (lf 16174686381) (lf 16174686381)) (node (lf 61028197556295) (lf 9150566947541339553850) (lf 61028197556295) (lf 61028197556295)) (node (lf 13577380161132188794928) (lf 6567680476157833232392) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 118208171548823) (lf 963859940656201752) (lf 9224119724561060380708) (lf 118208171548823)) (node (lf 8120639513) (lf 7895918118056491204636) (lf 8120639513) (lf 8120639513)) (node (lf 134704470319301) (lf 10335035418) (lf 134704470319301) (lf 134704470319301)) (node (lf 1144052860663316666) (lf 9224317867551502254088) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 86441664369572614550798350) (lf 783720904101576748) (lf 9002902918560800620594) (lf 86441664369572614550798350)) (node (lf 12819325087) (lf 7379481342685233922078) (lf 12819325087) (lf 12819325087)) (node (lf 50033349713947) (lf 1157516374034399258) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326231) (lf 11946278962) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13221568645) (lf 3457357) (lf 7748524301755060109326) (lf 13221568645)) (node (lf 163831125229578) (lf 1144026466477916236) (lf 163831125229578) (lf 163831125229578)) (node (lf 13490512069) (lf 8855419034664868462636) (lf 13490512069) (lf 13490512069)) (node (lf 1597603) (lf 1126008766681628705) (lf 1597603) (lf 1597603))) (node (node (lf 927828394321764490) (lf 3408255) (lf 82470754942998) (lf 927828394321764490)) (node (lf 31339638579237) (lf 7896134284241535614992) (lf 31339638579237) (lf 31339638579237)) (node (lf 8191291231262545068174) (lf 9298276018015710412876) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104664461525) (lf 675614718278418440) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14563877001) (lf 927848736091652124) (lf 7748542328248197529636) (lf 14563877001)) (node (lf 67623924949019) (lf 6862972507520915324956) (lf 67623924949019) (lf 67623924949019)) (node (lf 12617996333166656798742) (lf 13288874054) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 69827243663423) (lf 9530343438) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 270367) (lf 837765199141748782) (lf 7748542345840383574084) (lf 270367)) (node (lf 466977) (lf 9297996769550045495326) (lf 466977) (lf 466977)) (node (lf 1126021967331868874) (lf 1157516374705487908) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3490077) (lf 115462277578826) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13745036271621) (lf 3178841) (lf 6051225692985136201750) (lf 13745036271621)) (node (lf 4228243495) (lf 1117010366271782998) (lf 4228243495) (lf 4228243495)) (node (lf 1486237360290619402) (lf 9371864819434403758126) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 16712081577) (lf 1157562557281550418) (lf 16712081577) (lf 16712081577))) (node (node (lf 936845490254913678) (lf 810737552788455440) (lf 747682207921127450) (lf 936845490254913678)) (node (lf 31339772796967) (lf 6346391613663047041048) (lf 31339772796967) (lf 31339772796967)) (node (lf 14027448525) (lf 9372026973210245202010) (lf 14027448525) (lf 14027448525)) (node (lf 17047404726) (lf 9224110701968642834440) (lf 17047404726) (lf 17047404726))) (node (node (lf 10404369013426501148682) (lf 819744752982736926) (lf 7453367402570055188518) (lf 10404369013426501148682)) (node (lf 4094124077) (lf 8855274910680699322396) (lf 4094124077) (lf 4094124077)) (node (lf 1777753) (lf 725164211931660302) (lf 1777753) (lf 1777753)) (node (lf 2105593) (lf 91269800181786) (lf 2105593) (lf 2105593))) (node (node (lf 1315079681447624741) (lf 954862087988478004) (lf 945864780781600838) (lf 1315079681447624741)) (node (lf 2105529) (lf 9371765736944066543656) (lf 2105529) (lf 2105529)) (node (lf 6376087639) (lf 1157522971909570598) (lf 6376087639) (lf 6376087639)) (node (lf 3457321) (lf 6051207674188580175886) (lf 3457321) (lf 3457321)))) (node (node (node (lf 900803498022609028) (lf 3342701) (lf 9002749780780306956310) (lf 900803498022609028)) (node (lf 3288719405) (lf 6198790635077291409424) (lf 3288719405) (lf 3288719405)) (node (lf 44535388921925) (lf 9371846809433940754486) (lf 44535388921925) (lf 44535388921925)) (node (lf 1639371844329504812) (lf 82472499068936) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 116560313385092) (lf 878287699444989976) (lf 9224263834251578359834) (lf 116560313385092)) (node (lf 12282388631) (lf 9371765728147973521432) (lf 12282388631) (lf 12282388631)) (node (lf 185823505596499) (lf 891787501667663880) (lf 185823505596499) (lf 185823505596499)) (node (lf 1702429936701104186) (lf 7748515291257270468616) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 1279055281669775386) (lf 1144003926154002462) (lf 91266847965222) (lf 1279055281669775386)) (node (lf 12684992669) (lf 6346436652957855711262) (lf 12684992669) (lf 12684992669)) (node (lf 14564368585) (lf 88520216395790) (lf 14564368585) (lf 14564368585)) (node (lf 3178761) (lf 134151425392676) (lf 3178761) (lf 3178761))) (node (node (lf 3691323431) (lf 1116992774085738550) (lf 1126010965705211978) (lf 3691323431)) (node (lf 1459208065542299652) (lf 7822230229749414133804) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 14967038111) (lf 1157532868319674418) (lf 14967038111) (lf 14967038111)) (node (lf 3391797) (lf 9224065669270903930894) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1138821) (lf 3342661) (lf 7305712371992677990414) (lf 1138821)) (node (lf 11342766217) (lf 981894680869027912) (lf 11342766217) (lf 11342766217)) (node (lf 118211393167559) (lf 8855355984270085161004) (lf 118211393167559) (lf 118211393167559)) (node (lf 2105567) (lf 1157562556342026308) (lf 2105567) (lf 2105567))) (node (node (lf 81604190059559036492267526) (lf 3277179) (lf 9224254824853300346902) (lf 81604190059559036492267526)) (node (lf 8855234388183685070992) (lf 6420178585559972954128) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 61028197523471) (lf 9372026955618059157562) (lf 61028197523471) (lf 61028197523471)) (node (lf 68727597867093) (lf 7748272096877392019464) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 117658348617879) (lf 734173611149213724) (lf 801730900873592868) (lf 117658348617879)) (node (lf 12416622761) (lf 9297870667660967264284) (lf 12416622761) (lf 12416622761)) (node (lf 14564368581) (lf 11007172644) (lf 14564368581) (lf 14564368581)) (node (lf 68727732084845) (lf 1098953083654619144) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 122606218076311) (lf 837764099630121004) (lf 909824988646293554) (lf 122606218076311)) (node (lf 17114325175) (lf 6862999530218191224862) (lf 17114325175) (lf 17114325175)) (node (lf 104576584825608357357961242) (lf 891801247240732698) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3473689) (lf 111063828348996) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1006706695) (lf 3162451) (lf 7748542316153569624078) (lf 1006706695)) (node (lf 7315234853) (lf 1080977171206242382) (lf 7315234853) (lf 7315234853)) (node (lf 14564270279) (lf 9298239971626505338924) (lf 14564270279) (lf 14564270279)) (node (lf 1876133) (lf 1157540566511796298) (lf 1876133) (lf 1876133))) (node (node (lf 1187857) (lf 3539327) (lf 6567779565245240213530) (lf 1187857)) (node (lf 11363716799950966136868) (lf 6198808653873847435288) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 999912930287337614) (lf 9298140911126400680014) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1135043461982748852) (lf 7305604282303086018568) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 50029859676187) (lf 1080953531236483100) (lf 9224281854147646013476) (lf 50029859676187)) (node (lf 138001394393243) (lf 8855220867485170778140) (lf 138001394393243) (lf 138001394393243)) (node (lf 119311441649815) (lf 884769) (lf 119311441649815) (lf 119311441649815)) (node (lf 14093889002892771967038) (lf 84672461881366) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 1319071) (lf 954858789453594670) (lf 945863681135755332) (lf 1319071)) (node (lf 96718788214909369626001440) (lf 9298077834343338311710) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1126020317460381850) (lf 1157532867380150308) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3440927) (lf 137452510462026) (lf 3440927) (lf 3440927)))) (node (node (node (lf 40134926082057) (lf 3318163) (lf 7453178242589612261398) (lf 40134926082057)) (node (lf 7449468943) (lf 1117012565295038554) (lf 7449468943) (lf 7449468943)) (node (lf 129207314784459) (lf 9371927869829187059758) (lf 129207314784459) (lf 129207314784459)) (node (lf 136355549839528) (lf 141304022384748) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 12147990681) (lf 900809545336029200) (lf 7748434236359582302234) (lf 12147990681)) (node (lf 11437260579666835947542) (lf 7600770210677578252312) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 14027432137) (lf 9372081028500401651824) (lf 14027432137) (lf 14027432137)) (node (lf 1693423836756377656) (lf 7453232278088559411208) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 102814874558603) (lf 900827138461597726) (lf 7453376409769309945894) (lf 102814874558603)) (node (lf 4094074909) (lf 8043681221830785957916) (lf 4094074909) (lf 4094074909)) (node (lf 5973401625) (lf 738668412871671822) (lf 5973401625) (lf 5973401625)) (node (lf 3227907) (lf 111061009776666) (lf 3227907) (lf 3227907))) (node (node (lf 99517413531813) (lf 1116991674574110772) (lf 1098987168515063878) (lf 99517413531813)) (node (lf 9445588753034933305504) (lf 6641611587432091074604) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376054863) (lf 1157533967026012198) (lf 6376054863) (lf 6376054863)) (node (lf 3244331) (lf 7305586271203111387150) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1138699) (lf 3457393) (lf 7305658333195195957270) (lf 1138699)) (node (lf 3288703017) (lf 6862873421732043227152) (lf 3288703017) (lf 3288703017)) (node (lf 59929625468997) (lf 9372026953419035902006) (lf 59929625468997) (lf 59929625468997)) (node (lf 7584210991) (lf 97865662087176) (lf 7584210991) (lf 7584210991))) (node (node (lf 30238650343447) (lf 774708756306296856) (lf 945840591391571994) (lf 30238650343447)) (node (lf 12282290327) (lf 9372026936926361485336) (lf 12282290327) (lf 12282290327)) (node (lf 119860996235458) (lf 945844441561317384) (lf 119860996235458) (lf 119860996235458)) (node (lf 140204713140459) (lf 9224254817156718952456) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 1279072875734892573) (lf 810740302842593320) (lf 1125991174495911974) (lf 1279072875734892573)) (node (lf 4228341815) (lf 6641602572536254922782) (lf 4228341815) (lf 4228341815)) (node (lf 14564270233) (lf 738672804677034006) (lf 14564270233) (lf 14564270233)) (node (lf 3244303) (lf 108862791794726) (lf 3244303) (lf 3244303))) (node (node (lf 3691307015) (lf 900822190994817082) (lf 1098993765584846930) (lf 3691307015)) (node (lf 125907840344261) (lf 9150395803058917769260) (lf 125907840344261) (lf 125907840344261)) (node (lf 9371950412022486253726) (lf 1157536166854606898) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3359035) (lf 7305649321597894688782) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597579) (lf 3490121) (lf 9002812826777043746830) (lf 1597579)) (node (lf 11879653513) (lf 1144024267454660680) (lf 11879653513) (lf 11879653513)) (node (lf 117661570228418) (lf 7896134299634698403884) (lf 117661570228418) (lf 117661570228418)) (node (lf 1777825) (lf 945864778902454305) (lf 1777825) (lf 1777825))) (node (node (lf 113809185431691) (lf 3391869) (lf 891795196973989910) (lf 113809185431691)) (node (lf 168228903354419) (lf 8043492064049366286352) (lf 168228903354419) (lf 168228903354419)) (node (lf 114912858300615) (lf 9298086866831360507980) (lf 114912858300615) (lf 114912858300615)) (node (lf 1675407239156768852) (lf 9224011622776840503304) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 1253401) (lf 783715955829489692) (lf 882795694300626980) (lf 1253401)) (node (lf 16711622825) (lf 6641602571436743295004) (lf 16711622825) (lf 16711622825)) (node (lf 1761367) (lf 11141128230) (lf 1761367) (lf 1761367)) (node (lf 114852675792886373586534460) (lf 84671925010446) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 105014031999119) (lf 963864889196724268) (lf 1098976173398786098) (lf 105014031999119)) (node (lf 9371806279240076607646) (lf 7379535385880762466334) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 122610245066907) (lf 945844442769276954) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244315) (lf 134153572876356) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1543626759) (lf 3293523) (lf 9224281842053018107918) (lf 1543626759)) (node (lf 11812577444) (lf 963886879429279828) (lf 11812577444) (lf 11812577444)) (node (lf 13490495625) (lf 7600878309163263246382) (lf 13490495625) (lf 13490495625)) (node (lf 909383) (lf 141300801060938) (lf 909383) (lf 909383))) (node (node (lf 82209907429036952849072136) (lf 878287698908119056) (lf 7748371185964799000602) (lf 82209907429036952849072136)) (node (lf 12148170917) (lf 6862891440528599253016) (lf 12148170917) (lf 12148170917)) (node (lf 7583965263) (lf 9372026966613175435342) (lf 7583965263) (lf 7583965263)) (node (lf 17114800343) (lf 6567779555349635563528) (lf 17114800343) (lf 17114800343))) (node (node (lf 32437673615371) (lf 1144003926019784732) (lf 1125990074984267812) (lf 32437673615371)) (node (lf 855787295844221082) (lf 6863008536317934354460) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14430134471) (lf 1056878) (lf 14430134471) (lf 14430134471)) (node (lf 1153061709118423230) (lf 107762206408726) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 1351843) (lf 1116988376039227438) (lf 1098986069003452484) (lf 1351843)) (node (lf 1564833) (lf 8855419026968287068190) (lf 1564833) (lf 1564833)) (node (lf 6241869853) (lf 945846087204503585) (lf 6241869853) (lf 6241869853)) (node (lf 3178789) (lf 137453047332946) (lf 3178789) (lf 3178789)))) (node (node (node (lf 92918464454789) (lf 3473761) (lf 9224065673668950442006) (lf 92918464454789)) (node (lf 105015105872015) (lf 1144046257687216240) (lf 105015105872015) (lf 105015105872015)) (node (lf 120410416439435) (lf 9371765743541136310324) (lf 120410416439435) (lf 120410416439435)) (node (lf 1117024664285675688) (lf 137447141654561) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 14295670937) (lf 963859940119330832) (lf 7748515301152875118618) (lf 14295670937)) (node (lf 12416639155) (lf 6862963498122637312024) (lf 12416639155) (lf 12416639155)) (node (lf 14027399313) (lf 10805641224) (lf 14027399313) (lf 14027399313)) (node (lf 2040025) (lf 9224119709167897591816) (lf 2040025) (lf 2040025))) (node (node (lf 120407194820747) (lf 954852741804097566) (lf 9224263840848648126502) (lf 120407194820747)) (node (lf 8389107741) (lf 7896134290838605381660) (lf 8389107741) (lf 8389107741)) (node (lf 8120901705) (lf 1157532865903755278) (lf 8120901705) (lf 8120901705)) (node (lf 3318163) (lf 91270471270436) (lf 3318163) (lf 3318163))) (node (node (lf 8412526040113757855906) (lf 900819991971561526) (lf 9224471024023693590598) (lf 8412526040113757855906)) (node (lf 1728707) (lf 8855220876281263800364) (lf 1728707) (lf 1728707)) (node (lf 6375989279) (lf 1157540564095877158) (lf 6375989279) (lf 6375989279)) (node (lf 3506477) (lf 9224047654872394416142) (lf 3506477) (lf 3506477)))) (node (node (node (lf 221195) (lf 3309941) (lf 9002758787979561713686) (lf 221195)) (node (lf 7583703081) (lf 6420169578360718196752) (lf 7583703081) (lf 7583703081)) (node (lf 114912724082885) (lf 8043699252721969889338) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523735119) (lf 115457848393736) (lf 8523735119) (lf 8523735119))) (node (node (lf 47830836371463) (lf 810737553325326360) (lf 1098962979259252762) (lf 47830836371463)) (node (lf 3825655849) (lf 6346391615862070296604) (lf 3825655849) (lf 3825655849)) (node (lf 51132995625029) (lf 1157559253780561928) (lf 51132995625029) (lf 51132995625029)) (node (lf 139105067163835) (lf 891787500392595464) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 17044242358287) (lf 918826693899681832) (lf 7748515314347014651954) (lf 17044242358287)) (node (lf 4228309039) (lf 7600833264370896437278) (lf 4228309039) (lf 4228309039)) (node (lf 67626206978131) (lf 945844442500841494) (lf 67626206978131) (lf 67626206978131)) (node (lf 3408145) (lf 11140972582) (lf 3408145) (lf 3408145))) (node (node (lf 100066833784994) (lf 963872585778118714) (lf 1126034055449444460) (lf 100066833784994)) (node (lf 125908377182341) (lf 7379535393577343860780) (lf 125908377182341) (lf 125908377182341)) (node (lf 1056863) (lf 97867340300338) (lf 1056863) (lf 1056863)) (node (lf 3375425) (lf 738668411596603406) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 4630585349) (lf 3260747) (lf 882783599538503694) (lf 4630585349)) (node (lf 3959791627) (lf 981896879892283468) (lf 3959791627) (lf 3959791627)) (node (lf 12101460473106039095304) (lf 8855392013067104190508) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1925349) (lf 108862456578118) (lf 1925349) (lf 1925349))) (node (node (lf 96217938911371) (lf 3506557) (lf 909809595349286934) (lf 96217938911371)) (node (lf 100067639189666) (lf 7527046280379342618640) (lf 100067639189666) (lf 100067639189666)) (node (lf 113813078204559) (lf 9298140910026889052236) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104933028069) (lf 7231799291609604079624) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10268893321) (lf 900809546141335580) (lf 891802893421166628) (lf 10268893321)) (node (lf 4094124059) (lf 7895981168451274506268) (lf 4094124059) (lf 4094124059)) (node (lf 47834326425623) (lf 13154656324) (lf 47834326425623) (lf 47834326425623)) (node (lf 140754468946108) (lf 107761669537806) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 8191210140627843104918) (lf 1135001675037114412) (lf 891820485607211076) (lf 8191210140627843104918)) (node (lf 516129) (lf 7896044219945569435678) (lf 516129) (lf 516129)) (node (lf 138003407855819) (lf 1157559254988521498) (lf 138003407855819) (lf 138003407855819)) (node (lf 3375389) (lf 13288439878) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4764917767) (lf 3539285) (lf 1098956382189486094) (lf 4764917767)) (node (lf 1433647) (lf 1135023665269669972) (lf 1433647) (lf 1433647)) (node (lf 1663051) (lf 9371783754641110941742) (lf 1663051) (lf 1663051)) (node (lf 16711983305) (lf 141301337915474) (lf 16711983305) (lf 16711983305))) (node (node (lf 114910844559503) (lf 878294295977984016) (lf 9224110711864247484442) (lf 114910844559503)) (node (lf 16443220149) (lf 7895909108658213191704) (lf 16443220149) (lf 16443220149)) (node (lf 5436448785) (lf 9372081013107238862932) (lf 5436448785) (lf 5436448785)) (node (lf 17047683286) (lf 7748371176069194350600) (lf 17047683286) (lf 17047683286))) (node (node (lf 10404224882845128286218) (lf 878296495940796446) (lf 7231925408891845099558) (lf 10404224882845128286218)) (node (lf 1126003273486450842) (lf 7600896313666168111132) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 122609976533143) (lf 17248977012) (lf 122609976533143) (lf 122609976533143)) (node (lf 1056889) (lf 10067214358) (lf 1056889) (lf 1056889))) (node (node (lf 29140078370853) (lf 837768497676632116) (lf 909835983762571334) (lf 29140078370853)) (node (lf 1548449) (lf 9298239963929923944478) (lf 1548449) (lf 1548449)) (node (lf 8389369933) (lf 141298250924068) (lf 8389369933) (lf 8389369933)) (node (lf 3326245) (lf 16375513198) (lf 3326245) (lf 3326245)))) (node (node (node (lf 110511187435657) (lf 3424615) (lf 7305649325995941199894) (lf 110511187435657)) (node (lf 104465417232526) (lf 1144052854756982908) (lf 104465417232526) (lf 104465417232526)) (node (lf 8634004080183119200394) (lf 9298239976024551850036) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68727060930605) (lf 1126034055449444385) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 14295670917) (lf 1116982327450206224) (lf 7748524308352129875994) (lf 14295670917)) (node (lf 105015642841255) (lf 7895981166252251250712) (lf 105015642841255) (lf 105015642841255)) (node (lf 50033618231379) (lf 747686057956655112) (lf 50033618231379) (lf 50033618231379)) (node (lf 69827377979483) (lf 801715507845021704) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 981886983952629915) (lf 981891931754414110) (lf 9002920926362240368678) (lf 981886983952629915)) (node (lf 16980091067) (lf 9298140883638609985564) (lf 16980091067) (lf 16980091067)) (node (lf 14564384981) (lf 909815644944941070) (lf 14564384981) (lf 14564384981)) (node (lf 3449251) (lf 111061680865316) (lf 3449251) (lf 3449251))) (node (node (lf 1368103) (lf 954863187500105782) (lf 111058057265226) (lf 1368103)) (node (lf 46734143692805) (lf 6862999537914772619308) (lf 46734143692805) (lf 46734143692805)) (node (lf 17114587355) (lf 91270270533670) (lf 17114587355) (lf 17114587355)) (node (lf 3227955) (lf 7453178238191565750286) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13624270987) (lf 3424633) (lf 801723204292198422) (lf 13624270987)) (node (lf 11879702673) (lf 7600761199080276983824) (lf 11879702673) (lf 11879702673)) (node (lf 13758972100) (lf 9298086856935755857978) (lf 13758972100) (lf 13758972100)) (node (lf 1974385) (lf 137448081276936) (lf 1974385) (lf 1974385))) (node (node (lf 10256777044238889312262) (lf 900809545872900120) (lf 7453232293481722200100) (lf 10256777044238889312262)) (node (lf 3825639449) (lf 7379409283991684235292) (lf 3825639449) (lf 3825639449)) (node (lf 12544200349672429731908) (lf 17248141326) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 140204578660539) (lf 909801898767892488) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 52231030431771) (lf 1080956280485314600) (lf 7453376416366379712562) (lf 52231030431771)) (node (lf 8523341871) (lf 9297933719155262193694) (lf 8523341871) (lf 8523341871)) (node (lf 52232909905995) (lf 1157559254720086038) (lf 52232909905995) (lf 52232909905995)) (node (lf 3522833) (lf 108863597101106) (lf 3522833) (lf 3522833))) (node (node (lf 22542605918217) (lf 1116994973108994106) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412670172895966150788) (lf 7896044227642150830124) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1056861) (lf 1157533969039278148) (lf 1056861) (lf 1056861)) (node (lf 3506497) (lf 7305658328797149446158) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 90117) (lf 3227973) (lf 9002758783581515202574) (lf 90117)) (node (lf 97318121824393) (lf 927851485340483656) (lf 97318121824393) (lf 97318121824393)) (node (lf 5839118407) (lf 9371783753541599313964) (lf 5839118407) (lf 5839118407)) (node (lf 106390194915959185433296928) (lf 141300398407748) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 43432789811215) (lf 3187075) (lf 882787997585014806) (lf 43432789811215)) (node (lf 11879653521) (lf 9371648630159615164432) (lf 11879653521) (lf 11879653521)) (node (lf 43435743043599) (lf 9298140900131284402234) (lf 43435743043599) (lf 43435743043599)) (node (lf 16174948529) (lf 7231763262812585050120) (lf 16174948529) (lf 16174948529))) (node (node (lf 118209782161559) (lf 981874339165716504) (lf 7231925407792333471780) (lf 118209782161559)) (node (lf 12416639157) (lf 8043492070646436053020) (lf 12416639157) (lf 12416639157)) (node (lf 14295916741) (lf 10805788698) (lf 14295916741) (lf 14295916741)) (node (lf 1135045110511911098) (lf 74774173548552) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 86441664369572614550765582) (lf 810742501865848876) (lf 9224263847445717893170) (lf 86441664369572614550765582)) (node (lf 17114325179) (lf 7527055295275178770462) (lf 17114325179) (lf 17114325179)) (node (lf 67626072694811) (lf 801729254693158938) (lf 67626072694811) (lf 67626072694811)) (node (lf 3375385) (lf 134152364916786) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1351813) (lf 3490125) (lf 891790798793261070) (lf 1351813)) (node (lf 1417261) (lf 954876381639639118) (lf 1417261) (lf 1417261)) (node (lf 110514274869385) (lf 9298140892434703007788) (lf 110514274869385) (lf 110514274869385)) (node (lf 128658162860194) (lf 1126008767151816774) (lf 128658162860194) (lf 128658162860194))) (node (node (lf 927837190414786698) (lf 3441023) (lf 1098960780236013590) (lf 927837190414786698)) (node (lf 33538661834789) (lf 9372026932528314974224) (lf 33538661834789) (lf 33538661834789)) (node (lf 936862535504150670) (lf 9372062994310682837068) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 139104664461493) (lf 9002686722688942260232) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 7969822190145161576584) (lf 963859940924637212) (lf 909817291930681380) (lf 7969822190145161576584)) (node (lf 8254873627) (lf 7379481341585722294300) (lf 8254873627) (lf 8254873627)) (node (lf 119311441748167) (lf 13557309514) (lf 119311441748167) (lf 119311441748167)) (node (lf 14093889002893577404478) (lf 9530359822) (lf 14093889002893577404478) (lf 14093889002893577404478))) (node (node (lf 270365) (lf 900815593925050414) (lf 909834884116725828) (lf 270365)) (node (lf 1056825) (lf 9371783745845017919518) (lf 1056825) (lf 1056825)) (node (lf 999919527894007962) (lf 801730896981164065) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3522845) (lf 13556875338) (lf 3522845) (lf 3522845)))) (node (node (node (lf 22541666230281) (lf 3359067) (lf 6125012669280108625942) (lf 22541666230281)) (node (lf 3154436111) (lf 1135024764781297750) (lf 3154436111) (lf 3154436111)) (node (lf 120410416455883) (lf 8855364992568851546158) (lf 120410416455883) (lf 120410416455883)) (node (lf 16174882985) (lf 17247879276) (lf 16174882985) (lf 16174882985))) (node (node (lf 7674638256168252850312) (lf 878300893047848976) (lf 9224119719063502241818) (lf 7674638256168252850312)) (node (lf 31339772796951) (lf 6420178589958019465240) (lf 31339772796951) (lf 31339772796951)) (node (lf 14027448521) (lf 9372081016405773746266) (lf 14027448521) (lf 14027448521)) (node (lf 2039929) (lf 6567788562548890320904) (lf 2039929) (lf 2039929))) (node (node (lf 87421711769739) (lf 837759151492251678) (lf 7748515307749944885286) (lf 87421711769739)) (node (lf 4094124061) (lf 9150422815860589019164) (lf 4094124061) (lf 4094124061)) (node (lf 5973401685) (lf 693632416597884942) (lf 5973401685) (lf 5973401685)) (node (lf 2105585) (lf 97866870046746) (lf 2105585) (lf 2105585))) (node (node (lf 1315075283132653572) (lf 963869287243235380) (lf 9002956972751445442630) (lf 1315075283132653572)) (node (lf 1450145) (lf 8043618178033072422952) (lf 1450145) (lf 1450145)) (node (lf 6376087631) (lf 1157532867514368038) (lf 6376087631) (lf 6376087631)) (node (lf 3506473) (lf 6124994650483552600078) (lf 3506473) (lf 3506473)))) (node (node (node (lf 900812294115631236) (lf 3285391) (lf 9224110709665224228886) (lf 900812294115631236)) (node (lf 3288719401) (lf 6346364587667236257808) (lf 3288719401) (lf 3288719401)) (node (lf 59928820162635) (lf 9371864823832450269238) (lf 59928820162635) (lf 59928820162635)) (node (lf 1639378441399271468) (lf 84671522357256) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 116560313417860) (lf 734173610880778264) (lf 909811794372542490) (lf 116560313417860)) (node (lf 105015642742935) (lf 8043618169236979400728) (lf 105015642742935) (lf 105015642742935)) (node (lf 120410953392339) (lf 1157533965012746248) (lf 120410953392339) (lf 120410953392339)) (node (lf 13946306041455445753914) (lf 882780301003620360) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 1279072873855819802) (lf 774711505823563816) (lf 1098969576329019430) (lf 1279072873855819802)) (node (lf 16980091053) (lf 6641584558137745408030) (lf 16980091053) (lf 16980091053)) (node (lf 16711885013) (lf 78073983516686) (lf 16711885013) (lf 16711885013)) (node (lf 3211529) (lf 137449960325156) (lf 3211529) (lf 3211529))) (node (node (lf 2751782919) (lf 1135007172595253302) (lf 9224471026222716846154) (lf 2751782919)) (node (lf 1459212463588810756) (lf 7896017206044386557996) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 17114587343) (lf 891810587452260385) (lf 17114587343) (lf 17114587343)) (node (lf 3424565) (lf 6125057700878335901710) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1335429) (lf 3342663) (lf 7453286324582622838798) (lf 1335429)) (node (lf 97318121808009) (lf 1080973872671359048) (lf 97318121808009) (lf 97318121808009)) (node (lf 963883583378350274) (lf 9150503889449974857772) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1826977) (lf 909835981346619425) (lf 1826977) (lf 1826977))) (node (node (lf 81605370723245044522893318) (lf 3309947) (lf 7453376400973216923670) (lf 81605370723245044522893318)) (node (lf 1466419) (lf 6641539514444890226704) (lf 1466419) (lf 1466419)) (node (lf 100948774286038799349235726) (lf 9372026963314640552008) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68727597867061) (lf 639585921125171208) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 117659959230615) (lf 878288799225069596) (lf 9224173767756588924964) (lf 117659959230615)) (node (lf 12416622745) (lf 9371657643955939688476) (lf 12416622745) (lf 12416622745)) (node (lf 16443449557) (lf 17248321572) (lf 16443449557) (lf 16443449557)) (node (lf 68727329366077) (lf 1125974681821495304) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 105014032031887) (lf 900814494413422636) (lf 945853785531105330) (lf 105014032031887)) (node (lf 12819226783) (lf 8043591150937750011934) (lf 12819226783) (lf 12819226783)) (node (lf 104576584825608357357895706) (lf 891797397272313882) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3490073) (lf 115461874925636) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1543577607) (lf 3195219) (lf 909805197302775822) (lf 1543577607)) (node (lf 11068532865974057410596) (lf 1117005968225271886) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 119310502125705) (lf 9372026947921477763116) (lf 119310502125705) (lf 119310502125705)) (node (lf 16443547845) (lf 141300801044554) (lf 16443547845) (lf 16443547845))) (node (node (lf 26939175854089) (lf 734170311808974864) (lf 7231862351899992031258) (lf 26939175854089)) (node (lf 12416622771) (lf 6346382606463792283672) (lf 12416622771) (lf 12416622771)) (node (lf 1712209) (lf 9371927887421373104206) (lf 1712209) (lf 1712209)) (node (lf 1135043461982617780) (lf 693629116787933192) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 32437539397643) (lf 1080971123422527516) (lf 945846089083928612) (lf 32437539397643)) (node (lf 138001528610995) (lf 9371729701549977747484) (lf 138001528610995) (lf 138001528610995)) (node (lf 14564384919) (lf 1319020) (lf 14564384919) (lf 14564384919)) (node (lf 17114816735) (lf 90170020102166) (lf 17114816735) (lf 17114816735))) (node (node (lf 1319069) (lf 963865988708352046) (lf 945863681269973060) (lf 1319069)) (node (lf 1564861) (lf 7896134291938117009438) (lf 1564861) (lf 1564861)) (node (lf 6241869909) (lf 1157533966891794468) (lf 6241869909) (lf 6241869909)) (node (lf 3473695) (lf 14093746258) (lf 3473695) (lf 3473695)))) (node (node (node (lf 79791760605864921497911300) (lf 3375457) (lf 7748326147769501958166) (lf 79791760605864921497911300)) (node (lf 61026049777679) (lf 1135026963804553306) (lf 61026049777679) (lf 61026049777679)) (node (lf 120410282221707) (lf 9298239972726016966702) (lf 120410282221707) (lf 120410282221707)) (node (lf 131956697792680) (lf 134148204118049) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 14295474329) (lf 918823943845543952) (lf 801725403315453978) (lf 14295474329)) (node (lf 11437260579666835849238) (lf 7895918115857467949080) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 16174948557) (lf 9372081032898448162936) (lf 16174948557) (lf 16174948557)) (node (lf 13872528070710125068344) (lf 747672312182259720) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 120407060603019) (lf 918823944785068062) (lf 891803992932794406) (lf 120407060603019)) (node (lf 8389107765) (lf 7822338307344378200092) (lf 8389107765) (lf 8389107765)) (node (lf 5973385289) (lf 747686058359308302) (lf 5973385289) (lf 5973385289)) (node (lf 3252619) (lf 10335649818) (lf 3252619) (lf 3252619))) (node (node (lf 99517145063557) (lf 1135006073083625524) (lf 1126008766681940038) (lf 99517145063557)) (node (lf 1614019) (lf 6862972516317008347180) (lf 1614019) (lf 1614019)) (node (lf 8523604055) (lf 909818394999078950) (lf 8523604055) (lf 8523604055)) (node (lf 3260715) (lf 7453160223793056235534) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1812062219) (lf 3482023) (lf 7453232285785140805654) (lf 1812062219)) (node (lf 3288702993) (lf 7600743184681767469072) (lf 3288702993) (lf 3288702993)) (node (lf 12249052440094493458500) (lf 9372062982216054931510) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 69826572574799) (lf 107761266884616) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 47830836387863) (lf 878296495538143256) (lf 945840591525789722) (lf 47830836387863)) (node (lf 7010591510958326464662) (lf 9372062965723380514840) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119861130453186) (lf 1157540562082611208) (lf 119861130453186) (lf 119861130453186)) (node (lf 140204713140443) (lf 7453376393276635529224) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 12684861595) (lf 819747502097350696) (lf 9224471006431507546150) (lf 12684861595)) (node (lf 4228341807) (lf 6862963501421172195358) (lf 4228341807) (lf 4228341807)) (node (lf 16711884953) (lf 747680010172940310) (lf 16711884953) (lf 16711884953)) (node (lf 3260687) (lf 111061815083046) (lf 3260687) (lf 3260687))) (node (node (lf 10846928735012546469894) (lf 918836589504331834) (lf 1126015363751723090) (lf 10846928735012546469894)) (node (lf 125908377247941) (lf 9297969755648862617644) (lf 125908377247941) (lf 125908377247941)) (node (lf 778333) (lf 1157540564901183538) (lf 778333) (lf 778333)) (node (lf 3391803) (lf 7453223274187839537166) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 106663500660868) (lf 3539273) (lf 7305793436785970806798) (lf 106663500660868)) (node (lf 12416524425) (lf 927853684363739212) (lf 12416524425) (lf 12416524425)) (node (lf 1646665) (lf 8855364991469339918380) (lf 1646665) (lf 1646665)) (node (lf 2105553) (lf 945864784204152902) (lf 2105553) (lf 2105553))) (node (node (lf 96217938927759) (lf 3416479) (lf 9002902903167637831702) (lf 96217938927759)) (node (lf 168229171789875) (lf 9297870661063897497616) (lf 168229171789875) (lf 168229171789875)) (node (lf 114912858300559) (lf 9298113888429124780108) (lf 114912858300559) (lf 114912858300559)) (node (lf 1675407239156768820) (lf 6051207670890045292552) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 10330573028833030774806) (lf 810737553593761820) (lf 9224254832549881741348) (lf 10330573028833030774806)) (node (lf 16711622809) (lf 6862963500321660567580) (lf 16711622809) (lf 16711622809)) (node (lf 48934106587207) (lf 17248337958) (lf 48934106587207) (lf 48934106587207)) (node (lf 139105067245757) (lf 90169483231246) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 122606218043535) (lf 981879287706239020) (lf 1098976173398802482) (lf 122606218043535)) (node (lf 516157) (lf 7527109338470707314718) (lf 516157) (lf 516157)) (node (lf 138003676356811) (lf 141297579819034) (lf 138003676356811) (lf 138003676356811)) (node (lf 3277083) (lf 137452107808836) (lf 3277083) (lf 3277083)))) (node (node (node (lf 2617368583) (lf 3342675) (lf 945833994456023054) (lf 2617368583)) (node (lf 12617908397) (lf 981901277938794580) (lf 12617908397) (lf 12617908397)) (node (lf 14027399305) (lf 7600896323561772761134) (lf 14027399305) (lf 14027399305)) (node (lf 909351) (lf 1157559258209747018) (lf 909351) (lf 909351))) (node (node (lf 10035389090458612408328) (lf 734173610343907344) (lf 738675008532152346) (lf 10035389090458612408328)) (node (lf 134702322573477) (lf 7379400274593406222360) (lf 134702322573477) (lf 134702322573477)) (node (lf 5436465169) (lf 9372081009808703979598) (lf 5436465169) (lf 5436465169)) (node (lf 17114800311) (lf 7231862342004387381256) (lf 17114800311) (lf 17114800311))) (node (node (lf 50029859659787) (lf 756694358199435294) (lf 1098968476817408036) (lf 50029859659787)) (node (lf 1126004373065261234) (lf 8043600157037493141532) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 118211661586583) (lf 2105454) (lf 118211661586583) (lf 118211661586583)) (node (lf 2105473) (lf 108861718052886) (lf 2105473) (lf 2105473))) (node (node (lf 1368227) (lf 1135002774548742190) (lf 1126007667170328644) (lf 1368227)) (node (lf 2105535) (lf 9150566932148176764958) (lf 2105535) (lf 2105535)) (node (lf 6241820749) (lf 1157540563961659428) (lf 6241820749) (lf 6241820749)) (node (lf 3227941) (lf 901228) (lf 3227941) (lf 3227941)))) (node (node (node (lf 92919001325701) (lf 3490145) (lf 6125057705276382412822) (lf 92919001325701)) (node (lf 855780697969049742) (lf 1144046259834699888) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 129207314768011) (lf 8043618184630142189620) (lf 129207314768011) (lf 129207314768011)) (node (lf 16846250187) (lf 137449758998638) (lf 16846250187) (lf 16846250187))) (node (node (lf 12147990661) (lf 981874338628845584) (lf 882790196742488090) (lf 12147990661)) (node (lf 101717107859607) (lf 7379472332187444281368) (lf 101717107859607) (lf 101717107859607)) (node (lf 16174948497) (lf 17248092168) (lf 16174948497) (lf 16174948497)) (node (lf 2039993) (lf 7231925392399170682888) (lf 2039993) (lf 2039993))) (node (node (lf 120409073901723) (lf 954870333990141982) (lf 7748542329347709157414) (lf 120409073901723)) (node (lf 12685107381) (lf 9298113862040845713436) (lf 12685107381) (lf 12685107381)) (node (lf 5973286937) (lf 891790796242821134) (lf 5973286937) (lf 5973286937)) (node (lf 3326211) (lf 97867541135396) (lf 3326211) (lf 3326211))) (node (node (lf 8412490009117514285188) (lf 918834390481076278) (lf 945866979670638666) (lf 8412490009117514285188)) (node (lf 1613893) (lf 9297942734051098345516) (lf 1613893) (lf 1613893)) (node (lf 8523603999) (lf 91270270517286) (lf 8523603999) (lf 8523603999)) (node (lf 3457327) (lf 6051225688587089690638) (lf 3457327) (lf 3457327)))) (node (node (node (lf 5033385995) (lf 3342709) (lf 9224119716864478986262) (lf 5033385995)) (node (lf 7583703057) (lf 6862891436130552741904) (lf 7583703057) (lf 7583703057)) (node (lf 114362968260804) (lf 8855355991966666555450) (lf 114362968260804) (lf 114362968260804)) (node (lf 8523735087) (lf 9127690248) (lf 8523735087) (lf 8523735087))) (node (node (lf 47832447049751) (lf 819744752580083736) (lf 1098962979259269146) (lf 47832447049751)) (node (lf 3825655833) (lf 6420178592157042720796) (lf 3825655833) (lf 3825655833)) (node (lf 64327135158341) (lf 1125988426656464904) (lf 64327135158341) (lf 64327135158341)) (node (lf 139105067032763) (lf 9002902895471056437256) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 34636696870935) (lf 927833893154439208) (lf 882803390747803698) (lf 34636696870935)) (node (lf 4228309023) (lf 7822194193255813709854) (lf 4228309023) (lf 4228309023)) (node (lf 51133398278171) (lf 88520753250326) (lf 51133398278171) (lf 51133398278171)) (node (lf 3440913) (lf 134151559610406) (lf 3440913) (lf 3440913))) (node (node (lf 100067236438178) (lf 981886984287633466) (lf 1126034055449444462) (lf 100067236438178)) (node (lf 7822338331541218279556) (lf 7527109346167288709164) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 778273) (lf 97865192816690) (lf 778273) (lf 778273)) (node (lf 3408193) (lf 9002749776382260445198) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 4630814725) (lf 3293515) (lf 882783599672721422) (lf 4630814725)) (node (lf 163831125229612) (lf 1080976071694614604) (lf 163831125229612) (lf 163831125229612)) (node (lf 12101460473106039078920) (lf 9150539918246993887276) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1876163) (lf 141300532625478) (lf 1876163) (lf 1876163))) (node (node (lf 113810124955787) (lf 3539325) (lf 909809595483504662) (lf 113810124955787)) (node (lf 102266662445218) (lf 6715398548333900709904) (lf 102266662445218) (lf 102266662445218)) (node (lf 122609439694991) (lf 9150666036628746534988) (lf 122609439694991) (lf 122609439694991)) (node (lf 139104933028053) (lf 7305586267904576503816) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14563877015) (lf 900827138327379996) (lf 891802893555384356) (lf 14563877015)) (node (lf 34638576115739) (lf 8043555121041219354652) (lf 34638576115739) (lf 34638576115739)) (node (lf 12617996333166656897094) (lf 13154394180) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 140754468896956) (lf 108861181181966) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 8191210140627843104910) (lf 1144008874291871788) (lf 891820485741428804) (lf 8191210140627843104910)) (node (lf 499769) (lf 8043618172535514284062) (lf 499769) (lf 499769)) (node (lf 120410684874907) (lf 1125988427864424474) (lf 120410684874907) (lf 120410684874907)) (node (lf 3391773) (lf 13288456262) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4765048839) (lf 3359063) (lf 1098956382189502478) (lf 4765048839)) (node (lf 3288719399) (lf 1144030864524427348) (lf 3288719399) (lf 3288719399)) (node (lf 50033081294923) (lf 8043699246124900122670) (lf 50033081294923) (lf 50033081294923)) (node (lf 16711983273) (lf 115459526344786) (lf 16711983273) (lf 16711983273))) (node (node (lf 114910844559497) (lf 774708755769425936) (lf 7305658335394219212826) (lf 114910844559497)) (node (lf 16443154597) (lf 8043483061248158040088) (lf 16443154597) (lf 16443154597)) (node (lf 7583965257) (lf 9372026971011221946454) (lf 7583965257) (lf 7583965257)) (node (lf 17047683254) (lf 738665112927502344) (lf 17047683254) (lf 17047683254))) (node (node (lf 10404368998033204142090) (lf 783715955963707422) (lf 7305712385186817523750) (lf 10404368998033204142090)) (node (lf 1126004372998078618) (lf 7822257242551085383708) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14967038103) (lf 16778535034) (lf 14967038103) (lf 14967038103)) (node (lf 1056881) (lf 10067230742) (lf 1056881) (lf 1056881))) (node (node (lf 24741763391493) (lf 900818892459933748) (lf 9002920943954426413126) (lf 24741763391493)) (node (lf 2105533) (lf 9372026940224896368670) (lf 2105533) (lf 2105533)) (node (lf 6241755165) (lf 1157559255659610148) (lf 6241755165) (lf 6241755165)) (node (lf 3211559) (lf 16778215534) (lf 3211559) (lf 3211559)))) (node (node (node (lf 110512261177481) (lf 3178861) (lf 7453223278585886048278) (lf 110512261177481)) (node (lf 855780697969049742) (lf 1144052856904466556) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 8634058123378647646346) (lf 9372026952319524274228) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 62129722466349) (lf 1126034055919255668) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 98966516727940) (lf 1134996725959720976) (lf 891797395863027738) (lf 98966516727940)) (node (lf 105015642841239) (lf 8043555118842196099096) (lf 105015642841239) (lf 105015642841239)) (node (lf 1522266157846528083) (lf 1157532865501102088) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 69827377979451) (lf 9002812823478508863496) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 981886983818403978) (lf 1080953531370700830) (lf 9224281855247157641254) (lf 981886983818403978)) (node (lf 12685058221) (lf 9371927859933582409756) (lf 12685058221) (lf 12685058221)) (node (lf 14564384969) (lf 945844441963970574) (lf 14564384969) (lf 14564384969)) (node (lf 3482023) (lf 115459727441956) (lf 3482023) (lf 3482023))) (node (node (lf 30239724216359) (lf 963870386754863158) (lf 1098989367538319434) (lf 30239724216359)) (node (lf 46734412128261) (lf 7379508371979579588652) (lf 46734412128261) (lf 46734412128261)) (node (lf 14967070879) (lf 141298385141798) (lf 14967070879) (lf 14967070879)) (node (lf 3277107) (lf 7748326143371455447054) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13624369291) (lf 3449251) (lf 801723204426416150) (lf 13624369291)) (node (lf 16174686383) (lf 7822122127965194256400) (lf 16174686383) (lf 16174686383)) (node (lf 13960323268) (lf 9371873833230728282170) (lf 13960323268) (lf 13960323268)) (node (lf 62129856946257) (lf 5534662808028219293704) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 84023517546408279848181766) (lf 918823944382414872) (lf 747687705345048612) (lf 84023517546408279848181766)) (node (lf 8120639541) (lf 7526983236581629083676) (lf 8120639541) (lf 8120639541)) (node (lf 12544308438262711230546) (lf 10066599958) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 138004481663163) (lf 909801898902110216) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 52228882882575) (lf 1116985077504344104) (lf 7748524321546269409330) (lf 52228882882575)) (node (lf 8523341855) (lf 9371720695450234617886) (lf 8523341855) (lf 8523341855)) (node (lf 52232909905947) (lf 738675003700289562) (lf 52232909905947) (lf 52232909905947)) (node (lf 3211543) (lf 111062620389426) (lf 3211543) (lf 3211543))) (node (node (lf 10920724719606218145800) (lf 1135009371618508858) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1630279) (lf 8043618180232095678508) (lf 1630279) (lf 1630279)) (node (lf 761889) (lf 909834881834975265) (lf 761889) (lf 761889)) (node (lf 3522881) (lf 7453232281387094294542) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 90119) (lf 3260741) (lf 9224119712466432475150) (lf 90119)) (node (lf 11879653543) (lf 954873083104755784) (lf 11879653543) (lf 11879653543)) (node (lf 5302181895) (lf 7600977387255553949740) (lf 5302181895) (lf 5302181895)) (node (lf 1827033) (lf 1157559257807093828) (lf 1827033) (lf 1827033))) (node (node (lf 43433863553039) (lf 3219847) (lf 882787997719232534) (lf 43433863553039)) (node (lf 16174686377) (lf 6198817656675055681552) (lf 16174686377) (lf 16174686377)) (node (lf 52232104534031) (lf 9371927876426256826426) (lf 52232104534031) (lf 52232104534031)) (node (lf 140753663295664) (lf 7305550239107557474312) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 118209782210711) (lf 1134996726496591896) (lf 7305712384087305895972) (lf 118209782210711)) (node (lf 12416639145) (lf 8855148809891132719132) (lf 12416639145) (lf 12416639145)) (node (lf 16443416787) (lf 17248239642) (lf 16443416787) (lf 16443416787)) (node (lf 1144052309766652090) (lf 1098953083654602760) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 87421577519247) (lf 878300894926897196) (lf 7748542335944778924082) (lf 87421577519247)) (node (lf 12819292335) (lf 7822203200455068467230) (lf 12819292335) (lf 12819292335)) (node (lf 67626072629275) (lf 1157522971104264218) (lf 67626072629275) (lf 67626072629275)) (node (lf 3408153) (lf 137450899849266) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1613957) (lf 3359055) (lf 891790798927478798) (lf 1613957)) (node (lf 3288703013) (lf 963883580894396494) (lf 3288703013) (lf 3288703013)) (node (lf 14027399367) (lf 9371927868729675431980) (lf 14027399367) (lf 14027399367)) (node (lf 2007269) (lf 1157562556476244038) (lf 2007269) (lf 2007269))) (node (node (lf 927837191354318991) (lf 3473791) (lf 1125982378402889750) (lf 927837191354318991)) (node (lf 64324987412517) (lf 9372080975723843518480) (lf 64324987412517) (lf 64324987412517)) (node (lf 999913480378728590) (lf 9372081008709192351820) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 139104664330421) (lf 9224047651573859532808) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1269787) (lf 963877533110681628) (lf 909817292064899108) (lf 1269787)) (node (lf 94905178124558541550665754) (lf 7600842270470639566876) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564384979) (lf 14094180434) (lf 14564384979) (lf 14564384979)) (node (lf 14093889002893577273406) (lf 134149948997646) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 270361) (lf 918829992434565166) (lf 909834884250943556) (lf 270361)) (node (lf 401441) (lf 8043681222930297585694) (lf 401441) (lf 401441)) (node (lf 1126021967331868826) (lf 882795691481792545) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3359007) (lf 13556891722) (lf 3359007) (lf 3359007)))) (node (node (node (lf 40133852274697) (lf 3391835) (lf 7231817313704694988822) (lf 40133852274697)) (node (lf 7449468967) (lf 1144031964036055126) (lf 7449468967) (lf 7449468967)) (node (lf 129206509478091) (lf 9298086850338686091310) (lf 129206509478091) (lf 129206509478091)) (node (lf 16711753897) (lf 141303619682412) (lf 16711753897) (lf 16711753897))) (node (node (lf 936845490254913672) (lf 819744752043212816) (lf 7231925402294775332890) (lf 936845490254913672)) (node (lf 34638307680295) (lf 6862900447727854010392) (lf 34638307680295) (lf 34638307680295)) (node (lf 16174948559) (lf 9298276037806919712880) (lf 16174948559) (lf 16174948559)) (node (lf 1693423836756607064) (lf 7231871349203642138632) (lf 1693423836756607064) (lf 1693423836756607064))) (node (node (lf 102815008792731) (lf 878304192522305566) (lf 882796793812254758) (lf 102815008792731)) (node (lf 8389107771) (lf 9297996768450533867548) (lf 8389107771) (lf 8389107771)) (node (lf 5973401673) (lf 1157509776159227918) (lf 5973401673) (lf 5973401673)) (node (lf 3162371) (lf 107762474844186) (lf 3162371) (lf 3162371))) (node (node (lf 1315079681179164676) (lf 981883685752750132) (lf 9224317901636362715206) (lf 1315079681179164676)) (node (lf 2105521) (lf 9372026945722454507560) (lf 2105521) (lf 2105521)) (node (lf 8523604059) (lf 891803990382395425) (lf 8523604059) (lf 8523604059)) (node (lf 3522857) (lf 6567716508253387145230) (lf 3522857) (lf 3522857)))) (node (node (node (lf 900812294652502148) (lf 3375473) (lf 6567788570245471715350) (lf 900812294652502148)) (node (lf 3288719377) (lf 6420151563962208682000) (lf 3288719377) (lf 3288719377)) (node (lf 51132458688581) (lf 9371900852629469298742) (lf 51132458688581) (lf 51132458688581)) (node (lf 8523751535) (lf 90169080578056) (lf 8523751535) (lf 8523751535))) (node (node (lf 1237015) (lf 878288798956634136) (lf 909811794506760218) (lf 1237015)) (node (lf 12819292327) (lf 7896134288639582126104) (lf 12819292327) (lf 12819292327)) (node (lf 981902380739748034) (lf 909801896485855240) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 1702428837122097210) (lf 882780301137838088) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 10478164998020239958042) (lf 783718705078321192) (lf 1125991174495895590) (lf 10478164998020239958042)) (node (lf 16980091037) (lf 6862945487022662680606) (lf 16980091037) (lf 16980091037)) (node (lf 14564368537) (lf 141296774529038) (lf 14564368537) (lf 14564368537)) (node (lf 3326217) (lf 97867675353126) (lf 3326217) (lf 3326217))) (node (node (lf 3691372583) (lf 1144014371850010678) (lf 115456103776338) (lf 3691372583)) (node (lf 1459212463857246212) (lf 8043591158634331406380) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 14966972575) (lf 891810591411847218) (lf 14966972575) (lf 14966972575)) (node (lf 3359031) (lf 6567779558648170446862) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597573) (lf 3424585) (lf 801718806245687310) (lf 1597573)) (node (lf 12416524453) (lf 1117002669690388552) (lf 12416524453) (lf 12416524453)) (node (lf 113263121064130) (lf 9298077842039919706156) (lf 113263121064130) (lf 113263121064130)) (node (lf 1777873) (lf 909835985037639750) (lf 1777873) (lf 1777873))) (node (node (lf 87420906365067) (lf 3342715) (lf 7748524306153106620438) (lf 87420906365067)) (node (lf 32439284441139) (lf 6862900443329807499280) (lf 32439284441139) (lf 32439284441139)) (node (lf 100949364644900102929465358) (lf 9372081006510169096264) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 66528305913909) (lf 639585921259388936) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 963870386419859607) (lf 756694358065217564) (lf 7305793448880598712356) (lf 963870386419859607)) (node (lf 16711622837) (lf 6862945485923151052828) (lf 16711622837) (lf 16711622837)) (node (lf 16443416773) (lf 11140382753) (lf 16443416773) (lf 16443416773)) (node (lf 114852675792889672658288700) (lf 9224470989938833129480) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 122606218076303) (lf 918828892922937388) (lf 945853785665323058) (lf 122606218076303)) (node (lf 17114325167) (lf 7600878300367170224158) (lf 17114325167) (lf 17114325167)) (node (lf 122610245066955) (lf 1157533966220705818) (lf 122610245066955) (lf 122610245066955)) (node (lf 3522841) (lf 13154222148) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2617319431) (lf 3227987) (lf 909805197436993550) (lf 2617319431)) (node (lf 103365905588388) (lf 1135020366734786638) (lf 103365905588388) (lf 103365905588388)) (node (lf 13490512009) (lf 9298276000423524368428) (lf 13490512009) (lf 13490512009)) (node (lf 16443547813) (lf 111058056986657) (lf 16443547813) (lf 16443547813))) (node (node (lf 44531361898505) (lf 878285499884830736) (lf 7305649328194964455450) (lf 44531361898505)) (node (lf 12685058227) (lf 6420169582758764707864) (lf 12685058227) (lf 12685058227)) (node (lf 5436465229) (lf 9150666037728258162766) (lf 5436465229) (lf 5436465229)) (node (lf 1117027413064843444) (lf 9224065665972369047560) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 50029725442059) (lf 1116982328255512604) (lf 9224317882944665042980) (lf 50029725442059)) (node (lf 138001528610971) (lf 6862999529118679597084) (lf 138001528610971) (lf 138001528610971)) (node (lf 122609976631495) (lf 2105452) (lf 122609976631495) (lf 122609976631495)) (node (lf 17114816703) (lf 91269531746326) (lf 17114816703) (lf 17114816703))) (node (node (lf 1319065) (lf 981880387217866798) (lf 107759522381892) (lf 1319065)) (node (lf 1564857) (lf 8043735266125826129950) (lf 1564857) (lf 1564857)) (node (lf 6241869901) (lf 909817289648668705) (lf 6241869901) (lf 6241869901)) (node (lf 3490079) (lf 14093762642) (lf 3490079) (lf 3490079)))) (node (node (node (lf 79791760605869319544422404) (lf 3408225) (lf 693636813235109910) (lf 79791760605869319544422404)) (node (lf 91277957943850287122137102) (lf 1117024659922944112) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 129206375243915) (lf 9372026949020989390894) (lf 129206375243915) (lf 129206375243915)) (node (lf 136354744303784) (lf 134149076582510) (lf 136354744303784) (lf 136354744303784))) (node (node (lf 12147957893) (lf 927831143100301328) (lf 801725403449671706) (lf 12147957893)) (node (lf 101717107957927) (lf 8043492068447412797464) (lf 101717107957927) (lf 101717107957927)) (node (lf 14027432081) (lf 1319041) (lf 14027432081) (lf 14027432081)) (node (lf 2040053) (lf 747672312316477448) (lf 2040053) (lf 2040053))) (node (node (lf 120409073885339) (lf 918841536971112478) (lf 891803993067012134) (lf 120409073885339)) (node (lf 4094009373) (lf 8043699236229295472668) (lf 4094009373) (lf 4094009373)) (node (lf 8120901717) (lf 747675612126429198) (lf 8120901717) (lf 8120901717)) (node (lf 3260675) (lf 10335666202) (lf 3260675) (lf 3260675))) (node (node (lf 125906229502117) (lf 1144013272338382900) (lf 1098987168515080262) (lf 125906229502117)) (node (lf 1630403) (lf 7527055302971760164908) (lf 1630403) (lf 1630403)) (node (lf 6376054815) (lf 1157536166049300518) (lf 6376054815) (lf 6376054815)) (node (lf 3309867) (lf 675618016679084046) (lf 3309867) (lf 3309867)))) (node (node (node (lf 122891) (lf 3506545) (lf 7748380190965030502422) (lf 122891)) (node (lf 7583703085) (lf 7895891089861657165840) (lf 7583703085) (lf 7583703085)) (node (lf 12249124504285802504266) (lf 9372080996614564446262) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 69826572574767) (lf 108860778528776) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 47832447000599) (lf 783715955561054232) (lf 9224317877447106904090) (lf 47832447000599)) (node (lf 1515577) (lf 9372080980121890029592) (lf 1515577) (lf 1515577)) (node (lf 1744981) (lf 141296371875848) (lf 1744981) (lf 1744981)) (node (lf 140204713140411) (lf 7748524298456525225992) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 103364831715482) (lf 837761900606865448) (lf 7305793456577180106802) (lf 103364831715482)) (node (lf 4228341791) (lf 7379472335485979164702) (lf 4228341791) (lf 4228341791)) (node (lf 9150562459341049888920) (lf 1157516373765963798) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3293455) (lf 115459861659686) (lf 3293455) (lf 3293455))) (node (node (lf 100617059377319) (lf 927843788759089210) (lf 134148204118124) (lf 100617059377319)) (node (lf 117111747289221) (lf 9371756731943835041836) (lf 117111747289221) (lf 117111747289221)) (node (lf 778329) (lf 141299190431794) (lf 778329) (lf 778329)) (node (lf 3506491) (lf 7748371179367729233934) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1089541) (lf 3162443) (lf 7453367389375915655182) (lf 1089541)) (node (lf 6789194545579406164104) (lf 954875282128011340) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 40136939708425) (lf 9298086849239174463532) (lf 40136939708425) (lf 40136939708425)) (node (lf 1712289) (lf 141300532609094) (lf 1712289) (lf 1712289))) (node (node (lf 113810124972175) (lf 3441021) (lf 9224263832052555104278) (lf 113810124972175)) (node (lf 168229171806259) (lf 6641602564839673528336) (lf 168229171806259) (lf 168229171806259)) (node (lf 114912858267791) (lf 9298122895628379537484) (lf 114912858267791) (lf 114912858267791)) (node (lf 1675405039931916340) (lf 6124994647185017716744) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 84628054252200188107210760) (lf 837759151358033948) (lf 7453376408669798318116) (lf 84628054252200188107210760)) (node (lf 1531963) (lf 7379472334386467536924) (lf 1531963) (lf 1531963)) (node (lf 48934106587159) (lf 11946696754) (lf 48934106587159) (lf 48934106587159)) (node (lf 140754468946164) (lf 91268994875406) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 7010483411371519295630) (lf 1080958479508570156) (lf 1125997771565678642) (lf 7010483411371519295630)) (node (lf 516153) (lf 7600896314765679738910) (lf 516153) (lf 516153)) (node (lf 122610245001371) (lf 88521021702170) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293467) (lf 111063962566726) (lf 3293467) (lf 3293467)))) (node (node (node (lf 4764852231) (lf 3391829) (lf 9224317870850037137422) (lf 4764852231)) (node (lf 12617883812) (lf 1080980469741125716) (lf 12617883812) (lf 12617883812)) (node (lf 14564270217) (lf 8043618181331607306286) (lf 14564270217) (lf 14564270217)) (node (lf 581671) (lf 1126010968322555978) (lf 581671) (lf 581671))) (node (node (lf 97316511015049) (lf 878288798419763216) (lf 738675008666370074) (lf 97316511015049)) (node (lf 16443154611) (lf 7526974227183351070744) (lf 16443154611) (lf 16443154611)) (node (lf 5436448841) (lf 9298239993616737894484) (lf 5436448841) (lf 5436448841)) (node (lf 16711868599) (lf 7305649318299359805448) (lf 16711868599) (lf 16711868599))) (node (node (lf 50031738740763) (lf 878294296917508126) (lf 1125990074984284196) (lf 50031738740763)) (node (lf 9224227824150620029082) (lf 7379535384781250838556) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14430134423) (lf 16375513121) (lf 14430134423) (lf 14430134423)) (node (lf 1056895) (lf 111060741341206) (lf 1056895) (lf 1056895))) (node (node (lf 1466531) (lf 1144009973803499566) (lf 7748542346939895201862) (lf 1466531)) (node (lf 1548473) (lf 9298140884738121613342) (lf 1548473) (lf 1548473)) (node (lf 8389369941) (lf 141298250907684) (lf 8389369941) (lf 8389369941)) (node (lf 3260709) (lf 16375513196) (lf 3260709) (lf 3260709)))) (node (node (node (lf 110511187370117) (lf 3514795) (lf 6567779563046216957974) (lf 110511187370117)) (node (lf 104465417232550) (lf 1135043456478969976) (lf 104465417232550) (lf 104465417232550)) (node (lf 8634058124478226456770) (lf 9297996781644673400884) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16779141322) (lf 137447611514990) (lf 16779141322) (lf 16779141322))) (node (node (lf 14295474309) (lf 981891930814890000) (lf 9224254827052323602458) (lf 14295474309)) (node (lf 12416639143) (lf 7527046284777389129752) (lf 12416639143) (lf 12416639143)) (node (lf 8855378520966094717072) (lf 725157614459142152) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16712114393) (lf 7305712368694143107080) (lf 16712114393) (lf 16712114393))) (node (node (lf 837756402579759242) (lf 963859941058854942) (lf 909818391442309158) (lf 837756402579759242)) (node (lf 12685107373) (lf 8855419025868775440412) (lf 12685107373) (lf 12685107373)) (node (lf 8120901657) (lf 891801246435426318) (lf 8120901657) (lf 8120901657)) (node (lf 3350935) (lf 107763145932836) (lf 3350935) (lf 3350935))) (node (node (lf 8412526037914533249156) (lf 927841589735833654) (lf 945866979804856394) (lf 8412526037914533249156)) (node (lf 46734412161093) (lf 9371729710346070769708) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967070935) (lf 141298385125414) (lf 14967070935) (lf 14967070935)) (node (lf 3162419) (lf 6125012664882062114830) (lf 3162419) (lf 3162419)))) (node (node (node (lf 614411) (lf 3252619) (lf 7231925400095752077334) (lf 614411)) (node (lf 11879702701) (lf 7379400270195359711248) (lf 11879702701) (lf 11879702701)) (node (lf 114362968260804) (lf 8043708259921224646714) (lf 114362968260804) (lf 114362968260804)) (node (lf 7449731119) (lf 9127706632) (lf 7449731119) (lf 7449731119))) (node (node (lf 47832446984199) (lf 837759151089598488) (lf 1125984577426145306) (lf 47832446984199)) (node (lf 8120639543) (lf 6641539521041959993372) (lf 8120639543) (lf 8120639543)) (node (lf 64327403610181) (lf 9529729038) (lf 64327403610181) (lf 64327403610181)) (node (lf 140204578791643) (lf 9224263824355973709832) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 52228882915351) (lf 963862690173468712) (lf 882803390882021426) (lf 52228882915351)) (node (lf 8523341879) (lf 8043555122140730982430) (lf 8523341879) (lf 8523341879)) (node (lf 67626206978123) (lf 141297311399958) (lf 67626206978123) (lf 67626206978123)) (node (lf 3457297) (lf 137450094542886) (lf 3457297) (lf 3457297))) (node (node (lf 1384489) (lf 981891933633462330) (lf 1384489) (lf 1384489)) (node (lf 8412634141899923931268) (lf 7600896322462261133356) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 761945) (lf 1157559256599134258) (lf 761945) (lf 761945)) (node (lf 3440961) (lf 6567788565847425204238) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1122437) (lf 3342667) (lf 9002893891570336563214) (lf 1122437)) (node (lf 163830319906826) (lf 1117004868713644108) (lf 163830319906826) (lf 163830319906826)) (node (lf 114912455614661) (lf 9298113870836938735660) (lf 114912455614661) (lf 114912455614661)) (node (lf 1876131) (lf 1098987171535028294) (lf 1876131) (lf 1876131))) (node (node (lf 113811198828687) (lf 3359103) (lf 9224281846451064619030) (lf 113811198828687)) (node (lf 102266796662946) (lf 9371765723749927010320) (lf 102266796662946) (lf 102266796662946)) (node (lf 122609439662223) (lf 9298239989218691383372) (lf 122609439662223) (lf 122609439662223)) (node (lf 139104933028021) (lf 7453160220494521352200) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 119307280507017) (lf 918823944650850332) (lf 9002902910864219226148) (lf 119307280507017)) (node (lf 3959840795) (lf 8855211860285916020764) (lf 3959840795) (lf 3959840795)) (node (lf 103366625961301253300994070) (lf 17248583748) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2089087) (lf 111060204470286) (lf 2089087) (lf 2089087))) (node (node (lf 8191210140627843072142) (lf 810743601377476654) (lf 9002902928456405270596) (lf 8191210140627843072142)) (node (lf 499745) (lf 8855274911780210950174) (lf 499745) (lf 499745)) (node (lf 138003407855771) (lf 1157562553523453978) (lf 138003407855771) (lf 138003407855771)) (node (lf 3440925) (lf 134153707094086) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1122313) (lf 3408215) (lf 1125977980356378638) (lf 1122313)) (node (lf 3288719375) (lf 981902377450422358) (lf 3288719375) (lf 3288719375)) (node (lf 1486230763086635018) (lf 8855355985369596788782) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 15369576617) (lf 141301337931858) (lf 15369576617) (lf 15369576617))) (node (node (lf 792721505079378056) (lf 878296495001272336) (lf 7453232287984164061210) (lf 792721505079378056)) (node (lf 9002857885867424759972) (lf 8855139800492854706200) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5436416017) (lf 9372081014206750490710) (lf 5436416017) (lf 5436416017)) (node (lf 16644751542) (lf 738665113061720072) (lf 16644751542) (lf 16644751542))) (node (node (lf 10404369013426501156891) (lf 810737553727979550) (lf 7453286337776762372134) (lf 10404369013426501156891)) (node (lf 1548349) (lf 7896044218846057807900) (lf 1548349) (lf 1548349)) (node (lf 14430036119) (lf 17249026170) (lf 14430036119) (lf 14430036119)) (node (lf 2105599) (lf 137449020801046) (lf 2105599) (lf 2105599))) (node (node (lf 29139809902597) (lf 918833290969448500) (lf 9224281872839343685702) (lf 29139809902597)) (node (lf 1515697) (lf 9372080983420424912926) (lf 1515697) (lf 1515697)) (node (lf 8389369885) (lf 1125990077601628196) (lf 8389369885) (lf 8389369885)) (node (lf 3309863) (lf 137455329034356) (lf 3309863) (lf 3309863)))) (node (node (node (lf 110512261243017) (lf 3244397) (lf 738672809508896790) (lf 110512261243017)) (node (lf 104465350049934) (lf 5756068777307456864272) (lf 104465350049934) (lf 104465350049934)) (node (lf 8634058124478159274122) (lf 9372080995515052818484) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68726792233005) (lf 1157562559563251828) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 116558702772356) (lf 1144003925214478352) (lf 891797395997245466) (lf 116558702772356)) (node (lf 100617327796375) (lf 7600842268271616311320) (lf 100617327796375) (lf 100617327796375)) (node (lf 185823237144659) (lf 891787497707937800) (lf 185823237144659) (lf 185823237144659)) (node (lf 68727731871803) (lf 7305793433487435923464) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 981886983952621706) (lf 1116982328389730334) (lf 945847188595556390) (lf 981886983952621706)) (node (lf 12685058205) (lf 9372026939125384740892) (lf 12685058205) (lf 12685058205)) (node (lf 16711885015) (lf 1157540562485264398) (lf 16711885015) (lf 16711885015)) (node (lf 3514795) (lf 11006738468) (lf 3514795) (lf 3514795))) (node (node (lf 25841275035655) (lf 981884785264377910) (lf 1126010965705195594) (lf 25841275035655)) (node (lf 1459212463857270853) (lf 7527082324569524437036) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14967038159) (lf 1157559255793827878) (lf 14967038159) (lf 14967038159)) (node (lf 3309875) (lf 693632415188598798) (lf 3309875) (lf 3309875)))) (node (node (node (lf 111061010333835) (lf 3473785) (lf 9002812831175090257942) (lf 111061010333835)) (node (lf 11879686313) (lf 7895909104260166680592) (lf 11879686313) (lf 11879686313)) (node (lf 1695823) (lf 8043735281518988918842) (lf 1695823) (lf 1695823)) (node (lf 111225898279995991998988336) (lf 6051171642093026263048) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 10256777044239291965446) (lf 927831143637172248) (lf 747687705479266340) (lf 10256777044239291965446)) (node (lf 3825541145) (lf 7600770212876601507868) (lf 3825541145) (lf 3825541145)) (node (lf 12544308438262711230532) (lf 10805755926) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 1144052860663447770) (lf 945830695786921992) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 86440483642843358226989070) (lf 1134999476013858856) (lf 891810590002561074) (lf 86440483642843358226989070)) (node (lf 12819325111) (lf 6715398556030482104350) (lf 12819325111) (lf 12819325111)) (node (lf 52232909840411) (lf 1157515274522755098) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227927) (lf 115460666966066) (lf 3227927) (lf 3227927))) (node (node (lf 10920724719606218129416) (lf 1144016570873266234) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 47834058006599) (lf 8855274919476792344620) (lf 47834058006599) (lf 47834058006599)) (node (lf 1056857) (lf 1157536168062566468) (lf 1056857) (lf 1056857)) (node (lf 3547567) (lf 7748380186566983991310) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 141837671120900) (lf 3293509) (lf 7231925395697705566222) (lf 141837671120900)) (node (lf 12416524455) (lf 963880282359513160) (lf 12416524455) (lf 12416524455)) (node (lf 12027664488512367419398) (lf 8043699245025388494892) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 1827025) (lf 1126007669787672644) (lf 1827025) (lf 1827025))) (node (node (lf 43433863667727) (lf 3244411) (lf 9002893895968383074326) (lf 43433863667727)) (node (lf 16174686353) (lf 6346391609265000529936) (lf 16174686353) (lf 16174686353)) (node (lf 61028197556239) (lf 9298239979323086733370) (lf 61028197556239) (lf 61028197556239)) (node (lf 2007157) (lf 7453124191697502322696) (lf 2007157) (lf 2007157))) (node (node (lf 100066162573463) (lf 1144003925751349272) (lf 7453286336677250744356) (lf 100066162573463)) (node (lf 12416639129) (lf 9150296715071022415900) (lf 12416639129) (lf 12416639129)) (node (lf 134704738771141) (lf 11006148641) (lf 134704738771141) (lf 134704738771141)) (node (lf 2072701) (lf 1125974681821478920) (lf 2072701) (lf 2072701))) (node (node (lf 105014032031895) (lf 819749701120606252) (lf 909824988512075826) (lf 105014032031895)) (node (lf 12819292319) (lf 8043564129339985739806) (lf 12819292319) (lf 12819292319)) (node (lf 104576584825608357357961290) (lf 891797393312587802) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3424537) (lf 108864805060676) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221798021) (lf 3457359) (lf 9002902898769591320590) (lf 13221798021)) (node (lf 4094009381) (lf 981897979403911246) (lf 4094009381) (lf 4094009381)) (node (lf 114912455614601) (lf 9150666019036560490540) (lf 114912455614601) (lf 114912455614601)) (node (lf 1876165) (lf 945866983227408458) (lf 1876165) (lf 1876165))) (node (node (lf 927837191354310794) (lf 3506559) (lf 6125057707475405668378) (lf 927837191354310794)) (node (lf 64325524299813) (lf 5829873772398985314328) (lf 64325524299813) (lf 64325524299813)) (node (lf 999913480378695822) (lf 8855392031758801862734) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1135043461982748884) (lf 6051225685288554807304) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 32437673631771) (lf 981874339434151964) (lf 9002920925262728740900) (lf 32437673631771)) (node (lf 138001394393267) (lf 7895990175650529263644) (lf 138001394393267) (lf 138001394393267)) (node (lf 14564384967) (lf 17248698450) (lf 14564384967) (lf 14564384967)) (node (lf 115457138711704186097745982) (lf 137448483930126) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 270353) (lf 927837191689322542) (lf 9224281871739832057924) (lf 270353)) (node (lf 1056817) (lf 8043699237328807100446) (lf 1056817) (lf 1056817)) (node (lf 1126021967331803290) (lf 882795697723179044) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3408159) (lf 134153975529546) (lf 3408159) (lf 3408159)))) (node (node (node (lf 40134926016521) (lf 3490139) (lf 7305604289999667413014) (lf 40134926016521)) (node (lf 7449600047) (lf 1080983768276009050) (lf 7449600047) (lf 7449600047)) (node (lf 113813212455051) (lf 9298140893534214635566) (lf 113813212455051) (lf 113813212455051)) (node (lf 136355549839560) (lf 137449758998636) (lf 136355549839560) (lf 136355549839560))) (node (node (lf 10537345157) (lf 837759150552727568) (lf 7305712378589747757082) (lf 10537345157)) (node (lf 30239992635415) (lf 7379409281792660979736) (lf 30239992635415) (lf 30239992635415)) (node (lf 14027448465) (lf 9372063014101892137072) (lf 14027448465) (lf 14027448465)) (node (lf 13872528070710125068344) (lf 7305658325498614562824) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 120407194837147) (lf 900809546275553310) (lf 9224254833649393369126) (lf 120407194837147)) (node (lf 4094074925) (lf 9371783744745506291740) (lf 4094074925) (lf 4094074925)) (node (lf 8120901719) (lf 738668406630522894) (lf 8120901719) (lf 8120901719)) (node (lf 3195139) (lf 108861986488346) (lf 3195139) (lf 3195139))) (node (node (lf 1315079681447600132) (lf 1080962877555081268) (lf 108859034009670) (lf 1315079681447600132)) (node (lf 2105505) (lf 9372080988917983051816) (lf 2105505) (lf 2105505)) (node (lf 6376087583) (lf 891803996489564198) (lf 6376087583) (lf 6376087583)) (node (lf 3162411) (lf 7231799294908138962958) (lf 3162411) (lf 3162411)))) (node (node (node (lf 900812294652559497) (lf 3441009) (lf 7231871356900223533078) (lf 900812294652559497)) (node (lf 7583703087) (lf 6641512492847125954576) (lf 7583703087) (lf 7583703087)) (node (lf 59928551710789) (lf 8043744286519220420662) (lf 59928551710789) (lf 59928551710789)) (node (lf 7584211023) (lf 91268592222216) (lf 7584211023) (lf 7584211023))) (node (node (lf 17044108140551) (lf 756694357796782104) (lf 9224281848650087874586) (lf 17044108140551)) (node (lf 12819292311) (lf 8043744270026546003992) (lf 12819292311) (lf 12819292311)) (node (lf 117661972979906) (lf 909815644542287880) (lf 117661972979906) (lf 117661972979906)) (node (lf 1702429936633724986) (lf 9002893888271801679880) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 10478164998020239958042) (lf 878297596123529256) (lf 1098969576329035814) (lf 10478164998020239958042)) (node (lf 1564735) (lf 8043537107742221467678) (lf 1564735) (lf 1564735)) (node (lf 16711885001) (lf 1157559254183215118) (lf 16711885001) (lf 16711885001)) (node (lf 3211535) (lf 107763280150566) (lf 3211535) (lf 3211535))) (node (node (lf 3154436103) (lf 1144021519950659638) (lf 1126015363751706706) (lf 3154436103)) (node (lf 117111747322053) (lf 8855247897879028072492) (lf 117111747322053) (lf 117111747322053)) (node (lf 17114587295) (lf 1157533967831318578) (lf 17114587295) (lf 17114587295)) (node (lf 3424567) (lf 7231862345302922264590) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335435) (lf 3457353) (lf 801718806379905038) (lf 1335435)) (node (lf 11342749833) (lf 1135017068199903304) (lf 11342749833) (lf 11342749833)) (node (lf 117661167575234) (lf 9371864818334892130348) (lf 117661167575234) (lf 117661167575234)) (node (lf 2105561) (lf 1157536168196784198) (lf 2105561) (lf 2105561))) (node (node (lf 96216999387275) (lf 3375485) (lf 891795196839772182) (lf 96216999387275)) (node (lf 1378133375436881971) (lf 7822131135164449013776) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 100949364644900102929432590) (lf 8855365009061525962828) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727329169461) (lf 9002650693891923230728) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 117659959279767) (lf 774708756574732316) (lf 7453367401470543560740) (lf 117659959279767)) (node (lf 12416524441) (lf 8043537106642709839900) (lf 12416524441) (lf 12416524441)) (node (lf 1098997070630109380) (lf 11141390374) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 114852675792889672121417788) (lf 82472901722126) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 122608365592731) (lf 927836092177694764) (lf 97863917731890) (lf 122608365592731)) (node (lf 17114325151) (lf 8043600158137004769310) (lf 17114325151) (lf 17114325151)) (node (lf 138003676356819) (lf 909815645750247450) (lf 138003676356819) (lf 138003676356819)) (node (lf 3195163) (lf 13154238532) (lf 3195163) (lf 3195163)))) (node (node (node (lf 4764803079) (lf 3277139) (lf 9002920913168100835342) (lf 4764803079)) (node (lf 103365905588388) (lf 1144027565989544014) (lf 103365905588388) (lf 103365905588388)) (node (lf 14027399365) (lf 9372080991117006307372) (lf 14027399365) (lf 14027399365)) (node (lf 15369543845) (lf 111061479833674) (lf 15369543845) (lf 15369543845))) (node (node (lf 10035389090458612408334) (lf 734172510832263184) (lf 7453223280784909303834) (lf 10035389090458612408334)) (node (lf 134702859460787) (lf 6641530511643681980440) (lf 134702859460787) (lf 134702859460787)) (node (lf 5436465225) (lf 9298239990318203011150) (lf 5436465225) (lf 5436465225)) (node (lf 1135041811574325428) (lf 6125057697579801018376) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 50031738724379) (lf 1134996726765027356) (lf 90167336337444) (lf 50031738724379)) (node (lf 138001260109979) (lf 8043591149838238384156) (lf 138001260109979) (lf 138001260109979)) (node (lf 14967038163) (lf 1319022) (lf 14967038163) (lf 14967038163)) (node (lf 17114587327) (lf 97866601611286) (lf 17114587327) (lf 17114587327))) (node (node (lf 1319057) (lf 1080959579020197934) (lf 1126007667170312260) (lf 1319057)) (node (lf 1564849) (lf 8043744273325080887326) (lf 1564849) (lf 1564849)) (node (lf 8389369947) (lf 1157536165915082788) (lf 8389369947) (lf 8389369947)) (node (lf 3522847) (lf 134154512400466) (lf 3522847) (lf 3522847)))) (node (node (node (lf 84122371432581) (lf 3440993) (lf 693636813369327638) (lf 84122371432581)) (node (lf 97318524477583) (lf 1135039058432458864) (lf 97318524477583) (lf 97318524477583)) (node (lf 129207314800843) (lf 9372080992216517935150) (lf 129207314800843) (lf 129207314800843)) (node (lf 136355549610152) (lf 141303619682414) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 14295441541) (lf 954852740864573456) (lf 7305793443383040573466) (lf 14295441541)) (node (lf 101717107957911) (lf 6641602569237720039448) (lf 101717107957911) (lf 101717107957911)) (node (lf 16174948553) (lf 137449759055994) (lf 16174948553) (lf 16174948553)) (node (lf 16712114393) (lf 9002758780282980319240) (lf 16712114393) (lf 16712114393))) (node (node (lf 102815008776331) (lf 927831144039825438) (lf 9002902911963730853926) (lf 102815008776331)) (node (lf 8389107757) (lf 9298077833243826683932) (lf 8389107757) (lf 8389107757)) (node (lf 5973385241) (lf 1157516373229092878) (lf 5973385241) (lf 5973385241)) (node (lf 3293443) (lf 137449289236506) (lf 3293443) (lf 3293443))) (node (node (lf 6641602578041397330052) (lf 837769597188259894) (lf 1126008766681956422) (lf 6641602578041397330052)) (node (lf 1663171) (lf 7600842279266732589100) (lf 1663171) (lf 1663171)) (node (lf 8523604047) (lf 945847192018108454) (lf 8523604047) (lf 8523604047)) (node (lf 3326251) (lf 675618016813301774) (lf 3326251) (lf 3326251)))) (node (node (node (lf 5033287691) (lf 3178869) (lf 747680008897871894) (lf 5033287691)) (node (lf 3288670225) (lf 5829873768000938803216) (lf 3288670225) (lf 3288670225)) (node (lf 12249124504285802504260) (lf 8043681238323460374586) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 62129856700463) (lf 111059801817096) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 30238650327047) (lf 878297595049787416) (lf 84669778198554) (lf 30238650327047)) (node (lf 3825655861) (lf 6198817663272125448220) (lf 3825655861) (lf 3825655861)) (node (lf 48933972369477) (lf 1098966828892192776) (lf 48933972369477) (lf 48933972369477)) (node (lf 139105067163867) (lf 891787500258377736) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 1302559) (lf 900812295390167080) (lf 7453367409167124955186) (lf 1302559)) (node (lf 8523341883) (lf 7527046288075924013086) (lf 8523341883) (lf 8523341883)) (node (lf 1794139) (lf 882787998994300950) (lf 1794139) (lf 1794139)) (node (lf 3375377) (lf 11140956198) (lf 3375377) (lf 3375377))) (node (node (lf 95668787273890) (lf 954865386523361338) (lf 137447141654636) (lf 95668787273890)) (node (lf 125907840311429) (lf 9371765739143089799212) (lf 125907840311429) (lf 125907840311429)) (node (lf 778321) (lf 97863917256737) (lf 778321) (lf 778321)) (node (lf 3350935) (lf 738668411462385678) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 2483101701) (lf 3244363) (lf 7748515294555805351950) (lf 2483101701)) (node (lf 3959808045) (lf 963882481382768716) (lf 3959808045) (lf 3959808045)) (node (lf 99135164195684672269221896) (lf 9371873825534146887724) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1153043564894748832) (lf 108859033698337) (lf 1153043564894748832) (lf 1153043564894748832))) (node (node (lf 113811198713999) (lf 3473789) (lf 7748542320551616135190) (lf 113811198713999)) (node (lf 102816619602099) (lf 6862963493724590800912) (lf 102816619602099) (lf 102816619602099)) (node (lf 122609439695047) (lf 8855419052257054507084) (lf 122609439695047) (lf 122609439695047)) (node (lf 1675407238955171892) (lf 6567716504954852261896) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 10330573028833030774792) (lf 878304192388087836) (lf 7748524313849688014884) (lf 10330573028833030774792)) (node (lf 33539064487963) (lf 7600833263271384809500) (lf 33539064487963) (lf 33539064487963)) (node (lf 52232641470487) (lf 13153894433) (lf 52232641470487) (lf 52232641470487)) (node (lf 1153060609606975676) (lf 97866064740366) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 8191075032088930599054) (lf 1116987276527599660) (lf 7453376426261984362564) (lf 8191075032088930599054)) (node (lf 516145) (lf 7822257243650597011486) (lf 516145) (lf 516145)) (node (lf 138003676356763) (lf 141297579835418) (lf 138003676356763) (lf 138003676356763)) (node (lf 3326235) (lf 115462009143366) (lf 3326235) (lf 3326235)))) (node (node (node (lf 2617434119) (lf 3424597) (lf 78072708431886) (lf 2617434119)) (node (lf 103365905588388) (lf 1117009266760155220) (lf 103365905588388) (lf 103365905588388)) (node (lf 7969930299079227113608) (lf 8855274920576303972398) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 196819963920422) (lf 1157562556744679498) (lf 196819963920422) (lf 196819963920422))) (node (node (lf 114908697059465) (lf 756694357259911184) (lf 9002749782979330211866) (lf 114908697059465)) (node (lf 12416622757) (lf 7600761203478323494936) (lf 12416622757) (lf 12416622757)) (node (lf 7583965261) (lf 9372026969911710318676) (lf 7583965261) (lf 7583965261)) (node (lf 17114521783) (lf 7453223270889304653832) (lf 17114521783) (lf 17114521783))) (node (node (lf 50031738707979) (lf 774708756708950046) (lf 9224471005331995918372) (lf 50031738707979)) (node (lf 1126004373065261210) (lf 7527109337371195686940) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14967038151) (lf 16375881844) (lf 14967038151) (lf 14967038151)) (node (lf 1056893) (lf 115458787917846) (lf 1056893) (lf 1056893))) (node (node (lf 1351717) (lf 819754099167117364) (lf 909835983628353606) (lf 1351717)) (node (lf 1548465) (lf 9371927861033094037534) (lf 1548465) (lf 1548465)) (node (lf 6241820701) (lf 90167335747617) (lf 6241820701) (lf 6241820701)) (node (lf 3309861) (lf 16778215532) (lf 3309861) (lf 3309861)))) (node (node (node (lf 92919001391241) (lf 3539297) (lf 7231862349700968775702) (lf 92919001391241)) (node (lf 96768768655502) (lf 1144050655733727352) (lf 96768768655502) (lf 96768768655502)) (node (lf 8043708269824413548682) (lf 9371864822732938641460) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 68727060930637) (lf 141304022384750) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 14295670941) (lf 1080953530431176720) (lf 7453376403172240179226) (lf 14295670941)) (node (lf 12416639127) (lf 7600833261072361553944) (lf 12416639127) (lf 12416639127)) (node (lf 1728595) (lf 725164211529007112) (lf 1728595) (lf 1728595)) (node (lf 2056315) (lf 7453286321284087955464) (lf 2056315) (lf 2056315))) (node (node (lf 981871590655615114) (lf 981874339568369694) (lf 909818391576526886) (lf 981871590655615114)) (node (lf 12685107357) (lf 9150566931048665137180) (lf 12685107357) (lf 12685107357)) (node (lf 103972048106303450790821912) (lf 1157533965415399438) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3416479) (lf 108862657576996) (lf 3416479) (lf 3416479))) (node (node (lf 8412526040113556504708) (lf 927848737836482614) (lf 9224317903835385970762) (lf 8412526040113556504708)) (node (lf 42336097181701) (lf 6715425585324827770924) (lf 42336097181701) (lf 42336097181701)) (node (lf 14967070927) (lf 91266847391777) (lf 14967070927) (lf 14967070927)) (node (lf 3195187) (lf 7305604285601620901902) (lf 3195187) (lf 3195187)))) (node (node (node (lf 10403045515) (lf 3408249) (lf 7305712376390724501526) (lf 10403045515)) (node (lf 11879702697) (lf 7526974222785304559632) (lf 11879702697) (lf 11879702697)) (node (lf 13960323274) (lf 8855364999165921312826) (lf 13960323274) (lf 13960323274)) (node (lf 69826438094895) (lf 134149546344456) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 10256632915856673923078) (lf 878304192119652376) (lf 7305658340891777351716) (lf 10256632915856673923078)) (node (lf 3825639465) (lf 6862900449926877265948) (lf 3825639465) (lf 3825639465)) (node (lf 64327672045637) (lf 10805690382) (lf 64327672045637) (lf 64327672045637)) (node (lf 140204578791611) (lf 7748542312855034740744) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 34636696870927) (lf 981877088682983464) (lf 9224254840246463135794) (lf 34636696870927)) (node (lf 4228243487) (lf 8855211861385427648542) (lf 4228243487) (lf 4228243487)) (node (lf 51133398212635) (lf 1098966829831716886) (lf 51133398212635) (lf 51133398212635)) (node (lf 3490065) (lf 107764085456946) (lf 3490065) (lf 3490065))) (node (node (lf 26940786663461) (lf 1080966176089964602) (lf 26940786663461) (lf 26940786663461)) (node (lf 8412670170696942895236) (lf 7822257251347178405932) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 761937) (lf 1157562555134066738) (lf 761937) (lf 761937)) (node (lf 3473729) (lf 7231871352502177021966) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 11074084997) (lf 3391821) (lf 7453376396575170412558) (lf 11074084997)) (node (lf 163831125213194) (lf 1135019267223158860) (lf 163831125213194) (lf 163831125213194)) (node (lf 119310502125765) (lf 9371900847131911159852) (lf 119310502125765) (lf 119310502125765)) (node (lf 1925283) (lf 1157559257941311558) (lf 1925283) (lf 1925283))) (node (node (lf 783713206245908618) (lf 3383707) (lf 9224317875248083648534) (lf 783713206245908618)) (node (lf 1482805) (lf 8043618164838932889616) (lf 1482805) (lf 1482805)) (node (lf 999913480378728646) (lf 9372026965513663807564) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 136905641074869) (lf 675614718144200712) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 12416393353) (lf 927831143905607708) (lf 9224263839749136498724) (lf 12416393353)) (node (lf 8254873651) (lf 9297933718055750565916) (lf 8254873651) (lf 8254873651)) (node (lf 12617996333166656897046) (lf 13288128545) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 69827243663455) (lf 115458251046926) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 1318945) (lf 819750800632234030) (lf 9224263857341322543172) (lf 1318945)) (node (lf 466993) (lf 9150422816960100646942) (lf 466993) (lf 466993)) (node (lf 138003407790235) (lf 747687700647411745) (lf 138003407790235) (lf 138003407790235)) (node (lf 3473693) (lf 137452242026566) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13745036271623) (lf 3424599) (lf 9224470993237368012814) (lf 13745036271623)) (node (lf 7449485359) (lf 1080981569252753494) (lf 7449485359) (lf 7449485359)) (node (lf 1486237360156401674) (lf 9298077843139431333934) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 16712081609) (lf 1157559258746617938) (lf 16712081609) (lf 16712081609))) (node (node (lf 936836693155233928) (lf 783715955024183312) (lf 7748380193164053757978) (lf 936836693155233928)) (node (lf 1499191) (lf 9371648634557661675544) (lf 1499191) (lf 1499191)) (node (lf 7583965201) (lf 9298239996915272777818) (lf 7583965201) (lf 7583965201)) (node (lf 139654621479094) (lf 9002749773083725561864) (lf 139654621479094) (lf 139654621479094))) (node (node (lf 10404369013426366930954) (lf 878300893987373086) (lf 801732000519438374) (lf 10404369013426366930954)) (node (lf 4094124085) (lf 8043618171436002656284) (lf 4094124085) (lf 4094124085)) (node (lf 8191327264458147414166) (lf 1157507577135939598) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2105597) (lf 90170288537626) (lf 2105597) (lf 2105597))) (node (node (lf 29140078338053) (lf 927840490224205876) (lf 945864780647383110) (lf 29140078338053)) (node (lf 1515681) (lf 6641602578033813061672) (lf 1515681) (lf 1515681)) (node (lf 1826911) (lf 1157562554194542628) (lf 1826911) (lf 1826911)) (node (lf 3424553) (lf 5682272792713718054926) (lf 3424553) (lf 3424553)))) (node (node (node (lf 756688309946753156) (lf 3309933) (lf 738672809643114518) (lf 756688309946753156)) (node (lf 1450033) (lf 5829855753602429288464) (lf 1450033) (lf 1450033)) (node (lf 1679437) (lf 8043618185729653817398) (lf 1679437) (lf 1679437)) (node (lf 1639378441600868396) (lf 78074452492296) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 116560313417880) (lf 734172511369134104) (lf 9002902905366661087258) (lf 116560313417880)) (node (lf 12282388647) (lf 7896026202248525037592) (lf 12282388647) (lf 12282388647)) (node (lf 185823505580115) (lf 891801246032773128) (lf 185823505580115) (lf 185823505580115)) (node (lf 69827243499579) (lf 7453367386077380771848) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1286173) (lf 1134996726899245086) (lf 9224317884044176670758) (lf 1286173)) (node (lf 16980091061) (lf 9372080982320913285148) (lf 16980091061) (lf 16980091061)) (node (lf 14564384921) (lf 78072707817486) (lf 14564384921) (lf 14564384921)) (node (lf 3547567) (lf 11006754852) (lf 3547567) (lf 3547567))) (node (node (lf 3154452519) (lf 1080963977066709046) (lf 1098989367538335818) (lf 3154452519)) (node (lf 11953868503918762827780) (lf 7600869300864496861228) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 17114587351) (lf 1157562554328760358) (lf 17114587351) (lf 17114587351)) (node (lf 3326259) (lf 693632415322816526) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1171471) (lf 3506553) (lf 7305793441184017317910) (lf 1171471)) (node (lf 11879686289) (lf 8043483056850111528976) (lf 11879686289) (lf 11879686289)) (node (lf 52232104534087) (lf 8855419042361449857082) (lf 52232104534087) (lf 52232104534087)) (node (lf 13577380161132323012656) (lf 6124958618387998687240) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 100615985504407) (lf 954852741401444376) (lf 9002758795676143108132) (lf 100615985504407)) (node (lf 8120639529) (lf 7822131141761518780444) (lf 8120639529) (lf 8120639529)) (node (lf 14564368595) (lf 17248206870) (lf 14564368595) (lf 14564368595)) (node (lf 1144052860663447738) (lf 945830695921139720) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 86441664369572614550798358) (lf 1144006675268616232) (lf 891810590136778802) (lf 86441664369572614550798358)) (node (lf 12819325103) (lf 6862972508620426952734) (lf 12819325103) (lf 12819325103)) (node (lf 67626072694859) (lf 747686059164614682) (lf 67626072694859) (lf 67626072694859)) (node (lf 3277079) (lf 11946262578) (lf 3277079) (lf 3277079))) (node (node (lf 92919941079177) (lf 918844286085726280) (lf 92919941079177) (lf 92919941079177)) (node (lf 5839069255) (lf 9150422824656682041388) (lf 5839069255) (lf 5839069255)) (node (lf 729121) (lf 1157540566109143108) (lf 729121) (lf 729121)) (node (lf 3178821) (lf 747675610717143054) (lf 3178821) (lf 3178821)))))))
set_option maxRecDepth 524288 in
private def p38812 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d0c3a0932b8c4a191a992c65707aa38025e0c02507f120d639e88352656318a41ac613265a1cf43a08c6b264a2f0417f873f18da1ccc3098c650d1215342da86cb10ee1d5c41a84fd265f0f4c23d5325a64a4cbc72286130c7a4cb43a0873f0d4d4cc600c83e0a65f1cf43a08c6b0e7e31b4309868918ca4cb61f3847aa64b184c23d873d0e7e31b4992874118d61ccc1e983e718ca1a242a685b50d9621dc3ab883509f94cae39e874318d21cfc63686571a594ca60b6932780f6004a992c73d0e8631a439f8c6d0cb22fbc3a08c6b078a0eec17f82fb17824a646285309a61208da991c43108f54c862a686caa63f11ec631531d90ee1b2298dc273097e1a0298cc34b0e214c5e43b88919126224298ac613078e0f14062531389f61f4443b530f80364c3c1f253118e821d0c324530f90121ee40e3530d8f6e201e4248806a6171d7c3c6530983921922983c1b5065e0a72982c61d05394c0e037843ca60338942408e56a41f18b490752ff863e48da97ec07702b94bee199815ca5f31384417c007105e218c3a652f7865e055297ac18502ad4bce110920910591d864418760a5e314cc20852ef80ee004a976c57f09bd4bae39e85e30c2d052e0a5816ca5d30e040a7819aa5cf4b9c1a28341163d4b9e589834f16894b9695887f4a583132496052e3a55e05a2970c609094d4b7e1d9860903354b760a48012a5b7052c00948798c0621e442748238c06208c27e52d58c064b5439252d98cd64b5e301926525ab227442552bf83564afa3f0c7e105514b3e1c292cea5a70e1436052d187521fd443cc75910f21b22967c277259b07b412d52cb83560d5c1be83c8a5930e1414d92b2a58f139c2d152c58c520752961c08501062b0a960c3e7086d4afe2eb8616a57b346468e83c895bb2b240408adca5771fcc1d443f787960fda954d2a907514ae60d881b304292bae39a873915d54ade18f8294a56b1d7c42b52b383da0baa958c75910f14abe301879b112621320b0d28b02c1214e0d5816c904721343e8c893106911be3ae88530c0508ae1a785b90cba08ac23787d110aa208a956c21702714aae1d4926525531fc444ec89f11394a9e2b080e08f1f1e3c3bdc8850ef54a9610a81f3836607ca896d12d0b0244a2951c4df1b530504416879190ea1e426d3cda91b4e0f22950c62707ed0cae28682bc85b30cac16c829ca53f09f41ad81c9253b342c68483c8a53709f41ad9299839208b26decdbd1b7e0f2294bc1ad24ee183c1e4529582d20aa43ce929390f61f8a948c35b05794a3e18480daa51b0d6c13e83c8832b06a40ca528b8f420ea43ae87f8a513092489f528786fa0cc2942c4450c454a0e1e68012a4bb0f2c92e51fd89c247f43bd52818f2649fe43187caa4fb159493b527b8562036a90dc43d2436087a93cc1ad0ad2048a93bc1ad024549d600a8012a4e7137c938c43f24df205c416526d8006050437287951092222a935c6331f0149a643a87688e531cd42e587288fd3227c3f4440b879a102a933c7350b9e1ca2932c7350e51498e449879aa4c31cec33f925f875221a443587f6a4bb140c274525b905a221e43a8886a4b3180c421889f1095495e316862290e3227c41d483190ca209644f882488230f34208475190621a5c3a8887090b7220c42d52558c520aec0eb477f90c61dfa626c7430e7e1cf4659866d195d31063a1873f0e7a313c62686571881494e1e283b304a9494630983c7078a0302912d22508811d263a48006a49f01d4220921b04414936036924b84860882924d2230f211d563aa87cea48f1f343a7c0070ea21d3a922c4412436481a3b3c8850ecd485e0118012a3fb2214415481790ea205a8fbc73f0e7a47dc37e91f70e7e1cf42b79217248e491437f83150c66365c71e8e031c8647f43128e4e8f93006c3a5c7c903861d2c3d951fd80e213cc26f882d0e961f2431491fc8f731d543dc52458c12485c2d183cf23ee4912923c609242e168c1e791f70c4e491639f873d07760ecc37f8623036a0cc2921c7b10f8d49063ff8828a403001c90081c6a47f0364009523d852648d426f523b909220c291cc863105d48de2708295246b20c442487dca4671d0439e83c107661ae435d853505d548c63ea87b191061ec2917c2a5052548b6012850301c548ae3a0873f0a0a1a9a914c8630fb5489e21f9225800e205c911c8750e91488603a843ea43f006c0e1520f8e821cfc15986a897a71d0c39f920f17a5487690a83e0a4371f3440dc84910354866233843ea3ef1cfc39e86090ca647dc38085a3242f18cc31a92131c35485640a87ff91061ffa909c7410e7a14c435c521187ce11ca907c7430e7e196c32e8c4a97a72f4c32b8bd0a3ef194c3a0873d23ee1aea906c1c52417001c900c7b111061d128fed1ff043e08a46dc51f787760ecc198828b062a18648fb86331b2d47de39e87410d7214448fe92010a6247dc903c071044147de3e4874b105a18cc8fb920709c147f690082451c62390c3a080710e7a1ae428887430a62481c8fe84e1105a1d2c3238817084210fc2338e02a41321d43e452079b2e38c42c08e3ca40b1ae4170853ea407196c32e8cbea40318d43198e1a8f7722143dd51ff80e2091411051fd8e821cf46f591f923f70b7c35d51f99c7a09146e851f79bd638f416f86331ba147d625d82710cfd) (ReplayFast.packedGroup 6 0x112c0928741198e0f141d983bb078202ac072929715d20c042aa873f19920d442de81a30e6605943cd8757263914060128012889702ac07287430e7a18241e383b303322eec2258cc102523412225c73f0e7a1d0c66483510b7a068c309844b19622ba46a281651b321e8494a875d1132140423d4cb188961cf43a183b30c1202ac07283c703322eec39f8cc90e82331c0758cbb196235e465b84e30b4a194c37f4d79860215541a885bd03461ccc344816526a21e6a658c0ab0e7a1d0c1d9860901ca0f1c0cc8bbb01d203ac3a08cc70aaa112c2b7873f19920d442de81a3062a32c41958cb70d1236640b286ab056a1e746c28759246e194641b84fa88971cf43a183b30c1202ac07283c703322eec1dd81271912112c65b8d790dae0cda225c73d0e860ecc30480ab01ca0f1c0cc8bbb024e3224658832b15d205c46a280cf0ca201e422592951acd194639e874314a2294c009432b8e7a1d0c1d98609015603941e381991776294439f8cc914a61d0466387330c1e155418080eb01d232ec32884e30b4a1b5c31193210d0e1a2c2878c5b0c5e0a5c195532186a216f438693170d8d35e639f873d0e8633241a885bd03461d0466387330d121c3444c875d0f424cfa658c3bb0766194c19b450186a216f439986090d0e18ac2808cb08d971e2c3ae887f0d95322e23b8c2b15391fce34582fb055102ae05587570e7a1d0c3cd873f19920d442de80ad834605a2055c73d0e86068c3a08cc70f0a02ac57485550602044a055c73d0e8602ac62d88770e82331c1e283c107760ecc05692971a8a03446bc8cb70a9a4c8417f8bc500ba4cca056c73d0e821d0c30983c7078a02b455180c500ae016432740ad8e7a1d043a18cc70fe632ec2a3884d0f4e1cfc66485bd03461ccc645839505ea194407f8119177617343018183015a334a645c8770e7a1d0c3a08cc70fe632ec2a38c8aa6431cf43a08743198e322e3998d450d951fce39e87430156316c43b8741198e1ccc081865105ea35140689321196d02ae3d387850e7e1cf43a18cc903461d046638613078e0f14345935715d24d642f685470a9a32ec65b87f30202040c5dd865106e6060c03f80c101562a8a3f9c7430e7a29445298d79019e4a540b6c50d02d902ae39e87430e82331c9ac85511916151c65d85ed0f0a4d5c57482fb0fe61e9c39f8cc906a2068c3998cff0202040c5dd865106e60ea40c1826f01562f1402e8cd2a6b31cf43a18741198e0bec39f8cc90d1621dc39986ca82db05b4009535785f6068c2aa8112a3f71d0439e91fa8f8321ac3e0532f834a4cba280c7410e7e140435347f5875204543fa935590f61e1a9a9c7f507514d463ab88770d954d3e3138646a5cb4b941d4534d834a045c059934b8f0e21ec3b952df996e035c62d522b8c264a54915862b08e54abe31486469a8b1cfc39e874319921d0466386890d1632dc0688c5a8fcb227c3f24cb18b4a1b5c3864167a55e059a0b6c7430e7a184c1e383c5077611d4225807900f6111c66080c102da4b7c6588aa316ba2eec04181291a894d2618086c7022e4d1e43f934590aa1e2a9a1c07900254d060819276a67f0d440b453198d164c6299ec603015e1d6c428533b8f4a212a994c3c707764ca406e47758f0e21ec427475b8eb61dd299cc8650f4b227c3d2533782a2004a997c11717de05a291ac7410e7e1cf435c86bb0d52144415f829f09ba48d4148532b8e821cf49954c9f8c4a327a4f3d32f13cd4cd63a0873f057618b4354532f8e821cf41e083b305d64cae29e86b8a61b083c98f4c2b8e861cfc39e8c2b261a332294ac625153a1d0439f86a9057634b41e283bb046e30ac94a4c9f8e821cfc64f53258b064bfa98fc1b10c5a075298ac7410e7e032c06486aaa623035c353530d8cb630ba94ac73f0e7a1d0c66483c5077608dc617865b1a5930ae3a1873d0cae19746154ca38e861d04309860f086e191a195c3c107760caa64fc2b50d5131ae21883f498d30f94632d30d038931863a1874104121922607c75f0ef12a761e28c0f0e7a1cfc6528743193e0eec11b8a9c98af068c94a4c0f981e18a49884c0f8e7a318462b873f194a1d0c64f81c9153b2a746074c638c521d0c3a082010c9131863a0873f053e18a4354873d0e7e32943a08ca30d1618a43a187410c9208046ee86331c9d31461f0930d03852fbe3cd88930f0921a63ad886895c30f141dd822e953b196469649e78e821cf435d483590fa203e435880e8fc3203443d88668ca31d0c3a0873f0e7a1ccc6368c6918d620d463084bb0aa21f8457081a5060219445f7826d0cb21a0443387590f0e279c08b46518e7a1d0463588350e7e31b41e283bb153a1a2c628822f0e861d040e681c90ca11f163af87c4953b1cf43a08c6b0fc22b841808c650e8631a441a8c610aa212ec39f8c6d0e66184c72286cb0cae21f4631875b101e279c997841a93cf1cf43f08ae1106a318401e8045262a2a723f0c9e70e7a1d04635883518c2154439f8c6d0e660f141dd9325263e0344628834b05f61b2c43b82370eae06dc3f0531f93ce1cf43a08c6b0e7e4c7c636532598ca279c39e874318d21d04635873f18da2fbc32c8e45263f1a2c0688c5098cb1d0c3a088352655279e39e883513ce319401292a098cb1cfc39e8c6d18ca1d0c634883518c2184c992931ea667)) (q (ReplayFast.packedGroup 6 0x105a3bbc1a3068604bc0b247758a9203ac089476580464b120b4c1a70b7605a235fc1a3069a05a2340c7370b6a1a3c3884139800e492409c465187a21414274451d8602155430187750225111e02b809e82470f141dd812304661942091c61308f6048c0128bc500f2184c1e283bb046611dc32843c788ee0fca1cfc7430e8210849a7412399f21ddc39e8741078e183c1e0839f085a111c091851d020203fc35f451d8eee0e7c21683c70e7a1cfc30983c501862a941d98bbd0102313c12d873f0e7a2ef41cf87770c260f141e3842d01862a940418cb3081232f42e687411996151c3b284210782183c2238123021e020462780ab097e069c5db8a5914b61ccc1dd82dd03da0af45e38c5d0a3a033c065850f00262d7c275834908a24b8c23985bb194914763b2873d0e7e2edc3a08ccb19721a346dd81b915c230ba223c73d0e7e184c1e283c70eee0e7c21680c3154a10843b28bb70c1e0f041dd8aed0a3a336c2878043088e2f1c15e91fb0429147639f873d0e82332c576855506021ddc1cf842d0c260f141e380c3154a069c1fd86090766135c34080e50a664bc40898cbd02121e0c0cd889f107614742e08cc30b361292340c73d0e7e184c1e283c70eee0e7c21680c3154a18241d9819d177a020c659840918b5111e39e873f18ba2edc3a08ccb19721a3469c439f8f0e1d043a187770c8e189c39f873d14b6103420780ab191a12ec665855107f61064408885510da21fc29887650e7e1cf43a08ccb14b2296c05587330c26182466d801d0d920e7c340801315c230ac652844709491e1e39f873d191a1ddc5db874114b61d0c1e386130c1e0f141e0803d01862a940228aed0246103c32385330c4e143c65c8d1d1a7213cc693476599821e1c08887e319921ddc5db87410e86104c6318629084219240fa878b1ace353c6a8802d003201343b287ef10120f8c2798ceb1ab91e2e3a186290e821ddc324842108261e1c0888cc9036e00a40fa8bb70e7e1cf43a08ccb07820ecc68e8d39003201343b287ef10120f841f1845f0d1a194494f8c5c8f0f1cfc39e8cc90c260f141e38cc701862a945768043178e080439e873f0c260f141e38cc701862a940d387e301ca1d0466585550602044c3c3887b0ee61e2c42a886d015612fc1398733076619fc644825b189e092c68947e399921cf439f8613078a0f1c66380c3154a069c3bb83fb0c1e18241e083b3024606745768bbd008a010c6468bc71af2102465987e3010634fc07492cd18d935e639f873d0e82332c2aa8301197a03ac2e681130f06351644f883b0a41332666387770e7e1cf43a08ccb078e183c1e08d4502462bb42aa8301199135166a284211981351666d8ceb8a66316a66dccdb176e33c439f873d0c1e33ac28784f319713326055873d0e7e184c1e283c7198e030c55284bf04e64d32663c777085a33063a18741255d1dde1e283b30e7a1cfc30983c70eee030c5528609094e09643f147798ef232ee3fe88128eef33046638cc90e7a1cfc9288aa5034e00f465d88550eee02ca65dc73d0e7e49445528cc1198e00f43a08ccb0f8632ec0ec8209178e0bfc0fd4cd38b6e4cba664c73f0e7a02ac1e38613078a12fc0608aa4998f02ac39f873d04e209cc5e3805b1549330639e873f19822bb43a087430c9e082402b8aa51977184c30483c5076632ea660c111003a49440304cbb894e096c3f1c73f0e7a1f8a65bc86d191721543bb4c8984e612fc0574c5b8e821cf435c40cd819a004a5f7c6250c452f1639f873d14b2296c0094bbb8b7a4cfc5748710976f1d0439f9295176e18ac28686a6976f184c23d4b5d879a0f141dd822d16b706c490b46cb834a0c042aa86cb02252d1e2de83510e220594574c8990f4321543d043ed87da11ea551c62b0c451d663ac8b5b168e04d458547598eb22e8c0948c8494a70f3431147f3836a0ad414d47af8fe60c8c18e8df68ebf1d7c3d747f39b3a0c7c6c247e3989e32cc0428cf88ca3194454e475da4be1a023acc12f024e2eda225c3bb078a08ca195c323043d05b6211806081570cac69c844b0e7a1d0c0558b5d14a21cfc52987410eb21d740b686aa8ebb1cf43a180ab16ba1d6498a844b14a2294c30980d7265211da3acc7410e7e034c06a86aa889732ec195c73d0e8602ac5ae873f19921d0466386890d164b7a055c73f0e7a1d0c6648741198e184c1e383c507820eec1d980ab01ca0cac062929715462ba42258a9d19a6010c5e292951a721a2c62d929b0ca330ac696444b8c26112c23b432b8e7a1d0c01e8651196e1d64574873f199216f41a8832b0e82331c2aa8bee8eaf068c3ab47598656112c39f873d0e8633241a885bd03461d0466387330c260f141dd8d4501a2316c0b2879d0f421d643ae87e311321fcc38881b7046e322a195c44b015603943a1873d0c120f1c1d9812503322eec0938129191233042d385a30df60cac5748d45245634e2328c44b0156039439f873d0e8633241a885bd0e82331c3998609078e0ecc344854d1af204940cc8bbb025233042d385a30dae135c38688950eb219426bcc73d0e821d0c663854d0e7e3324344844b06a216f40d1861302ca1e743ac883709fa0f4c23a8cbba52a34e2658c54d17df068c1808757822e2fbc0b2444b8e7a1d0c3ab844b00f62944529879b803a004a3abc7430e7a) (q (ReplayFast.packedGroup 6 0xf2c3138622a6eb046400e8064a6e7006c00b8ec4a6e31ffc003536f862a0afc14e536d848608729b5c1ff039d4da63e6821ca6cf03e49b2c77f0e994d8e014874ea6c31d3c3ee8290865b0ca419683c8a6bf15ac070535d862a087a9adc87711221c329acc38703394cc62339330a6af0ad46695351802e070a9a7c2bf03e54d26220933f8a224cee23e8410a6671604206840f08fa1444220926f168d4ca62c08b4724de4882990c749000e48243d88bbb843e071c18a8bbaa63b1034416847d102e110298dc02b0e9d1d2e0f981f1047207d43a55319a5be071c15f87b303e6482411c821ca62b01d42c08b47063a20b491b9209057e088411c81f2a5d3104c23e840c8e971d2c10e52e3854a4b7e1489231a462071a635c07518d54b3618e87faa593200c4278662a58b205440e87b10eaa4b0e0e192c1843a4ace0fa928d847207ba551c3cb1545495e18e8293043e0a7c11181d69caf13cc26e478b86ee1e2a669c32f053532c626e924107c931b60d8925698d7160418e8441052a1f7c40e4c578ade11f42204bbb853e0a6a5a3c58109c12bb640d844095bb154c635489f83464b8a0b0c1a302c10f1e1e583c691271cdc990451d834a1472442c1a31775220e1a48c5690f71ce49a44875860a4b22437c54f19a521ae2db8cb090c7068c5a3485da5862b7242cc1b50f35215e03d8e5690ab153c63646cb8e721b2a20bc4b5082d1dd60d2877490a31cdc57648498e724c62423c30925191ff618292b28d931ce436446c58e721b120b2c1a302c9058e0d181628e4b1cd439247278e6a1c9a391c7350e451b1e39c86c68167069c05940af834e02ba08bc1a5022d044e0d28112822b069408a470d8e6e1c32388c7370e211c3e39b870e8cfb1cec33e47a38ffa1e8a408c855108d1fbe42a88108f5b21543d647538fde1d4a3efc7ef0fbd1e5e3f787968f031fbc3c0479590921e52413c86b104d208643588208fa721ac3e9463790f618da41fc87b107d20de43d8836901b21ec40647e790f61f9a422c8931089207e449881e8fd7224c3f54843913e210a3c9c8630f25213e43a885c8ec722143b145579106155a426c88310dd18de42c86368c07215c301484b90a2180a420c84f0c051fe642686028fef212c30145579082155a1d4c7f907511d163fb83a8800f1d1400347538ea6001a3a3c747000d161e39b85c50db216bc2c3417f834205fa0c0c1a1030105f60d0817c8163069c05841838342060a95ac6531aa12f162f08bc4976f1cfc5db4c2b8e7e30aa627c1af189d2ef60d78bbc8ecb06c43b2468186961a0292ac02324a932260d38c888eef16c43bb52af8e764c6a5e0c3cb17814a862b092c0829706ac0a5529f83524ba294bc4c924210b660d982d8a52b0f2c9504c4d99663132062c1af018902fe0d780be817b06bc05e40c3835e030a1fac3cb07e903060d780c088b30f3c22c419d835206720ccc1a903311a163a1868487e70f2c1f943f987960fe2273c3d109cd13961e884e4a3eb1cec8fa440f879a103a206c3cd081913a61e884e889d70f442754455879e115222ec3cf08b907be0d981ee88af0f3c22b445b879e116a38dc73f0e350a760da829c83e306cc0f841d38362074a0eac1b103a9073e0d881ce83a306c40e841d78362075a14cc1b505310a6e0da829a832f06a40cb419b8352066a398c73d0e611c6639f87188e2f1cfc38b47158e7e1c52617c1af185d2a961e58aa4a4ff0d8442947bf90f61efa3fdc2950fb6087a3f8c3a90c064ad43fd47e987520c943f487f0a4bf1fc41d4525187521ff43fd5249852a08843edd27f0fb5331e0c280a08953061497e44a380ee331a12ec4a90c0e128a12bc257075e0972646c06b1919328e6308ca29a7f189469f8e14a48b0afc14a52058e821cf43078609240948ae3188dda8e9b1d340034ca98e7e1cf437f4c7998f2330c6544c7781561d0c39f8c7699531cfc39e8ca898ef31dc36d8cae9aa31cfc39e8d508edb21243b652238e861d04309860f078a0f0410a84370c9d481690286baa437031c0834e578b3611726c2c73f0e7a166437e488990c622226bcc013019e04226b3c59f23ed35462cf86fc9a73354469c8e1a9abb1d0c39f8c430cb231126a8c4870912383a69fc7091c3d34e62418e309a3b1d0c39f80ab197e1b6c63f45878b0e1c944238855114d0fb630983ec9a27195c54e4ceb80e616142204cdb80ea4912665c6e724b61382664c185021d31ee65987430e7a31dc3368c7a8f9f1f3c37387ef1119331e0c280a699871b7c36e8122995331e465586db1951330672184811c2931e639f873d18ea31ec36c8c7897a301d490d4bcf97a219ac5e74cbd8e7a305c3a18c13179e19b46994cbb8db2300265ccbfb0db6308a659c6770cde02aa652cd970646395a64ccc99192e19646034c05953a1d0c39f8c8f0cd6301432c8c90991b05c401887698116001c911876898db068c17e811698d7045c20c878d99761e3262ec6a10c45313e13f80c085b706d416d829d0702041a617c4d3050e030a615c3650e312f1e26486168cff1cec33f4bc5835a04040ce4bbd89a203025dbc6a50e2d2d7e13f823295db0d443874ae18f4a1e0a552c0210c4e31aa52dc60708ed20ee2ad85dd0986185a3f1c63f0c82018a3c5c1a1095a021c3c3c6032676060a20bc54b07aa) (ReplayFast.packedGroup 6 0x2ee45ce86db0c6238920e6c1cd045d2b4630c8ad117e301ec2cd845a95a3184c0a58443152f13a41f5847a8edb1db40454857878a0eec1f8c629045d052e30c8d850c360eec1d98857066e033430483b30c32186c42b81991b0a187430983c50776052c31782371a160094009807904b203041f88bcf1949052e0a586191b0a186c42b8ca50766186430983c5077611ec119845900f209645e788598c52342a0a5c3b30c32184c1e2814b1796216412c414b8c32186c42b80cd09ae35d46cb8e3d1c06390c70d803900e218a46dc82290036504a066c6191b0a186c1e283bb0766052c42b8337019a2a5c3d78ad104b234cc5e5cc7b18652b4630c861310b12a5e06686190296184c6ae885980f211ec22c43f196d62f3c5e58a9701023592066c6191b0a0ecc30d814b10ae0eec19b861d0c5e18ac4298d0b07e20a6c6ae8079004a140c06680dc87e30eec1e2822f07660cdc3a187410e7e1cf41e087af057a2fd46018bfd17fe30045ec866b2879052e30e861b0c260fc4299814b002601e4970414b87e218640a5800910b2138c1f6845a90b30eec1d986191b0a0ccc3a187410e7e0f141e084e90b36110c3d786250c520af41178d0b17ee2f645fe8bff17e6300434686571c8911463188e1487e3187430d84eb09ce114400983f10c3a186c27584510e82004c221859b09ce18646c287430c26183c30483c507760ecc91f8d7900460074067819b286e08dc062810b0932488c21b82dd066e342c3d78bd917f22b445fe8bff152e2fc45e582fb0a8a099c25d80452699052e30e861b260a21640a580d125e2033242cd3050a662162982c6191b0a18741dd83b305360a6419b810500f6517242cc2b110b14bc622884e890b318646c2861307760ecc42c82dd260a0cdc2cd807b08f6116a42cc61b0c26488c970807910b1357630c8d850c36184c30483c507760ecc42b92f103360cdc14d93051aba0b74081814b0c52488c00e80c100be18f4030414b8c3a186c1dd80250a06004c274814b01b9357627380d1021132f61e283bb046632f46ae82491a6551fe2438d329c7b484c71e54678e7e1cf43049466a66701cc9994dbd878a0f041dd83b31c9208a46de4d0b9a5a08a4685547d86a2059aa3dc02507e951be00f946ea8f3068c1a68166a8ef05fca3ac75f0c0551ce28884e0a8e3006c1f2546f83fe074a628c01b18a151b692084dca8d707b412a539780ea4e5a90ec01b243951a63ef922ea8cf1bfc37e832f0b454e5e9cb843ca42b0f8490a944aa8cb1ffc1f14ca987760ecc65492b50661518e9238220a8c3318c12a545f8366188aa2ec3cf0b36055c27480d5002537ae3198ddc8f9f1f3c1104dd19bd647ec6e84de1a46e3782a2dc665188551664da866b135d377e3198c631bbd1f263e4821ea8af484c2d0545591221fe2957d2af196e3222a29c66518952bb657687cca8a3318c175544f8afe1382a26c66b1895512e03a843c8cd319cc33480aa987318cc6ef4c3788861682619cc330e861cf461b8c38a893104c3235447a88634ca61bc66b186d511620486469aaf121c2408d56a88709241228d4e9c1f18c47074bcf8e861cf45e7544190d22292a1fc1ff03dd2f569048220979f305c5e78bd4982f32cc3a1873d182619b460b543d8d16393aa1dc85306ba0382a1cc35710a550dea14809d01321162a1ac09d285150ce01383f4a8630d84119542f8aba191aa16c27b0d0950ae12b825904ee07c2a14c38b0335509e05380a1284b09e40625423a4761382a10c239269d507e1a2941d8e1a224495d541b857e4eb2a0cc46707ca505e21f84ed0ade13a2a0ac2bf03e1504e923821ea82318a4107842d27ca074c20682812751503e10093df03e2503611c82bf249120461c083308fdb0ac414d4589864a162440887eca8171674275540986a60cc2a03c3d125dd50163a687930275500e2ce8704a8030d6c13a83c89a4f349c69283c8a7ff1a9438153b5a48e08721eec3dd1006205c21e847d276a10429fec0070ffe4f5a9fdc1d503a60a7c11182910fb608729fcc2810d094fde10781d4a7eb4ac43635259a4b216229f9c70b0b5e1fc29f8c22303a54fbe262840ca5534aa439353ed902e10fa9f5c2b305314fa603b8b5aa7cf119c7b343dd87ba104c20793b58a224ed29f2c629041e10b432553e389ba4f862098511081d4f7e10081eea7bb13042525397a72e2072922d24503e54f6e18e9248a71310c49c453d9803200ac3a453d788ce0f929eac7492762205c97453d3852a4f46914874ca79f482c0e153cd870a09629e5c1ed0c9d4f2600b81ed0e954f1e18e8294a78b0d7c38d53c3884a10329e0c21f0fb60a4a211c423081d4efe313842107e94ef69b883e4a777167427453b987c24ba6974843c8b1f163c30b53b78ffe0f829dac4dd105a20a440b87ff087a4ba41ee53b3803239929d8d37107c14ebe10382d303e14eb614f8290a757132c34253a9898a1a129d3c441274b49bc26f53a3840a07ba9d0c3650e054e7e0148fc6a73b49bc220476d8eda1f329cdc82f09b94e6627684dea72f1d5410e539586021fc29c9c41d08194e46210840ca71f00941f9538d83f24d429c5c24904394e260109294a70f005c98d53858a224dea9c1c77b01f94e063d683a8a6ff06d4311537d836a4dda9bdc421081d4de618a8154a6ef)))) (q (q (ReplayFast.packedGroup 6 0x334313847310b20fc23c7c62907760f141178d2d0c26033431384730c4a0f041d98da704520fc43c786311bf11e3e54b83c107760f141d98da7045238143a1873f0f1e2dea3bcc77908311e3e384878f1c112fc654e87430cd2199461e4bd38f6207122c3c01b0d161a2463443f1953a1d0c3328c0887df1d0439f8ca10cb2302a1f4c58109bd052e1f88587024619942c383ef07d21d0c3a0873f0e7a32bc0a586b88b0f0fbc1f4858707e203343a187410c26189c2398bd30c4a193c5f887430e821cf430786b9242610242878cad191e329c23386891c092fc630980cd08e6195c3328a9c97a70fa42c380cd17a638dc38486251c652f4e39e873f0c321bfc18a86fd0ade03343a086b90d76484c28882bf1c52519c91b8de8977301cc22043ef8c4e0fba5d1c01b07c10fbe30980cd08e6161c1f88bb917460fba5dcc67102452e8e3358d1287df19c405543e98b0e18a406683f10c321cfc39e8ba30dfa1bfc2b7831507d232cc1f5822904361f3440d8e0f244219c454b43eb9b5e12046d543e98c520eec1e2822f019a184c304849f0b0e1d0c39f83eb182a32bc32d83e919210fae31483bb078a08bc06686130c12127c2c383f107de18a41dd83c5045e03343098609093e161c1f887431826195c1f54ba3819a0fc4707862907760f14117858707e21d0c39f8ba309024c046d582291a7e048c3358c28974718a41dd83c5045e03343098609093e161c1f88ba3182e31341f7c65d07d730141f4c47307de0fa41f59294974718a41dd83c5045e03343098609093e161c3a1873f174636f460a8c130cae4e5a5d1c0cd0c26182424f85870c520fc41dd83c5045e18c46d5873f0c6234fc1148c148b0f0fc422886291b6a033471587430e821cf435c86bb2426144415f8e390b0e39242bf84e110521ffc31386250c9e380472284130036218627983e28b0f38e406686190e7e1cf437e86ff28ce15bc18a858690af48a4148478f8e7a1cfc30c86ff062a1bf42b780cd0e821ae435d92130a220afc6ff94671bc10fc63138e030e861d0432784130c5236e400d80cd1c62390c23383e1100a48e440192090c4a393c62d8511039a386c31a80750452376c946821c839b395c71e414b8812193a066c857039a1e3c1f8814b019a1d0430786270c4a380c2878e4f09e6306a0e6c3f1029607343c780cd0e7e183c31386250c52380c2878e4f1b7213cc00d84dd183a20a434587b1038d1e3e0a58e43045218a46dc414b82960fc606683c507820eec1d98d2682971e3c1f8814b0c4a18a44308709045236ea430c6250c1e0334313850f0c521d0c3a0873f0e7a048c31886330cd219943388c4b196a32bc35c86bb10c2387c5dc84092795218639f87410e8633141e083bb0d1a13cc62c8dc323f60af232fc1230e861cfca268c4487e3052c1f88a97153a184c313847a87e31e3c0a580cd07e22184332865f0c4a1c2471f4861819a21843ef8ad18e821cf435d82bf0c6637443128629052238fc1528db287e31e3c0a583f115a2330c36c866310c21d54334821a95a32b4431987410e7a1ae42888ba30cc61c245dc4ad1a3f62b425dcc6251bb92e8ea11885e95a31cf43a086b90a221384416884f0cc61d0439e86bb057e1ae428887090db648dc3128df487e30f141dd83f10c32117c3c786d7019a182456885a500f611640a5874307760ecc5d186570db62ff419991fb240a494c24c944317a52e8e3a1873f16f719946144ad18dae1cfc1e283bb0766116c03d8337046632e46618cba952f02ac32b81228f1f1e3c1e283bb152e189c117873d0e7e18643c786fd019a2a5c6de86251c1239043a1873d0c1e397428784f3183e199460c4a978e7a1cfc30c86fd1bbd1e3e2b780cd0e821cf435c86bb0a220afc3c78e41152e37dc27088330fbe0a446ef8dbf0c4a0a9472e4a97a3f630e23c7c7410e7a1aec15f86b90a2215bc06686190e7e183c30483b30dfe359c54b831515a214fc0cc8ca923f6494c6c08d6d0f1e353c24c8b7980f2029a3c7c171006201ac0a0878f01f92b4630c8ca90e821cf417086ba952f18646a8414b8296364c0668e390e821cf435d92b5057e39241f68ded063e073414a87dd2476189c31284dd1c0213cc7224587a46e37b21f6d1fb0c6637520e6c7410e7a144435c414b824a033471c86190e7e1cf41dd83b30296392437e86ff1ace0cc48fd8dd48297049439e860907760ecc36b85830646169419b8c850cca3472066d213019a114469940cd8c32184c066859b152e2fc2066cd33019a199430c8d85019a052c1d983bb066e1cf41e281230cb208cc601414ba426161c69940cd819a34cc0a586191b0a0eec1d98ad1066e073422183ed2426161e2c383230c6236322c3d2130c32361471286311a650fb63a1873f078a0eec6438c730cba0fc45fe41cd95a202ac1bd921309d218646c283b307760cdc0a584d70872187430d86130c12129c03c81cd0f5e48fc14d41cd81561d0c39f8c870b0e31fa066c1cd0c32361439f83c5077603345688d9d0c4a18a46cc822f1afa1c241148b78819b033430e86190c120ecc0ce81990b362fc4a0383ed09d1073606686191b0a1cf430483c507760ecc0928199066e2ee40558123174619643d78b7b039a0a6a5dcc6191b0a0ecc1dd8125066e033430481991a661d0c39f92130cca) (q (ReplayFast.packedGroup 6 0x1d0431886650ce2379ca228c7687e31c2409187430e7e0fb63328c8684b71d0439e825b0d710f063ef829284b7144469e87410e7a1aec15f825b1bea4bfc71f92130c62387a12dc7410e7a1aec1dd83b30666033439f8609078a0f0435386a909da096c12a923305d604141f683f10b4a1ebc61a43f1829601ec06b815487db48cc066824523f248d46e0425b8e82033439f86a70d52052c1e781b30c46096c229923e84b706cc066814b079e188c3a0873f0d521a9c1e283bb266a48fc117844d07e108ae0a58445089e0fc20e6c01b18ca0f8a0a5c14b265608aa0a5ccff07da1d0c3a0873f078a0eec0a581cd0896096c662444b8e82052c3a181cd07da195c1e283bb0cba08cc61343ef8ba60dec96a439f86f61c9a12dc65b046630b20e6c22b0c2615d43a0814b07da1d0c64d844b07dd052e115839f0b0e052c39991fb04b6005464f83c5076609543098473039a2fc470141cd819a1d0c3a081cd28920f820e6c73d0e821ae4288822b100a48e45f881cd1c9d1cce12d8733019a1d0439f88588e67096c01285870296096c11580150b0e1ccc702807527aa00740158cf08e67184c23980090e7e0f041dd802310020af46858c0d0d162f7212dc0e504b61cca5a6c89d0e4d2bc65a68ba7024e31c237dc59d02ad096e12d86fb00ee0f1430986090766129412c8cf907da161ca3f8cbc8df71cfc39e86090df61c042d1921304551bee8fb800f04560f3406686230df60f141dd823307da184c23b83f107660cc4145822b0b0e34142c092131ba12a765788b75025e2daa54cc4e30b452a5e30f86fd02a61bfa4f3c6571639216635480d90d4d20065ae822a84b7096c69e473384560f343a0873d07820ecc00981b503660bac35d47218f42059238fc1650cf7322432ac75b0f3d15d61cf847288c708e492243ed84561d0439e83c107664cac35d846328a20fb472144638e7a1cfc12d8e4908c608ac90987010ade0eec1e2822f1c72161c03a87410d72144472184e1105a482440b844108fa342c5fe44638456484c71c858700ea1d0439e86b90a22390c231839f1c01118e18a846309ba19a49794463819a1d0439f84ed09e61a9c722425b8456161c3a186130c121b5c1cf84730caa096c2318a9d242616844008e3888c7161c115839f0295096e115839f0b0e052c23186550c2608ac1cf84730dae182412d945710b1096e23186550c2608ac1cf84730ec61c8438f80cd0e861d0432385870e7e1ccc1e283b30aea161436c8c9d194219b433d866b187e324412d809d081201fc5d48c95034206042a3947490b31d8c3a183c50766325c3368255187520062bf8665192d1d8e54b8a9c88c7318c309822b073e11cc36b8609078a0eec231822f28ae0fc63a1873f07e2301c61186571841118e32a861304560e7c23987430b0e1cfc2bf921308c62a7436c866519390fc611187430e7e480c1f846558c2608ac1cf8473019a1d0c3a08647082619240fa86d70b0e182472186550ec6119c6dc8e3d18a2135c2bf82230b420fc23b1c22b073e380a32ac58704560e7c06687430e82191c216864903ea104c30984731c86318c32a87430e821cfc7278e0319da376c3848467003200b49988c9d194220043b1804d00960c042aa84bf04e61b2433f886910f91956631822b241e279a307d23b09bd118e71c84671bfd1146220847d28e6104221bc323044108ae22884630456184c06687430e82191c3078649041e10dc0d8865526ed08ae1dd83c5045e08ac0ec80cd0b0e1d0c3a08613078201fc5f986490c8e216410a803d086211cc0a58d0b179a2a6454e8c0904ce19b425f867f196e02c25f9c22b03b2494a228c46308a208ac8fb807703b2184c30483c50766127c12a80a310b303343a18741078a0f04324864700b60852231c22b0b0e184c30484a108c607641e283b304a61d0c39f94470c6a310c6228e150cb22fca231c5871aae34e46b24451845647dc03b80cd0e861d04309860f0c92191c107843707962d6a115c6130c12127c115922b1b910fae00b874a84570eec1e28c63045e033463087430e8219242c380750456330422883eb090208a467193c9179d11461158587198203343a1874118c2318c03a864903ea386c6768db9005e08a400b93ce845703343a1874118c2318c2c383bb078a08bc32481f50e7e08ac6768e431b7208a400b8c13182a070c32b88588457161c22880cd19460f4c6318c610e821d0c32481f504561ecc3188ce31b5608a49a8422b80ea0eec1e2822f0e7e1cf4904881728961104231856f04560c5466187011b7a2ff660b821c8457088410f8261189a08a41154bf9858e0a425f9d3970cae310a2c3c5870c260e7c23980cd0e861d0432386491c622fcc715873d0cd21aec35c81ed08123104338945a97ef01dc6634bf397e637325facc83024e2d625f9c6331c612dee18f924895a308a4990478f8a6613aa1f8c7430e7e32620a5c3c507820eec1d992bd08ce34b2066c14b0c7a18a406683f11c5636bc1148e31029607d431386251bfa38cc90f87b70f6a48ec914878f081e14449098e5715a11e3e06685879c1e38c21f8c14b03ea033430986270c4a18a42398d2d07e20eec1e2822f0e821cfc7278db91c06119c1148c0d0b0e302a1f8cd2d07e21e3a42cd44b10361eda1f8c4670c520eec1e2822f0c26) (ReplayFast.packedGroup 6 0xdb443c8345161e2d5c180855516652d2630a83c30d092cce39b81ab035e29fc0cf86150d922204928826b04e62c6c9fc8b54961f1c1c43c8b330e02096c72381ab035e29fc0d48d5716aa195c32c8af11636019c679804500862d243228b0e80cf185499181af07720f0c0d68067041e08da6abc1ab035e29fc0d686410c7e2c3c033804319e52cce1a28737035206ac581836d035e29fc43c819f0c2a0f0c3598b3301d20bcc3428b5504e60c7492f87e50591096e30583b10dae1cc412d4cb9908220fc28f4b9f835e06a4546827317392d0e0d481ab173e04a45a1422b835206ac1154c83835206ac0d68ab102522b12566c1270b7a2ed243cc1a9035606b4566812715751b6639c83010aaa21e212dc3b90dae1c640d781a9035618543ac825b0db22a7c6ab8c8304d609cc65c93f918fd320e0d58b3f07721b5c38c8c830b7a0d440d48b9b0ba60dec39a819f255606a45cd85d3035a2b8c0d78a9f0e6a067c17e8301178632043208c7f097e191433f8c6f10da154c2374d57835206ac6ab87589ab31d6c3a24d5787721b5c38c825b0db218541e186850cca31fa6a8d25f0fca0b2a6a7c0e905e64e040c1425b835206ac36f86db04b51b660d481ab0db208ae1158ba09a7f103420884130a2230d269ec06d26d934e60d181a7034229bc02c8af89a67175429f4d2d828e214a68ec1050bc20662689c5450b92180a685c06b0ea5141e2838338992f08a464b821e9a0b01c43a94cff881e130c2084cf9843e33c692181c699db00040b880f68edb1db41104ce398b2160c6d44cc788b6130422e4cc580ea4ff2661c02107e533060148487244932fe3ec882d0526137c14f84ed01c532f6118898c9977002497a4bc786fa075c5e3931e8e831304275874109d132d626f925b0dc932b66568c8699671084313864a995b32b4657c6311a5d32b6632806919463482655c1a9035a14f40844ac9835206b456480ed175532a615e80de95cb000c5724ca7835206b41748106994b14641639236994706bc0d48ca18932028264fcc9b193b18d43188dd8993738643198dc6993301d40368d58992f000c9188292992b18cc6b04c9180ea01c46c74c8f8d9a1aa2643c0751a4531ee0b2817f0f4a1e6263cc1f50c9931de9aa935298e7174c1bd818098e30d443864c69a5621dca632c06d19ed318e37b873098c3027c67b4c17898e305a62dc309060607c254cc5d5153131662c184e098a310b4206423580be01942688c4e846308c41db8234979f00d42418bcf0e9131361de83b5060608cc0e74c4b80ca017c2ad84d10671312613984bf0cfd311e1808555022a4d2c0584c4581020ddc0c14c43897216cc4204c4188c211944204c3f86021b1a61ec5e7033930ee2c184de855f07cc0f88299053a0dfc13b8309055e052a61cc5610ab2103a61ac4dd186749041f14bb786be2eda616c07909321162614c6530c45309e17181f2984b146426e4c2389a2192a610c1ff003e18a49ef81d528de02ae0f88385060602aa60fc30703e1306660c8c1f090e12248bc4c1fa312120c8bf4c1d871e179c0cd4c1b87121cc20e5c1cb03dd306680790090902402a60bc279012e0302572c4f315c93056206841117fb17545fe4c138afe4e9a606d4550e190d6e00f81ff03a60d6c0ea4c0b803e4daa604c5e30e61301e1878106980b15fc5f94c038bae17742754c018b3213aa5ffc20903dd2ff62ad83ea97e711045f8d26f09c12f3e40b93029797107c19c4bc7860a2e9a5d4c387020a17840ce4ba784fa0d540a54b75840219325b5c1af035a007c0ff805e96bb008c0d581ad24f52b9642c83e4959720cc26e4a6d80da1d4a42cd24109bd211e19981549077009406e4801835606b406e47af835e06a40d68ae514da020c5654763803a017a3a1c5e1032d1d062ac873f8bba0ce239ec59908b51cce233944a8cd301e4329845a8ccf17d42fe85ff0db60dbca0e465f8a6a139a30bc36905de4aea309c5bd0cba0594574870e8c130bec34586c68b1f029405185e1020a0e1c2c3c077033115d614380c488a7156c2b4810a889b14f4208444b8c520742222c61d0c910fc610382d503e102ae055940087db02ac2c7432d81560cb21f5c0ab178d0f26055883a878b02ac95f43bb8156211a19dc0ab25950ce60558616829702ac1e440cd86720eac19d40ab829602ac3298ca9029602ac32983cf019a4dfa1d9c22907d5096e5fa8bb4845704a45a240ab9a5a02ac6994123a88219fa055cd3d02960f3c06687430e7e0f141dd83b30456330c0558623036206d41178333131227dc32c89fa815734f4115856f02960eec1d981230db202ac3b1844504b60ccc3338c7884b734f41158cc302461c2436c80ab0cb2052c3b1844523f60f141dd83b304aa2f3c5e5822f0666483c6f5412382461d0c39f83c5076619a412d825528a5096e0918d3d0456330c3a1873f07760ecc8fd833307d908ae0a583cf019a1d0c39f83c50766096c0da862307e247ec12a822b241e112c226844f188e19b465f444d989a197a225cd3d0e1237aa115c3c50766096c8fd8255019a052c1e781b50c460eec117822b179e08a43198da087e3052c39e83c507760ecc05581230ec61964222844919563094659822f28c2312212dcd3d04b61c2409183bb07660ccc3a0873d07e20c7c35c80cd0e86))) (q (ReplayFast.packedGroup 6 0x2a3401f84bf0d0a2e7201fc61507861a140208c83007e2d0c2aa819f035206ac0338af70b6204ac09687590b8a11bc43681af151a2e743328c48825b0104641803f168606a40d5806715ee16c40cf86d9008200fc5a181a90356019c57b85b1190617042be857b0b862e645ca85550352250c4a2860b07720ec4398810d0ca61c0c311871b0d0e1a8461f9313172d04363058615093e14c4713403f825606a4033804103560434096803f0b8217145cc86b10eb104ae0d480671286251412d81ab07721cd439b8ccf0eb204ac5d0412d8352019c0d58041190615242a98b9917221ac43ac863f173e06a45ce810d035e2a341e183b10c8a2d9402182fd01661dcc64587bf10da07ec33f81d90cda09545bf410d835206bc54684bf097a2e7431f8b90807f01040d481ab00ce2bdc2d881af151a320c0cf846f0ff2180c44c87c324c61f44985803f173a190431f8b6517220bf4578403f808206a40d5806715ee04b42d881af151a320c12d83b90c2a19e4139803f0d0e1c6c11588510cae19645c98a9d021a2e5c0bb8b8905f22bc49968b9082ef0ee430a83c3046e11ec31481c907ce192a086c1a9035e2a341dc83c30d1e2e2411b81b703922d9402182fd03f900fe0d481af151a06ac57b83b918e22e8438d869b0d3a2e5c5c482f906922bc401f4067808206ac1dc81ad00ce1c6c0868b1b168504360d5804102522d242e381a9021a1d6439a83b900ce1c6c34387190e0a194c64183010aaa186436181af035629cc5a084bf033e185432386c710fe11bc2d685ab166e484459d4067835e06ac020812914e62d245a084bf04e606a408687590e6a05dc2e38c8304b6067c11587010b5e391c32c865716262cdc0338b43060215543f8846f0e1621fc3634067835e06ac539806719e601140218b350c8a2c32086c1ab008204a430a83c3021a1a145a0410d82ee0104094860b03560ec4398810d16860e5c2d78b450dd205e21cbc041190606bc0d5812914e612fc2e3819f0db104360d781ab025229cc25f82730e76171c64181a9033e0ee40d686b30d622cc40868b3d01d20bcc6b985490d9a1c6c6bb93f3045505e60d58917122a0ee42d785ab168a2cec62e871a82ef06bc0d58041025229cc64181a9072e0dec0bb817306ee0dcc3ac8b2116622d243598b41168612fc623804307be2c32020c0410c2a0f0c0bc868518fd0e562e9839e82f306b40208ae3072a32042aa8301107206ac59f81af153e06a45cd819f07720f0c13984bf02f22fd438c871b10aa14741a4834d18a62fec9a6804325322f0a42ac9f313ea06a45cd81ab06f62ccc3ac451d84e60ea46459345191205c4089417984e6155418083510a3a05e40ba863d87524d14089451d86a216f425f82730aaa0c043f881730a390e5641c8041035a2b8c0d58b3f035e2a7c0d48b9b04b6067c1dc863d072a0bf417982f91786317c62986410d6631fc3ac84bf0ba6215438d864517ea31bc2de855307dd21560d68ae303562cfc0d48b9b033e1a1c34f869d18fa2fd42db854f181920e602089f313ea06a45cd825b03560ee439a8737199e1d640958bf4872b0104566863d072a06b457181ab167e06bc54f81a91736096c0cf83b907860ea495d9353268a21e444887bf18de25645e1804310aa31f441c871b17ea18fc2de885103fa31fc0db8659046e2fea4acc041159a18f41ca8958959b06a45cd81ab06f60dcc3ac86b318bd18f60d58041167e06a45cd83b906920d44629863d17e925660d68ae3035e2a7c0cf83a910f219146374879a68a154c57848398d0e1a6c5fa85bd0e190e560d78a9f04de09cc5e1864118fd010612d81af0352067c0d588791606049c1a18a91008217b42fe85490aa615545d78ba517660e54358875910722564928826f04e62d9c3218bb092b306a417e864516cd20e64548724872b06a40d5836906de2e3c3598758808306a45818127035e2a4443c804116ce010c13782fd16922ec425f934c808306a45818127035e2a4443c825b033e06ac1dc895900820e54179830105f22e3c5d98b8b0c822ec425f86b30eb21ad45d785cb0e4a229c2378acd0c7b1a7438d40419606049c0d4804106d60da45c38b8f07bf07b41e183b104a904ae599871a80832c0c09381af03522a4430a83c3008209cc31e40419606049c4ac81af03522a441a18879033e4d4c9aa8af1174a01043228bb280832c0c09381a900822e2c43c81af1522067c4ac834326a64d541d48af1174a190c5d887a124a220e444d812b07722c3c38d86870d4a2eb42db803e8083067c581812712b20d0c9a9935510f20f7c08b403f822e05a427e803f00824ec2587cb030686049c12d81a903560ee41e18acd176a2144386868b0cb22e2c94c8a9c95e3011408b495983521cec39c8bb10c822eca1efc1a91606049c30a83c307be1cec31ec68517610f7e58181a9024e21e40d78a91007e04ac0208753101201145d2829f12ae25641a1825b033e06ac30a83a90f4205a45788b0f175a0f7c1f38e0708e618f46144b0f835606b427680de960706ac1dc81ad161e2d6438d8b0316371a7434d80de960706ac5878b5910f22d5c180855503562d5c39c83b90e361a1c0d48b0306da06bc53f819f0c2a0f0c31286c70d0a22045aa827324a20d0419f8b1b26122cba599c6e917dd2c3e0d481ab1606) (q (ReplayFast.packedGroup 6 0x376e1048dda9bcf0c746f0c2091bbf07c4a0681ee9bbb51b4a384c5f85aa07ca2bdc4f30af520ae2798c5e826320ac91b877b026203f26edc2e903e137563db81c69ba3446c31990f6911b1f7c4464dcd807214645d94c3d987a0f8a59dc58100e62cea6e4c6252385370e13c814a9b830e2c0cc4dbf807220bc6124dbda7da200a6ddc5d70b4d36e6403881b25d22e8a327cc51041207bc0f886b50c9d36d6403923b1b674f8c1f14daf8b024e949104dab88ce4f526d4c633206d369e22e85d50b49368680184f31ff9367639886ba9b330af41ae80dc9b2f006c1148467258a48826c9c22900e248026c7c15f027d363601c874e9b130d4c15e4d858e121b92427c1c70cc6213c3d94d818c6a40826bec31d0fbe341407a829497734cec5dc4d79a04e13cc8104d7780e235d618e82291ae71d2c15f87fa9adb0c745bf4d678866018a6abc6190d6e1c1437e8359250d314e0f881f3040a18ec12c8b8b871a1aea5c4c37d02952cb610481f095eb0df46ab457d965a15f457a812f171515f609a857c965b2cb46298129171110ae215840e9acb148c61c84e69abb302435d473f88ba331c39f4c0785a6301c0f84d5786fe07ca6a7c5db032d34767ec8fdf09023f5a689cfc5063a3efa667c4812055322e0d68c8a997b403c152903a991706ac06d464f8812322c20493a90c9d328e18e9206994309e412c4857838a215c3da4c97871a1cc2645c27b0c9d320e3af888099031c6c94386fe97ab08e45ea4c7f8e3a1aea63ec7b90fbe3082638c2a5184131be0f8863b0d79317e42c83e2989b160418e923c988f160421f4c438f6e30fe3ee8c219842071261ec805247230922bdc2a5003613742bd88290f621ffc0e3865d28e130860fa94150521305631c86bc981b0b7c14c4bf997f2400a5facbf520012fee7f984f31fd92fe6319903a97eb18c47fc4bcf979e40025f8c6b918361af25dacbb51fc52f3e31a9024979714a42074bc78a1e159406d4bc38c6640925dac6331fe12ece5d88833168d2ec60398752975b16045dc4ba588fa314239ec5990e7a1d0422e4ba18f621f549174b7596ea0a425cfc42d081d2e762c08073244d2e6e1528bf8973320bc61d4b958a62139a5c7c31f16fd2e1e038831d27a248ba5bfc22919e2325a5bac2bf0d792d9e36886b896cb1f742b7880708b6117ca384b598b4a00fa5abc2a516ab0c842c1923c969309ec1294b4581b649f40714b3f8ade2cfa5a1cc1508b92b2e01c85191a0a2b2a59fc45f08b52cee41784de966f01c492b446d834e11b21cfc1a5073d2cce0d28d4e8d4706943514667834e199a033c1a500cd2cc60378bce8edb01b43b643ef83420fba597c5bb28f12b760d28adc8e8b0da43a24b21895e344a58dc1a718852c4e3168bc68c2f0cfc30b4b0f883a2f2a442c351110921ee0d2887a922f09cc48b47c384ce1f0a586c30518992c260d88cbc82c716ec0b14613869e184a431c73710c51d662aa875887bf12fc1ef4b038b7a31c2286c62b004a14341fb4aff80f2328239ec6530e792bee3148b7490a316f442847fd870a1ff257cc3871a392bde03c8ca295e30e3c61e4ae396d630822bac4d30ae92b363179432953f131c0604a9d86c61c624fac3cd28bd25661d783bd05d5245e25f80af196e0f7a43cc2e903e52156170829890731544364481f84ea094a3fac2670cfd1d1619f82ef0e891f0e337867e8ebb1764398475986021b223a8c555187d1c2e29e840e8db34d5408b46558dbe1952351c55506021fd2350c3c30762096234cc75b015d199e13984bf0eb911b625c87f9103e11b232ac36f0e4915f60938b2e8af70a943a884dc8a3b18c46c444738a6213aa1efc2730cf90e7e2aa9394872f06c492a43498caa02ca12dc1af035a08de2188060808301e40d781a9008108ae10781d283fb1e8c0b241c98f4e498c0b241798c4a1b3432341778c4a1b34324412d9afe04ae16f81f2821b2fc421f406786021554968403f807e06a40d581591a05010611c809e807f019c0d58041007e04d40d781a9025e29bc5a48b05097e1cec48581ad154e242412d83b90c2a043438d8b090b5e04ac3ac870106de391c72986570cd62bec57e812d0a9e154c2aa8aff15f22c1c1f38639250a11ca096c19f25a904ae0d58041007e04d40d4812f07721c6c58483450b5e019c0d78a6f16922c1425f873b04b6182c0cf861507621cc409587030ff2194c448870f0cae11dc57d412b835606a40d68aa70a92155458086b1160d043603381ab008200fc09a81af035204bc5378b49160a12fc139873b035a2a9c12d819f0d0e043458485af068a1c3444c846f0a9e15242aa8aff16022c1c34f86b115ea1d6417c8666821b1a1c03381ab008200fc09a81af035204bc5378b49160a12fc39d81ad154e067c086869d0d4a2c1c57f83010aaa16ac9fa8840821b019c0d58041007e04d40d781a9025e29bc5a48b0504e61cec0d68aa704b6067c1e183b115ea0cfc17c810d0eb20dbc1d49251191622a4393866d15e6096403f8c88821b06ac0d483b90e3206bc53784bf121606b45538909033e1ba43118c5d0d322bfc58385ab0db1019e020803f026a06ac0d4812f121606b4484860b07720ec42e085c50afa15ec2e18b010eb22bf4398810d0ca6188c381871b0d421a8c06f403f835e06a430a83c300ce) (ReplayFast.packedGroup 6 0x1e44a228d04999701c42c1832318b2338c665882d02e605d43c8920924ca04fc10f88a1069a498c05654bba37218cc8a454b98b0646f269fc4f31a7d52de14180c297a72f4c41454b58c66463aa59c031296301bc3a754af848640caa56c321261152ae18e9308885714a421554a9863e00c4a53c24900da518a6ffc0711bfd529661d923b1bfd4bce00d84f325e648d2a51c743032e125c208533f8b020c74635933f246d528601680192691527e2d1803ea93b18cc77d549b8c663c0aa4cc6331e294c6e00c931aa92f18cc77f549582e20502a49c55510f552463ef9234a88f01c43ca923b0e9e511c0158f0ca91f00dc0188ffea61300dc9844de780e2379a985c037261552369c38dff8fba1f346ff548ba3c23bec1908583291301c4937c02b27b21d3497c8791245249baa43d4370525521666d8ecaa74f16049a44d3fa74e34faa41c491092e0ce2a40c57f26931d4c9a4547f973e31442bf80750a2211f45f9547985861fc29a4d2f9103a4d22a3ac4610fe136ce2798db2a7a701d418f93d2a8e719dc373546f8afe51b618f924e989b0a946264b5789e62d5aa33c6cd23f551962bf84e1199620b440b86710881518631991e4a8bb18cc8ec52cb83ca0a525acd2cb16b12a761cb86cd15394cd6019831f00da4cd2a2dc633214130ce288829f16e920ae2c1882a96b313cc61983e8866b0ec41dc833516b133060378cc0a8af16048ad5453882651929d3c57f08fa4e9aa28c1c303ba0872a26c245045201c410e443780e210da95ac5df0e6137e63aa87b900e237e28efd2b523bd4e96404881d2749512e31991d4a89301ac942544780e2160c1918c59288b03c40a054438c66454aa1fc49908215056035803102e250543a6543d845201c496652ff80ea4bfa998c229243201c418e87cd26621fea69ec06d1a7950de14f93eca4b701ac018817124b61d32a19d3ed0d9a1a9c1af8718a8471b3435c86e90d51480e90186b8909f0a7c427541d8d9a05e43268285275150563bf80fca81b0c8c2c18c59199620b49048673240d4f263e693c88d4302ac35093dea803181c26485a508ad4ff610081d483ff2dac0ff4e018eaa1f7c70053f5a4ca060c9f9c75f11510f861f0856f08be115a9f6c6cd0d594dae23e844c8d5720b49b588328cc70aec1cb81d50446198c38386450d554f8e2888b9f1d794f3e36686b8a79718cc89253c98fba2cda9dcc585087d4ede36681d7153b2a74354435b884a1a120ffc35b287e07fca3781f103aa09d41c28c5b02954ed601693d4a74b119c03993b8a72b0c7c86140aba7be08040ea80ab03a503be0a080ef05294e0e01580371d914dfe1c482eaa3f71af435c91fb08214db62439302a6d748243ef8b36a6a3121c97851ff80e247fc01b9246a69b18cc8e052238c52488a6dec58100e6119c6de50918c66424269ec0331a7936ae0198daaa6970e346044c4d89e6313266dc31d0b024c54288841108fa31aca108cdaa6770a941e09234995306b41dc81ab077e18442878ca8a66b491c926533183d21d3a6ffc31d1bfd43fe31290fea65b1cc4360509b8c66426a995c2c726c14c4e319912aa61701c418e9309858e4f4a982c0751b554c06a10828e906b1b2441a8418a5ff4ba46fe52f584520872979c7b90fbe31c25e9c1f517a5377e0fa8ddea5e3092464652e988ce36e2970c24904414b56319918c893b127424a8338a5a314dc24e8410a597104c99940f581ea0a426decdbd07c92ee62c08bb8a58316040398753177320cc40e8b470a222ee295fc75324694af62cf845a9c030a5415f8e0103e511b62dd846ca57718948e44df9845237e295ac63322b14a660158e7c9a7b1d3c69e528d8c663e6a945c46707b9495e2339256a50b08a493ec03104924ed2327c64f173d44f689e927b8c6646228bfc63322fd49c63e9879ea4df05040798294a4b71e4c0a05257988e4ccc40a8413276d4956999802b085a3b3a929c42d2665491618e91fea4830e14129523f82e24a8a441c88307c92d0e57b8b42a46b20cc4048db2a46718cc88d52318c6642d259fd47111072cfc26f413982e200c418e80710e9e1d2409c87dd0f220a541498883028148ae94581689a1700c468552278c4a46ea441c2c30ae6220a911c625223948661148de8a427006c6bb52118c4a459a907c625239948160188a6ca4071af48fdc389181110a62148527081d2d0e6168499168547e603985812431311e0398c46a3ef0a1c1428062a24f119c72250d587020662810c62522b13f5e31291de88072d1c20184409bdb37b414a4e5d8a322d1a3edc229063a37a43ed922e9ca72bc43824e4f863e088271cc6291c7139263148625216d37a60388de89c8f18948ed4e4580e6160493883e989e60fa2721c6311f49390600d8f589c7f18c48ef4e3d8c6242d271cc625224d38de0388f429c6718c47d64e318c4e3e2a715c41300c938a62798c249c4b0a0c54f4e1f80be2ef40324e1b82e237aa70cc56f08b538563188f8e9bab0a946ea41c18f620702707c59f0e05382631890ea9c0f18c48c64e058072122412481710ed9380e2cf845c9c0308e4903484f8e0e213a6ffc463044137f611487b70f9a37e6960921e9a7b1f3469e43c1863a0f026fbd0d5063a45da6fac2c7052937b69c187d69bd70c846714785908a1e126f4c31d043d))))) (q (q (q (ReplayFast.packedGroup 6 0x31b46e883cf0ca615ec5f781b30c4a006c33984ed27da0a7c98586e39ada452a339c01b079e194c2bd8bef0366003c31286cd261622346e3914b08be50f422c82bf283a0f2435e457b8ce618a42bd870909e61b8a384c57b0dc61c247ab488d87ca32c46be88088e13006c38487db170e00c481147098ca601e4373c31d054a48f45b2922e8dc74aec90992228d4320cc4048b3e8ce7194c1e78623036206cc2bdd4c11ed200dc6e8801b170d0cae1078764848f091c161c6cd0642160c61d8b55105a20cc14f88870fbe323c14a8707057e31fc371424789da1c720ffc321187620cc3ef8295058e3da20b9c1ff0c5218940b98247226a47cc3ed91ee848f05cc0ff86250c52091c8de91e3225247742bd85110655091e31286290c320b0c123903f065613cc28894de8657103c31c91fa848f474488f84f30036091ca7442c3824a135ca77888d29da006c161915b00622e1a161c0790932369ca1f417383fe18a416181731fae2d5c89241738c4a18a430c832b03b21a84a72867309e605ca339cc3b0ce620cc7f88df9206d1a8663a84f3241d0cae35084f309e2472c8e642c383fe1894314863305860cac373864f0e1213cc7238e3900e2006ca238dfc8e1304f4a0646e7a22a2d5c8dd432ba0422d5c87c42c38642160c31286290c320494072828b05861b9c32794e508520fc4a519277019a0cac384806b02e237ac0a08ac50f2203b43ec82948e1313cc26b8bfb00363872373c4d7065613cc95d92230452006c038927d22ca4dfc6bc432b827a537a161c6330586539419086330b06135c1958e211b4214440358e1a86570c842c18673196a2fe43848ffe858743dc5ab914e83ff07fc7dd81ff1c6a0764190858318ea13b4279871d02e70c842c18e4d1c9605cc3e687dd111618dc195920705260a543738261068e0de416193529c6b38d48dc9157058e4c942888b9f1df60064a454e358642160c35084ed09e613c471a871d23970c848b382c700e2492466582430a2250fc81d4e358e3a4732350c3210b0630ec41987df052a0b1c8a68673200212646288ecd00e2532a339c3210b0601ac91f41ff83fe13b427986a10ce6472c71a91e30d9a4fb4a6383f1299e0d7c172814b040a07bc13d8176a397472ca19903f80e20c74936903f006205c412492070eda1f3423e931b18a23c32936c071079e01e424c937f16b6314400a9137288e37f48f851cba3a24fb414f82bb2396447c00d8d6c8ce719cca77888d27da409c8ad806b006249b400d82bb29d949b63a6922927e1456e3199004a04f126457b92d1081a10a42128338911b18cc8b546a183fe13cc276858306421a847d3871da7da531c14f87070526223437246a189e6456ca0685110e3a50fc5cf841108fa519c8138015003600643508ebea04f4bc470ec3210b065224747471d851604948ad940d0a220334190858309e613b4813801500364dfc38e817124da1c1ca638e1ca6ff06cc9a1c3cf2685409e145812522b6503428880cd0642160c279937f24b61c7681380710e394dfe0d983cf09da01e4009943322cb0c842c184f300e200749378ef2a2b70c84319858309da0394145940d0a223884711c6cd27da1af435c830326fd388627984d7229e2e7ca1f8ecf1b420064035926e8ce718cc8ad41ffa2ca19cc288813d048e005400d80190ffe2e7c0ff8ec08fff447c5718ef4848f53ac28b85151c463884038831d1afa20cc40484df07ca0f8c2b984b51096203c20c931b0f9a1f746f49207052a0a4c1a38261048e51e209ec5170a2a160c1908c3b16aa32d4416882910661cdc1a587910ffe1f7c14a80f3027919ce3399164966f005459b54ef8c664542a76c633220119ce28886330ce645445cf8ed1003253ae6be92348ce7160c1908c3b105a482444386e70ce610da09ed2a3027a000c2de83e507c612d444f5165a9be45925f8c6cd02f250743268285081a1a14303860d0a7e2fc2a74d1d10af6472aa73c4990819539603c8b42a9bf537c26e5165a2ca137441987df105a4824a71c023166d538619080eea2cb18cc8b2915b21f2160c1908b5516ae32d414f91590e0e323a8b2c63309ba20cc09284d729c2006c61a8ddd1a16104c22f916529c61b340bc941d0c9a0a1434286070b4a115c03c840d1ff145965ab857b22c9538e319940d22d55386319940d220130b68a78c2d2005537e91d8dfe986b006c61a52bd8ca64af2701c6531c0553766c68dfe99e71dfc09a80fc826300e428c813109c120ae415918283ff07fc67980aaa9b71d3c6fe54d98ab21af2a6bc2e504a207caa6ac1a1034a03daa69c633238d534626593f68dc31cd439b86e0a99f07cc35d86bd0bbe325aa66c1f50c95529632693f7850a1a1242cc85927ad4fc618e930b052650dc8b5527185764fdc77a482b8c624652200c01b064601c42c1882d10661e4490488871a0a04fc19586e5080208a439b882b110931d603894a48ff718d4318916682e7160c91d84df09e231640388795028204fc0b8817301e649243fd8261069a093493880ac8f9f1fec10793f08e3b1b3435e86b924060b9438e87310f9e176433a8c74a997006493753fd85764ff2a64c2bb27ed531e36686a6a98b4c2c8a754c1a982473270ed11d1c3a02aaa61c0f318b15306319914e865701c419554bf97de4732a5ec82d1066) (ReplayFast.packedGroup 6 0x2ac75a42c3827a04e4161831700564b0218bc64f03b20c5c18dd12729090c5e92b8f04858704f409c82c3062e0c6c893911d15c63bca18dd11915c63bba161c58100e60b0a18bc13d0272091c6268ef2848f08240f781f104720afc0b9c07327b504f609c813d002a006c00c81730c4a1b3412383170636119c8fc8daf103213b4914923927da30cc5a3431b8c4a2fec76543178c4a0b1c18b862517f6526a123c247058e43dc2ab8ec6848f1894123831788ce47e46d7881909da48a49d693ec848f189488c94c91ddd05ce09e80190036005409c8173062e091c31490ff224e43ea123c58100e6091c1f4882d2476205c9e48441174a3aba0ffc62924a63afa0b9c13d003604e40ba81731ed105d63149223224e44620b9c2c70032006c00a813902e60fa4446883282e701cc88e8ef3041e074c11192cc827b04f409c80e502e607fc0ba842924ae00ac01b948f1ba61f3c765417581ca04e409e817303fe00ac01b862502ea43dc763820f003e0aec0ea41ff8d9a18941458bb31676144427686b90d7a4fb4396830305d505d60b98625027200dc0ba84ed27da0a7c37141759b7a452a0b9c13902e62d642c0807302ea2ecc2888b9f03fe0b0e18e926e83ff4c2c7674175806e49520b9c139298a13cc59d80371ed104f609c817319b605cc09c81ff058600640ba813d0c4a0c8418d83da8aaf0aec98643db864218942c08b4709be14442768b9f27da0aec760431b905a20cc90488170fbe160418d43218c4a16045ab4175827205cc16181ff0b02449c1f4882d1066482440b87df02ea0c6c314913086370064039844108fa314459b8ec082eb0fa441987df064237d40ba413d827a45ac18bc2c7267d04f62c08073064204f41ed8c4710321e4c91492390282530c14a413d827a4c941638f72858707fc2c0807316b20c5c31282c309da4fb438e829f13ea0aec88043178aae4c2c8b541ff8b0201cc00d831703fe189436682c309da4fb438e829f13ea0c6c768802b26362d0c5d9431b973e10b4288864d17a62d1a161c62505862cec01b802b24a63b4218bc01b16b107fe00d807303fe13c427785571cb639648b58037058e4c244fa8bb30e9e0c6c18b82a10a22145c3db87bd173e3c340fc938d03d60984a3a8b9c8aaf16040398321261249bc123d2531d9d07fe2c0807309be2cec4168833006e1e443ef94e122d505ce09c85810dce05cc0ec81ff00321ffc19081752446091c7ce41758b020c8403984f307d2391465a813d16aa4a8c41483d70e6e1a2c9929465034205d407485570c6e31020ffc1730b0201cc0ff9223167e19cc27693ed0e3a0aec88f467385862cec01587fe83ff160403984f307d22cec416883300561e443ef94e10ffd05ce2c08173002a00640ff86250ce62d5e16184ed0e3919ce3129271223d07fe7ce84f307d220cc3ef81ff052a0c847cf41ff858e07fc8a841738b0201cc339817309e60fa459d882d106600dc3c887df29c24542373c1390b0201cc00d86e7189a2cfc3128b5709da4fb414f871d063a49bc1498ef50fb208245ea81ee8e3b189438e4b578b0201cc26f831d297a4c525a1c5110fba2dd259fd1d1064249bc779820903e20afc99282950fba1e54a22874e8dcf006c03986e702e619ce312858100e619cc27693ed053e27d48a8871d86421c724fac037265519ce16186728dcf006c2798b570ce72cec01b915082e74744a56914e827305cc09c86730dce27d4038831d281e3d62373c9f50dce18a47ac46e793ea1b9c00a8019168618cc59f84f323be2fec77d4b43a1f250447644b3f863a0b1c31982950fba48ec26e8511173e3bea373c9f516861b9c59f923509da4fb498582bb21f12d0e27992350fbe0c749858d05052643e49c1829f041e007c0ea49f580362d0c97989f50c4a2fe24facb4325e60fc4214801b13ea2fe43668bfb185a13b4a6386e90dde1c4c37886b90d7600fc29b82e50672052c341842502f130b600d92351aee34140158ef897f73144216941c97f335dc8ed4b4380362d0c31286e709e64cea5a1c01b168648d427684f30dce4fb414f930b1ada45525a1c01b167f342c214930b1a0a372c7fd93830f9f127462846e780e252ac8ac467382e604e43398629244e46dc3ed91148ce705cc09c8673222a1b9c8a48ae31dd600640158071063a1d24904920704724f7a373c2c700e20c74985801500321f3c775467382e604e400d930b229235dc8db457b8c6646e209cc4d70ca615ec37386290c4a19cc32794e518a60afc59f93b30272223491a4b3f8036223491a84f3287a3ed2446c7df278d19ce3738673111904e6279813917f5220e4198809110522363148b3e8ce7006c2bd86e70c4a194ca72867300d2223491a84f326164844801928522c522366858753006e523c3ed90028ce7194ca72801b0ce613cc985900322c6512490846e78af6194c1e7862313ea1b9c4468b4296cb18cc7af488d8ca60f3c3118709001e27d400d888d09da4fb414f8071063a35b4149948f27a1223632992350f2e1f7c038831d111a341422f8e1901dd1b9e3738b4383622cfe7af86331ea11b9e09280e50ca61c24a51800f09ae006c33984f304ae4c2c8b38da102e2092449d46738036194c91a86e70ce51c260078b428ce7342c329930b111a117c616457b879e194c2bd8bef0366)) (q (ReplayFast.packedGroup 6 0x2ff42744acb89e630d254ec305042922362ee84a4910b1874184830d0c99220e1af82bc90b70fdc42cc5590671206621293ef0c8d1fee0aa85db02b519ce121824922b911564d789810cb226ca1f0c1b300250f6e1ed808b003202ac1f0844b8c6a4a321f0c1b10c6639d47a6807b02710f6e045801b16c905d62798882811718d404580ab079e18cc0ba83db21ba01ec5ad43db89e600dc1ed92be82eb05d4329861901160f6c31989f526120a7c18f8a9d23e50f6e0d883cf00d2485a0bac08b036202ac1e781750c664374011932682eb00dc0ba84f3257e53941ed4175811606c416380370ff601b41218d3d13ea1d3c111829f0f7a07ac0fa844a827b331c23d408b8c6a2d94045863302ea3e6c31983e900120b1c09e88190ce6115441988091e4650fc24c8511081a138420983e09033194c30c8633103250fc24c8511081a104c61a801d09da50cc7844819803a3a320bac3e9001605d43fdc3cf0c6652fca7287fa87d30b1c01b83e88fff14442098c348ff72fbc81d408b83b218d404547cf86e62cca3c5c5d10f151f0e3128bfa8f27130ca0046678e76199a1f7c73507dd1e161e78c288e7b194c39e47818e6e221238ec625191d1c2631294c68dcf12c43e1416d804205b2371c07b25791a8603d8e028117022c35086e30c3e194c9a18633176a4cd489a46e3a9ca02ac16380e50c662ed485a824300da4cd49249135062a167c03d8e5302b91a866e8808b81164a341e786a10c3e1b8c00946a18d421b8e03486728d430f3c00987090c6619cc0368f228ce707e4163802b2636155e98487b70f7a4e3410b81ea88ab1ee43ef938d04320a52200c6331d190fa6036874713ea1eec12181eb037234f2100c6331de103e618582bc811702ac045800f00d201ec7a080ab246227d414f930908720f3c05582a1054a18cc18f80f90a2243cc87a8bef02e71894a1140f9806e1d343bf875310660b1c05592f926ce137407e84f109de171c2c58785022d022e055820101f205cc87b8fe3214e3abc018806d240a31445cf90fd0e8e1d24419847d0a2209243b3920909c20884045856f06430c540b7815c82e703e41008dd1048e18cc9f18172848f01b478940f984020f3c009824701f20c842888b9f1ccd0c8607c83cf0026187c1f4803100da4be42b7845b08be4ec4209840f064206b40d7806119b10c86190845c87d3352c73f8c51173e0c86293948281f303e42888633173e39d207cc3cf0026187c0ba82c7006e03e42768321053e27d41edc06d078318cc7914321879e004c1e0806d06423c921e0c2c7006e0fa49b343218c3a4fb2123cf690c3e00dc0ba83210a220f0435084ed0516039412343c194da3c6a190c2c7006e03e4276832100da3c6a190c2c7006e27d42ab9366848f3e7430e8e2284030f3c009861f29ca3da430f94e5251903e63508c351bba1e043ef84b501f20a4417c8adc83a3165422e41cb89da50da0b9c037058e27d43a99367053e20cc08884dd09da038209bc31f22a104ce121924881eb0d5419840ab8266006400d8015026e03d428c81cb07820744100862903e202ac9ef82bf19ce08e40b941d1a62a3ada0e5c1330032006c00a813701ea00e428c81cb03a2189431893fd1d79074607a8519007204dc09980150036072c9bf83cf003206cc0e88c290c5239f418e8e051d79074609980190036005400180f50a3207440b88deb1e1a091c76041d18266006400d801501ea3a3c1238e7c83974dfc5718b2d057e3c4c18e81711bd904ce07a8133039603d46e680711b7e13cc71f41cb826e06cc07a83cf07b618a4571820118520c8420086cd02ee2bec26793f9285a07440e581d28803511c3e687dd29c50f6e09b80f507b618941e0832108aa100475f44558c3200e428c841500e2341497c93b1101615bc22f840708fa1152200cd771e090f6e1e78137036603d407284d718520f6c5f88413187a13b4a1943db807214641ed8321226e01c42c192f887b70c841ed8d7723e10f6e28c840118b10f066f3813781ea04dc00a80190c6a0f041ed86290dc6083c33946e39d921aac72e4673802a07540e9829f0446198e18e82930fb248246f443c181ea04dc31a80150a320f3c1e0862507b606c4614863122d21aac62c43db8c6a006c1ed43c181ea04dc31a8019003600541e08ecf1d5e091e1238e2887830f3c07a81370c6a005428c8637036218a41078c2903aa0a7c1e084f309e245ac3188cca878330941e088328c6f006c7a843db8c6243f209bc0f507b604ce312807115960c746c684ed0fba521a098c0390a320b1c31b8131026e04cc6f64637858e00e428c874d25f233cc9844557853e0fa608880e087b703d43fd832189e62b2a18dc62901550c5e1e781b30ca62fba161d20b2719091e31486aa82eb0a942798b9b13ea1f7c03486a0827b13cca488b9a82730f343cd40f5827204f40ba80f5002a006c00c8cdb0d9a1894123846723f207fc6d788151d6a13b442d866315f503d60ba813d027203d41618cdb048d0b0e366862500e600ac98d8bb316761f7428884ed0d7a506c9f6424783fe3bba07ac6250b02119c8fc8859173a2064276922924724fb45a3829f01e907fe3668625041207bc0bb864d099e50b20bac13d03b204e41618015003600640ba864f063633bc75f81ff015505d60ba824719be) (q (ReplayFast.packedGroup 6 0xe1c02b820b032a02d4049814b06760d741ec420b80ae03fc1838387028a05ac20d80c907b1073e0da81b305d506fe474821711d906ee475821711dd04ee47a88f7002503ee0d28adb15ae2b6456a8ad308760ff47054001834e06840d280fb14be2394000813b003e06ec560827f037e38ac56393e9177906fe107813a837704ec00f81a1034a03ec47288e3000206fc96e8ac5037637b20dfc2230276007c58681a70342069407d8a5f11ca238c000819f039e0d7420d8ac3042e4b74562413b800205ac09d41bb83764b3a09dc00101f606840d2801d11ca238c96e800101f606840d2813b02922b0400e81a714be2394471819f158a085c561841b060a38ac5638bbd03774b6c97e414986c208b209dc1a70342069407d8a5f04fe09e45608ac3042e2b1400e80010342069407d88e511c64b7207dc001033e0c1c00e816b0232032406580fb00ae106c09d83af07b237440a481b5055224d209dc00101f605ac10581bf0276067c183841b00b2032c090801d03420cec44a81bb126a057426683c5014e0302105c057019200745af81ce81f70f1c06580c9003a069c0d08a8b151e2a4c347850d01f64c7c69a40fb8342069c28688b51166000400e820b25ba50c407d8a868a1b03240d081a715160f1c54980cb151e1a3c45a88b3000205ac00e850d25ba03ec543871184fa08b2286c5fb07420e740d381a1150a08c454381d3037206f438843c7834e06841e3850d150e0324000816b003a08c46e3931f0e3514360d381a1078e22d44598001003a4b7407dc223034e032c0d08a8f01922a2c45a88b30232000400e81a5057e2a3410b8219151221d454281cf037235a46fa92db00ee2a446a3803101121dac3bf80fb0a2213642728db0878f032c000816b003a0c1c0cf81a100b22d7c09d841b078e05240dd8894878f067c183841b00b2015c0908119003a24d42668339078e05741be8dd1036a0aa600983cf07960aa21e3c5970e2e165428682a8837706840a4807b078e345c15481ba88370e146e143c7998613341e3413b80b2015c06586010bfe0e941d081a1007a04ec03d807717fa2d845b68b7316ee1df420d88130fde1f1443681fb0c6647d23bec3d307aa2dbc154c4cd08e906fe13f822c83770aa41ea877c8277068400e89391bea0d845af4001800206ec0df8307003a214c08c80cb1bea02dc02c893502760f3c9bf8013036a0eac17549358342013c02c83f31a2e24d449f83d512962534009493f92a625440094935928e252400941bf800206840d288e511c61e6a000c1bb034a069c0d08001037e297c0478ac3042e50e456248959722085c5c041bf837606fc0478307016a0cec02b811901920f641d588528efb2e5c10b8b8487b30a6c6e842a99706085c5c941d38452341a0dfc0010446003c00481a70342214c1ab836506ba2a345498217151204640df88750452073c68341bf8342069c546821715122a2c1d0839d0232032c43a8a8f150a1a3c34081b9037b225494982a88003069c0d0800124fe2a1a000d27f0376024405b8079001206940d08ac100ae0164000813b88ea032c1e340018342069456081bb00f201a400482bf16de3404000811919f500060d08b6d16c22dc40d181bf00020f5c0de94d50efa1e4409d843b1b5a37ec31781d2837b06840d28ac1037a03245b441bf9af200e42068d1e8377068415f8deb24fe33b4027805700b2046406480cb039e0f6403481bb16da2dcc0df83f316de0f5468b41bf899a214c1db80c08377068449a8cf519f606fc5b181bb1bb906fe0df8ddc926b068c0d381a11af6351c6b480311bf253521ecd27f1bd633b402b804f0192073c065811900b2068415f89391b460f2c4a98935129224fc0dc8d7b1a8e35a46d2807107b237726d1c1a124fe37ac676804f1272015c06481cf02320c1c00983e1036a24f4499895903720cec6bd8da3063a251249cc9371272004a4a2c943128a004a676c1a7034249fc5438deb057e007408c80c919da4b3c544821728722a32676c1a1034e2a2c54381a503462a140e781b91af6351c6b48071006237746768df98efa49a43c892ad011137d60d381a1116a22cc0094deba4fe069c0d081a514be2b04a1c8ac5042e37ac5614ded842e2b0a6f5c2792799379e98b86c69bbb00c46bc4dd38b0204ea6e8c1ef05d5373639886b897fb134c5fe4b13837231d2159c2b3162535f61b0814b04fa35f26e3c27d286136fe13f8283039d36860a28357250d35f613f805e9af34d94a6a4d0b852e13ac27480d702b2056c03b8ba899e706940d181a703422a9c0278a6e99630c1c6584cef86ee06025c4c30317110b4616882ab053108d600e81190469332e42980da855f0b7c1574cb18abe4d02647c5d9067131fe035949498eb31d485c90b10afe42ba63ad12d0b0a160c8904c6da2d243042c2915698a7314c8af90bf0b0a454a629cc530b0615fc85e4c53a8ae430a221c4430b4d3136860817120dd30f616f86c0986747f407e4c2d867e30a617b925e97fb0a1c0604b1396260a6a5fdc38504f6052a5fcc5590e7d2fc62ac85d506712b7656e83f697ab132c3234bd38c3a2ece2618b75898a191a5acca1f16122d5e32c8a1a96ab002c0704b438a0a168259fc64d1677191c14292b8966f142c3564b33819a0ccc1c0815695f7177c3824add87f2) (ReplayFast.packedGroup 6 0x1de405840fb864e0a6a04cc09921ae52e48da4099813247142c290d8813316042bf90e080a70f3c9934051887616b4027c7f9108a162a000c1a703460004028830701f6053c1c380ff039e013c45881d300a601740098a750132026c03b80790b1e29e4208819914fa0ff42ed8e0b1b0e13ac53f85811c21074e00e814f070e014418380ff039e03ec0d380010346013c458807f0c0217fc2fd83990be6004c0318099013601dc03c81d314e2163c53c8199048a29f430385db0bce29fc5419265114222943e88827091a10ec53b929708ea29ec1e984d909f1013e0d1804f00b202540468013079a0f4448d89211a3e0ff449285e10abe14fa0fdc4e50d91074e1c3807f074a0e642f981a3034e026404d8077011a29c40cc8a790bce2a0c33b824d0fa62294932414f81f600040d181a7034229bc679890b1212053c0478012837f0ff420c419f87fa123a0a7c1a10346000407d8cf3034e29bc484890b029e06fc57e414f829e228c00081a303422bcc02881a714de015c5778d390c0217fc1d283a1073217cc01e819f10fa1b2458381d310261f140fd824524ca1acc58541d388320ff435a8b00833f1f0440781fb083209141fe926516021adc585414f8342068c00080fb19e617fc1d092b103a62bf40cf8b0b0d66053a0e9c1a30342242448581a714de06fe0488012833f4ac400081a303422bcc02880fb1a7201fc30085ff07420e642f9867724ca2294413848f07fa2c0435a814f8d922c1a07dc0510002068c0d381a1007a03ec5378d3900ae2ff45778b05029e2bf460b8af3033e1efc43391f5049233d20cfc3a5074207ec1218cf4829f069c0d081a314de18042ff814f16160e240cf86e719422bca0cfc86d0fde10641fe86b71601053e30083a5073217cc335867f10ca227493240fb80a20c1c00085fb073a0e642f981a3034e0e1c07f8ba9033a2bc40ca81cf0c0e176c2f28125003a03ec0df8a75116229f453c8a8314fe0174009814f14e61b7c0e98219033e09ec12c42198c020e941cc85f3041719ac0a1c67f28821c9a07dc05101fe0e1c0ca819d003a2ea42f284110c0e0c1c0e78af10002068c0d380fb00ae2ff40608c4f033e09e4105814312422c9458b8013042e053c59c414387fa050a105c92516322c9c0098217029e2cf20a1c1a31aa6385c0a1866b165503ee209805101fe0e1c0ce801d1752179420880010346069c53e8a7907fa018c6a980010346069c967820901f629c20e9ca73060e37441ec828b01a2162426c8a7a837f01640608c4f123609e458a80131646085c0a78b34833f2a0449580c1189e004c13c8b1d029e2ca410b8b4082a3090c6eb41438472090c0f78dc481f7090c6e24051800201440d181a503422a9c5d48ab901f60e1c46f81a714ba23840098143155609fc0608a9f177a181c2668ab708162acc0cd8ab507fa01ec0a88e0b08762aea0a1c1a50346000446f88e103422a9c02880fb0026069c52e814300b613445548bfd01822af41db8279155a085c558929f029e4a1c2f385e5052e2afc55b8aaf1b7e19ac0dc8db6828706940d1800111be23840d08aa700a203ec00981a714ba019414192cf155a085c558929f0c0e030207dc1a3034a007c11881d3155501460d181a50002069c52e81a1154e023446f88e10f350006000838700a20d740cf8303029606fc4298143083609fc07d820b0e0106fe00e820b00020d740d281a701f60e1c0cf8303029621d46be83c481f70a5c6d04051841600040d281a706c203ec0d9821906ae01440df88ad0ed506fe028821906ae115a028c21906ae0edc1b080fb0366082c0008387034a069c15492cf078a03040288607037e050c0cd42a98416387c004800d0f3508661b080fb041600041c381a5033e1df43bf814304320aa4440814a85530e1c1de830505a60f1a10cc20b0efe00043be836101f60e1c0cf818504320c1415480930ec50aa63bf81430efa1c0210cc14b0406093c1ec40fb841600041c3821901f622543be877f030a0aa244ac0fb06c2082c00081a5034e0d5c22b88ad11561dae1e280990f35115e1b0820b0ed6000207dc361041600041c381a5034e2ea444a83b706ae49041e280c10c0e066c0a1814701f6007c0df40fb81822ef454f84cd08ae102c0e980fa912b000410c836104160e1c0d2819f0efa1dfc0a581431103007409d81bb04f221d613b805e84330d841058001057e0ef41da83050432007470f42198efe1df40c282188eff0074665477d828a50e210cc2190ed7024c0468701834a00740dfc13b037706ec0df8012843306940d38a6714c2298c534805f0372086400a801f1b3e35a401b8d78878f0674303801d0182017a1e2ca6514c6085c5344361841600041c3819f06c20f1400e8d7c878b0ef4116801f1619082e0008387033e0c1c07f83c5028a0324154820b06c2052c101827507b1082e0008387060e03fc1e2814501920aa40a1819f0416069c1e388bd0a1b00741f044e583f61f1444043c7800203241c3830701fe0f140a282a91816074a1e2c19f0002082c1c3830701fe073c0d38af9032a06642ed85e7003a214c06480cb06c20d5c1b284e50e020aa41e2937f1816026443a8013117223544618b1311790f160008387060e03fc064885306ae0aa410483d883a7074c69442a985360baa105c0ff060e)))) (q (q (ReplayFast.packedGroup 6 0x194c9bb40a5866e04c430585a3192200fc18a822b0082230c43286110c1606bc0d680a51c5e47fc6e582df0a2e14fc0b681f319ce03be11c802b28c5029601f831504560104461860b035e18540d68581014a11f424f84a502da493c3b58239006e00ac0958cd8814b00fc02088650c22182c0d781a907860ec407780a504aa145c9c8853e8a2f010461e86f710d903be461803f062a08ac2c0925b07860ec412c8d6123fe03ba19bc3b9076211dc19b4515890233aa098c0410c4e04c219ac8ad008104c6098851510ca0efc1d8833505d6327c30583b10a621b043bc87308263145443283bf07620cd4175822b1186184430586150786095428b83fb0a7e163c3df84a70b121d8c2448e3b1bb204c46f8458f835e06a447545178a2a0cd428b8af7193516261e183b104aa21941df82eb118635046bf8d8310fa0b1c3bf451787720ec4198803f0ade08ac2c445158be611de41d8040866b01040d9883b066911b646180390056337a18cc53126f508ae11580411a12005c12d8cd08457010441d8b5d063208ac5664319808210843f7422b8efa010431781b10c2a1e1423b40418082185423d40f7924a230a073c1a9035622c2020cd190082005400d80191a123344119822a8113146401c92f88083010407389210dc6219407b856f011223bc2c740f7807e0c5448540899a0601c446180310e8e1dec3b380070f6205c4666843910ca0efc1dc83c3076215bc2cc85fb0b1e239492d8d27062a0c6414d829d053e0afc6c981c52402505407b82fd042e145428b886f011211b49de45fb9a0601c446180310e8e1dec3b380070f6205c4432856f0b1e496c18a829b053a0a7c15f81c5240203dc10b80430111039e2fd8d03118606ac0d68233190e348c073800900ee037467b84ed0062331469540e7835601041df81a907720f0c1d886fb02aa203c18a8397253a34ac233822901cd203e30881a9035606b4287880f01ba002497b45fb8bf604941df83b907860ec449f8c911a46252494e812519221d24904821f045234aa4a4c12507720ec44a48cf70ed615bc01f8b5d0661252646193511a5d24fe2fd8315007e32b43a9881d0ade348c91084671a5517ee46180370bf6343a49cc01f045517ee49588c3005606cc2fd84e5027233422fdc8c30056334400481af035a17ea495c8c3006233da492c02b00623352490ccf715ee1fbe6578d20866f0cdc3f748b9803a4d0a020c0411a311dae0d781a90ea6518c40e8239088211f405240e7918606a40d6821f15aa2dbc07387cc81df04ac6a54041917203bc4618925124233dc4958d2100721dac0208cad28c51dae495876b126b01dc272492b835e06a457b876b1a4601dc3e080a1013e15bc23e8239249d249600d88ee924322e4485c06d118600c447bc74f0f9a08841248d2e917303bc45c88ef96ba342245cc315007e1fbc47788b91a3222d4656856f0036348c67b88c3240a207422084871a5d23be68183231a7523960188171280921f61228d948fdf00fc30581a9035616943f785a081cf039c3a7458990ca163c67b40ef9a2a1df42c483b907620ccc1df81a9035603bc0aa887d0012322c14f82bd19ee346469d890b063e0a4c66887d916d648249268d0e81df34543be83d10b120ee41d883330ed634dc69d8d03063e00fc2b780ef240e08e4477888b1b0a34aa2c4c77d11ca21f465688c319ee345468c8d3b006223dc00d85891a1123de18f88c30e9e23da48dd421256d242e18f88c3195a4c6c00c88f78f9a1f749848221256e508468748e587720ec4199876b1a2a23946818d3b11860f4401f80ef240e08e447787dd256e0afc16381f31a1d23be2b788c3035e06a43ca8c7f19ee23ae03c809e81df230c01f8cad0ade06b43e687cb0f2a48a463f8141256e03bc67b80e90e9e01e447a927491cb0c7418f8d9a91c306d43c248d58486260201ac0350e9d230e4328cfc916b06a40d588b4917306a40d588b8917b166c3e048b980ee055245ac59b116301ec0ab417d95c205f2456c025191522562438bac8f8306a40d587c084b7008412d477f835e06a43bf48818ade4be243ac01b03891de61dc83b10b3200fc19888750ef121f603b877890eb0ee41d8807b066120ee0d581ad0a0620ea436c1b326ed219e00b81f924190cd619a87850be521964328ca7193921966558d20908f055c198481388424a52407c6110a1e06ac0d680dd004632a23bec335035206ac1dc83b10efa0ccc3f7c07b02a90cd630583348fa7108438547c593ce2c7a3e0c07702ad1efe64a8d4a8ed7182c1dc83b10ed51dfe6188a9b01062df23bec60b07720ec419985a1007d17ce30583b9076217ca3bcc1a903560ee41d886fb108d1dae19b85a7007d08ce1dc83c304651d8e0b881a915922e32380caed0439180610a864a8bf7082402f45f38662527a161c02d0585163e68a8cfd1a060c7492d458980460aec64545099b9e38ec6b891ff1b21139630581af0352185424f80a0891b0914240939688a348ec40d845088af142419c44198c4e19321ecc56326bd0f1e16f83a4878b158c27343a583e209dc0f942038406093c0f743a18abe15942734399850603121b0cffb200212047fc432786460c7c854422b8c5208aa169c3870216065a154c35f0e2d09362e7873504e619ac95541d3821606620a7c551008e) (q (ReplayFast.packedGroup 6 0x3b62543c4c50c952a161528f08950722dc005805f12e6239c4b5800f020e24cc05080e9010639ea540c979116e25cc0d9800f036a06c44bf866b04aa25940518085197a3fc253fc8b714fb01144b74a7b940613444664a79808e23e253bc1b1037219747ae47af931a1ebc50f4a7593ba271414689f294e725cc4b783fd12e901260218049119129c62ef86fc8a9f153c2a98a0494df06cc18f8ed094d324840964a6792ca06e44c04a63931e0ff44c84a5d94ba276c074895494c303cc83f4a5d81d603b44a04a019232248c1fe891e93ff0eb412a49e791ce076c47649d782fe4fcc39249538e7609c492f494d8b9a174c522468d8d1a0bec3634949801e06d4066837f0c1524fe163899e926b06cc12b492b86fe0952492c4ff09cd248629684110bae13aa25cc4b90b7202bc38788910ee1245e1218245122d242e005800f13e604a44a248f78c3a13245ea48ef8016048406e48eb8c3a15a41878b3a91cb09f495c48c394560ff450642d385a6066a45ec359066522d64fe867713410c9e0da81b1064e06d40d8910b063a42e2458c383181122b62c2832313e5220600d93d686ab1f343ca813e845b06c41aa822c90fb0a947da486f8016036a424c2fb10921a2c6f3428186c606c4140822e90db06cc13a825490cb10b438548638016038a42dc97d10c6243242cc24308a920ee1c78730901f2ba4581480b801e06d41a98b328f1f06d43c7480190023e1418e8f4e90030c8c18f8f428fdf06c41148f5508ce3d623e0c2870d091efe0da831d1efd1ebe4f58a210db61ebc3bf47218e420ea23d7c1b104523d8a3c7d1af063e45ca3bfc1b51f6e0c7c7bf44db836a136a3bec9fb13f21a244f7477984523d2a3b6c05d25711dae30e864a8ecf06c411847638b8612b402847418c663e3a39fc38128111cf613980b087db009428183ec8def16749838d0b19a51b2e0d983d105d214d432f810b021e13ac06793368bf717ec208461580f23c82308c1850211182e0ab8357066517ee2eb8cff025917ce174853d081e07c432286bc8b1f0464084458995461c6a299c4c10a3b10bc1fa45178bba0fd426083c88a1336ec2754507885a018a272c3b50612332a26dd0ed063e432224ec03304861db20ddc1bb02761b2c4fc41bb88ee06ec10b86cb132d11de47686cb136111b64ea89d70025115e32994e487db0fb4273441b93fe28043114407853a0a6457a835302550ace3c7853301dd00fe01f82b287db00fc56e43eb807e106a1e4c03f10b50f0e01f8456877f00fc42c43bb807e2fea1dcc03f17f10ec601f873e867300fc6474337807e2fc219ac03f17110abe01f82ae863700fc18d432d807e127214bc03f0e79096e01f8506846700fc625422b807e1d020d7c03f174d06b601f8b0e835700fc1f641a9807e0cb20bdc03f07d505b601f83c8829700fc9754131807e0eea096c03f067104ae01f814a81ef2b94279927281df00fc20885d719fe359419c40e785d231ba052c2e10539010603b818d284d00fe65680a5045606bc0d481ab0082348c657803f1a4215bc57f80f702b224ac12d404181ce117c65680a50456010403b892b19ee1d4c14b881d01de3482020c8c3195a02941158041035e06a40d581ad025600fc690856f02da056466883150056518c14b823918c104ae21c80e708be08ac598812d19ed039e0958cf7026204ac4958cad014a049411588c310ca184430581af035618546908ccd066a05ec23b8d250a7e1464073875304661284691880b0f5e120c598840718222d4455084bd0aa62cba19ac041107604c4690812b11862194308860b03521854692853f0a32039c2508d2309062eaa073c1311a42230c28c812b125632b4115888101cd04c6095892b02620a5e656822b035206ac05283fb007e15bc0ac825b862a23da098c12b19ed039e07380a48257029403b81a90356055c095856f007e04b61fd81308257029403b81a90356055405286e30762182c39883b90666029403b88650c1622f430881af03522bfc29f83c30762027c61e8254807f32b401f40f795ee33da01fc0f704561d4c01f812b106601040d581ad004a20ec709939901b904ae9c2804081ef00fc288804126f604aa01fcd21007e01040d781ad02da2bdc07b8c65014a22d411583bf07720f0c1d892f91a4d00fe01f80a5045606bc0d481ab025a01dc64386fb04b61d4c40e80a108fa4be42208e2684b7029403b8041118606bc0d481ad0056028423e825b02da139212dcce917e6339a096c041118606ac0d68c9908ee096c6aa8e130062009406e84ed0259096e02081af035a05b407b8c99008206ac0d6802501ba13b40968d5b19d2389c1158cc11c7500fe23b803e826324d4052403f835a01040d788650c16184401f853f02da168405281a90356055c3e08c87001203dc40084ed1a4a04b6115882f09b500fe30585a1007e0ee41d88333035a2b9c46181a9175e03a4633803f052e0cd2095c04104b611b2077c4832605029623b8337026206d4020812b014a365428e80a50262182c2d1803f19220c54461822b008206bc0d6816d19ae00aca31823910fa04b2052c8c3066e04c4115804110ca184430581af035a02942c485a31c4e00fc03983150a120b7c28b853f02da07cc0778ce88b130cdc0988041036a04aa052c041026206d419b80a50257) (ReplayFast.packedGroup 6 0x143c5ed84d709c62f8c2a285cb0e4a228c453883f08de146c2dd83fd17ba13045ef40ad86be0d8c4c1836516220d645ec8985076e02b42f585f70b6e16c45f08be502ce2fb41b782fd17d2158c34d812d0bae2f7c3428be70cd6499445288690cfe09c438a8bbf0dde18ec31142fd86c60d641af816717da0d9458880ad0b622f942db8be10bf217ac19e83b7075621ac5b485db025a15945678ae517b20dbc033827304ce2a545e4809304b1059e1b1835f06ca2c4405685b117ca0eac2ec8adc82b32b745f240ad86c60d7c0ac82fd06c60d7c0568bdb0d46056432183651622260c1ac83ab073e2fb439387310dd204b49bb847b17b22f9409783ab0e621b5c2a881a3067a2f743b18bdf02ce2f942e085c717c62da42958527033a19a424f439f82b204b41b1835f06b22f641b780ad17b615443518be70976056432183651622068c19e83b707561b145f1855f159e0e7c2e78bdf00ce1d64139826710ee2a545e49263012e15f40b2439f8602068c420839f26aa09cc08b8a9315291b162e5846f114e21fc39286c50dae1d5e34387148e4f1bac0bc87148d470edc34246558daa04b2321c35f06c61ce417ecbe903fb1b44096415986be0d8c1ac8bd906ca2c4457785bf015a2f6c0d1833d076e0bf454a81fd16d20db432a88a90c86056430184bb15c905661af836306b22f641b28b1115de18145ed873517da052c2ec85df17be05645f183fd0816362a321c5bf06c60d641af8bd90a8a2f8c2ea85df0c8519561db875f15da01fc06041fd95de068c2f385e50bc22fb45ef8be30e6a07f459042fd867a0d941b1835f16220d645ec8aef015a2f6c0b284bd17b22c4457786050b7e068c3cc87a30caa227442186a316d2020c5ef814b0bba2fb45f187350a8a180a056c36506c60d7c588835917b20cf417e8a95015a04b4577816517b22c440968aef0b7e1e6444e88430caa1a8c5b4836d01062f7c0a585d70c872fb43218be48d4716fc2ed85e70bca2f945f68bdf06de1c9a32ac7990f4a22745ec8b1115de16fc5768b690bb6179c5f2865517d9190e36f8724815b0d7c1b182fd152a0d94588835917b20cf41d586050a82159c2ad856917d22f8c56783010c8602b499746438afa05943ce935502261dd4072819d16d115f60928ae0815b0d7c1b1836516220cf403f8569159e010c5df80ad0f3e1d6c644864317cd0bf61b2836306be2c441ac8bd9067a0edc1d58ae7159e0bf430285410ace2fa454983010e721d5c092812715c22da406280930332016c5e480e5177e0dac13186a285fb0d7c1b18ae7159e0d941ac833d076e04b45de80c500fe00f402d8bbf05fa2f645888aef0eae05942a4879917c61e942be4aef824e04bc5b485db17c915f62df8bd90bc217545b4857d15db0db40c04ae7876e01640624abf8e622fb2435c36306be07244358bdf06b22f641b683651622049c1db85f50b6e16c45f08be50bae0cdc0968be30aca15845678bdb01d60c040bf87a926aa2afc01e8045018a2a520e4c36306b20d7c5ec836d06ca2c4409383ab0c0e07242dd85b117ba2f9426684cb09822a545f38bdf010606043d58869189219ac5f68add8dd61cc20e4c36306b20d7c5ec83651622049c19e81c909562f641b681270e72068c0c08add24c61fe42a8854717b62f8c0b684d117be020c54a4add95da2f62435c36306b20d7c5ec836d06ca2c44093873903460cf41db8add17c62b9c577879924c622743d28843030201fc0418a95018600f45798be10a9a21ac3fc8acf095e01645ed4af386c60d641af8bd906da0d945888127066e0efc5f285df17da1c9e36f8727090e162a573c35f06c62b745f18365162216dc573855917c12bbe1af836306b22f641b28b1115db049c19e816495bb0d8c1ac835f17b20db41b28b11024e1ce40d183b70a8e2b743d2875f15da2c843fb8bdb096612b454a8bdd26460312576c3b706be0d8c1b28b1106b22f64093836d15ba1ea441f85470b6e2f8457385650ac22b3c5ed80eb15d30ff42904ae786c60d7c1b28b110b622f94096836306b20d7c5ec836d06ca2c4409383b70bb22fb45739267114e1eb456ec18100fe020c56e4ae786c60d7c1db866b15cb1a145f34ae1824e04bc5b48be50bb6066a0b3c4b502cd2b760608a948ef31de479f4abb876a2aea56dc08115b309940584ad781d20bcc08a468d8a9a1a32569c1a10966020c5694ad589b2170465c4ad38ba21e1a566c1270b9a2cba189c3130ad649da20bcb1b101a105a564c38103392b1e07f873d8bce066202ac05524f119f665d92ee896f12dc33e419f8b92067a25fc4bf0e792b167ab8ac384523e62560c55f02592afe075811487e7117c32e83d507e63e3255ec52f09d52aee1db835f06c6085401181d6957319cc7fe4ab786a60dfc0954ab5a45248e4444829309be1a3c3724887890209149274399898e0e62416c57f063e304c26f882d2412221ca39822095670a944e14ab18ace130c0964aaf950e04b253cc04914f222aa556c27104d22652555c9a7145219b45174aa9836a306414688b494eb187c007845d036a289c53a8c18954f041c2f0810a954327540ed89a693cf279c4794a9f84aa028a54dc53708212a4e01e80c495230cfc1a589fa951f4ce40c14a8b91da010c45f4361810a0d82544c9df255e2312542cebd150a))) (q (ReplayFast.packedGroup 6 0x103256dc40f19fe114c0964acf901236ca55fc01506362a8a55bc52302592a8e00d93b2952b1b3428744038b02206c91d84029527535c1d2812a951f094461349858c623b623f5c5d50b4d0f1e55b838b02a9000e001831f27810b7e03a80711e91023e104808e85a3176ca14429d85a2303416f83c7053a2adc0f940ef8a6203bc275461788221b042f1838318c50c9619f828d0c2e1fac192489f84d20d1c1d4487782520592435c26b0b7a0d2219ac353066912b639b84ad28f91a062eb84c1025906f634781bd0d010d6e326835b0c91210e2ee83c89073189c299c021173e4e2462885590bba14cc09644098d9a18949018409283920de1be81d703aa0c140d743e18ac65362188c6531545023e0f783cb086200845528063099a0f84047831090633dc43188f6884a70eac1db8252904701b49704821a6f64e44210879d8bba1afa3bbc52502591dd603581710a32338a3b9c3cb0026187461c83f68eaf09dc10a83ad04a51cf61d582bc8e4f0a0c05e46c5907e228a16bc6d305ae1af235fc02507ea0fdc26083c285c7309c171838b020d19fe21980608cf73664070466988ce3ce2332c1571592056a321c0d502b518ee1db83bd057918e68f482a5225517e688b82a5238515f62cd857d09d5039e29a80e68bef140c9dd45f18a6214d484545ed8a0a4eea2c3d43b01b915f630c859b00f60ee42744565882233fc0a5454d871e1cf228dc0ff033913f6142830502550aa638b82a906ca038a1a4c3490d7d13e639b836d283d127e25e8ada891f016493c419f895e067a235c5d3010e19dc9fa444f861e0852224c6e7010e0ddc54743a7896219bc3738831091d0e8e2de835102c90e7e20784a684b30eac1db8258862309e4060426f8c6a430a105cc73267231220e4c55b025905a61be81ae801b0f441e5800d178e038a0b3cc49196e12fa01fc03f27d504563b9875b26aa212c1d1811482c30c4409541598a0a139a056c1a30b7a5154428408d8a960f54411405586c60d7c0568161152a13445ed805517c213345ee83d509a62f9c39d84c707560cf41ac8bd906ca2c440b385b70c0e12ac0d181590c0621043d1883702ca1ddc27c8125024e15f45f284d716d202342d185a50dde11620acc36306be02b40b08a95098e2f7c30383ab02b1058602a80ad06be0d8c1b28b1106b22f6419e83ab039217c41058bdb0992130c2678bdd17be2f9c0b485cf0b9209cc3cf8bed17c61d6c3588c890d6e2fa403f8bd705ea15f41b4816084170eac19e836506be0d8c1ac8bd9015a01540e48b1102ce2f842db84ab041615f40b2879d0f3e4ac441b882110d209bc5f38273073e2f7c2608bdd07aa13e427e846b0d0e15e438a8be50dd62fb4332867e873f0d7c1b185cf0b9217445f68be316d21ac45d48be917ae0bd441c426f867a0d941b1835f162201545f085b706b202b41d58bd9041615f40b2879d106e07240b384c509962f7c5ee85cf0b860f545f68be509fa1bac3ab420b87560cf41b2835f06c602b402a81c90c0e2c4403f820b02b22f7a105c4c1098a2f745f3867b02d10726588816717c216dc25581c917ce1cec44f41c996222f842db84ab099e132c5ed8bdd07aa227c9c78d1a82cf2f842a5854d0a862f6c5f48be30992130c26884cf0d622f745ef8a9517ce2fb433581690f3e21a46244055815a0d941b1835f1622068c1ac8bd9067a01545f384cf09a6132c5ed8a9517ba059c2fe85510a8a2fa45f186b50c822f5c5df836904de0bc4915416786ca0d8c1af8b11015a01545f384cb17ba16ec2628bdf09a62a5430384ab03460cf41d581690f3e1e8c3ad81670c0605662e785c302b22fb20b3c36306be02b402a8be709a62a542678bdb09561ce41d38be9016619040238bbe80ab0d8c1ac835f17b20d94588805517ca04bc2d880ad09560cf41d581670b82170c2e38be317be2da426384c3152a2f6c13981650e3e1e7c03f875b178a02cc0228ace82cf0d8c1af835917b20d94588805517ca1cec056860709560eac0b38be903922da42d881a3130626143bb92630ff2151c2aa8be3159e04040678bc50b0e004a0b3c36306be059c5f6835917b20d94588805517ca16c439d80ad0c1a12ac0d1869b0d622f8c3bb92630ff215145ed842f09d6143a0b3c36306b20d7c5ec8365162201545f2836f0dbe171439288a124c61dda02ac73b015a18341b2836306be2c441ac8bd902ce2fa402a86d70e261bac5f6836f04162f742dd839f17c6138c28784490b9e2f7c261862728f511261b1835906be2f641b780ad06ca2c4419e87250b7612ac0d188a1114e498c23781690aa22a542688bda841712ac26684c1152a2f7c13985cf0415015638a80ad0c0e2d0c1b1835f00aa260c4c2844918b901561b1835f02ce2fa4056860713060d945888985076a0eac5ee85bb0e2a127c27185a10b4a01ec3988bed089e17b42a8855503922f6c5678b6902020154009444f86c60d641af8bd906de0d945888bdd0b761cec05684ab0346146c2278bdf0b9e4b6228dc36306be26144c18c5c893f0d8c1af8be9015a181c1d58be3157e0e7e2a3873b015a12ac1b2836306be2c440d1835917b20dbc36241678e761a6c0b3871485fb07b43254167815a183434d84ab06ca0d8c1af8b110346260c1ac8bd9130a1b5c37586ef0c462fb49bb863906de) (q (ReplayFast.packedGroup 6 0xf9c5078a4312be28b42a283fd163e2c1a2f5c90912460fbc5008919160e151458f45cf836a05345ae43ef8bd60fba1f3c1ab0c3e1bf435c86c10da61bfc1be81cf021215ac1e186810dae16f452d83e707df17bc2e585cf07de281a1f3c6b90c3e1bfc37e86c106fa1b4c0e781090ad60f0c3408a5b0b7a0d440d181ab0e6a03940da86d7037a0f7c1bd8b071142229c44887ad0e1e060c092833101ea0edc03f861d036606c492093ab08aa192c2358081042a015c46641bd92aa253c46789468357187c37e86b90d821b4c37f837d039e04242b583c30d0203940da8a4512c2296451785cd03421cdc4eb833101ea0edc19e835306ae266c4e689310b7a233c50884c90eda06ac4bf82f703722a040de8a3b07ce4f3c2874a818cb218fc52848cf8a8a0ff425788ce93af1cdc3408a2f0b2e05340bd812d1262284425585bd0a8a0ff4467cd450fed0f0e36086b90da6187c37f837d039e039437e81b50dae1d9c1e183b7066204940a689d7119e0f7c4cd89310c2629624ebc94b14420f7e4a6837b13ad0f0e1e1861d0c3e1ae436986ff0dfa1b041be81cf021215ac00581b306760cd412a83df16c223742eb8ab107ea1b3453bc50f10c5289632d865d149d0f7e360861f0dfe0df41e181b304aa0cd435c86d306761bf43b381cf021215ac2b783150dae16641ef81aa9217131c03148dd9556221ea2c86770cde29421f7ca25129e0fbc51743df801e0394369861d07da163c95c83df098e029c05e43df99fe12ac007809f04ba2c3c4438b3d15020f7c46e8677144a253c1f7c54507dd23764bf899b14ee2962443c94b144226942358a1287bf003c04f825d03662a0446e83df048a4f9c7fd43df8366408c81588871ffd0f0e30f86b90da61bfc37e86c106fa1d9c0e781090ad603940d981b50dae0f7c48583c30b3216740d5833119fe0edc1a9858f257209544c6800f013e2a0412e88dd1e452a064b2899d130229dc4d948dd91ba0204042894e91bb22cc46e846b14f5263605484c709a229ec4a38a1108d6268a42cc1b5036236221e1c61d0c3e1ae436986ff0dfa1b041be8767039e04242b580e5001606cc00781b5036226341fa83f9279e19145b18aa5085e0f0c06885d70b2e0cc41db8255018a027c5878a81150644bc7f8885921f926369e786b90c3e1bfc360837d0da6073c37e81090ad6002c287898d06a60d5c071498d8da6002c0da81b1057a2da2485c6d30c3a187c0da81b10836252c4c68a1f129a0d3c58186870c8a362448543dfa79e0f7a467c93712be184c48443df8826103c005861d07ea187c35c86d30dfe1bf4360837d039e04242b580e5036606d40d883df0a1e16740d5858f01a20cc41db82552572192c2628b0f150a233c8d69175222246c43ed90d2919f06d40d8841516650f7e35c86c10da6187c37f837d039e04242b5800b0c3a104c1fa86fd0dae139c5b1864b16522dac19d92b9162a015c7c783df143612ec46743df87aa0f7c51d837913512dae00581b503620edc31d8b69866205340714b63836a2d841db86830662165c0964b61801e187c0d486852752181c22c85a296bf152c2a28a30960706d45108a1f06f60e5445088a711221eb4581817f123a04945aec35706612cf62dc85bb125d242e4a58a2112e226f44c681a1129a0dec17b82690e51233e50a894b167a2882234c90b025e049c4ab43df896a0f5451888cf12a228d451d8545034e17345838b11114a11a443483de90d7287c4c6886b12392d4e39d873914992d461c6837f0dfd2d3e2e88448969b176c1c0815303352d2e0ed866f20010e9e1fe83a68d8b344c3624b43871e029a5a0ce7f1d9a12247634b3d8a960fba59cc16f0a22297407988f294d724c4488846b123d299639a808d8ba6023252fc5d50259217642e8a6b14be021c53246c59f963f3c7e188871f910dd636283748eb31d642aa8815a68e044a205c5310815185e40e8755102a1ec41148bba85cb0f340da82e1014a185c31142d585ca0b540954b35803a501a599cf471f3a3de47cc87db1ead1ba6374937696632ac42074b2f900e48ec6d94b2b978251ec26183c2965309dc1c2946a964f1b349e786bd0e5a0baa592c06d25e91afe24b81ad0d7d2b862108ae0962f046458b4b23814237040514b21802e4d8a58fc8a3107e148258ecb1b17d60d0462a4b1b869e0d2c1a28bd89633181461b4b1780120182588c5cb16212c5658a8b170b6a16dc5a74b17962a2d2c2de8c92962b16cc2dc85bb16a52c4e34d850e802300443fd4b118e6a4b5a186c35f06192c3e4e689bf127a11ac4ce4a8394ce06e449b899b131e11ae1bb846a94ff044453f8a82909b24dc62288ba811b12d42d9808c8e531cd49544693909a1a4a1bac3750e511b16362851e961b3e8c1148f5896171cd41b78b4d18591a763798718861b0c3434e82bc960f0dec392480f901e0e8a582c4590b262ac252dc17b0b26296a41bc6070c1a14fa3f6c47102590ac63f682b1106e0a62580c5d70bb6029a067c2e9019e042a57ec6cd0c3205e4326828504292bde2be83ec95e71af435d838325690ab631383ec81f70ab407d4aef80f20a5a21fc467243a10fa1a4c26b06912b9e26184d101412b96249845895c3189c207851708192086313882095bb046408345918b222af23cec1a30342374a211c4230f3a) (ReplayFast.packedGroup 6 0x1a3c51880cb02ae03d43bc8990847b0b244aa815107061be451e81290b8e1bb452185af0dae16dc52086d3039e276c52e8373120217ac4e1834b05de08f22f5c00f036a0d4c06488468b6f0b244aa815107061be451e81290b8e1bb452185af0dae17ac4ed8a5d06e60bd448085ef047a0d2c1a889c30192248a11ec737034206cc386888f11361e94928818104be01fc11e85b68bdf1cdc0d081b306160c3c4e1897506961c34447889b0f4a49440c0826304d201fc4d5881f132117ae3768a430e6e0e0c0d081b3036a25641758305066a0954176830712ea270c4d5890106960ddc13192e50ea1162e0d981b512b21acc19a852194821a2c4e142c992aa05441c186f9147a04a43768a430b1617ac4ed86870a420b22094c1b5024a04a4198835712450b261b985c70b5e1b5c0bf87a70f5222443f3870d07360b222f5c15112aa162c4ed85210dda290c37c8383001e06d483e85eb138621641a986d3066229040ab868901ae28c22f5c1b520fa06cc83286ed1486002c14f868b14820f642b2863520ed162e37c8a3d0dda290c2d78383034218740d981b50dae256417586b3066a09541768a4113861aa44d5868b06960ddc2f790708a430dcc15f86f9147a1bb452185af070606840d886d70a420b042c585eb13860d2c2f782a50c66417a2f7c73703661c34851889b048a49444d5825f04a917ae42c86d3061629043ac89008b17171c52185af062a06d434385eb13860d4c198812502fe0a4c3d387d911222114904870d0b160d3c03a821e8bd71a1c5218737034218740d9829f06961aa438686d3111e226c3d292510306097c11d807f0b6f04ac12989aa8a431af436986cd036206cc829907110b22aca25dc5b713f90fae20785670bf50f7e08d810887870c2442c43a781e60c744f8436f881e15a42fd42718196055a099c06d0265093615082a30e5106ae065810882d306cc249825682a3054435c81ab0da61b0430e81b30c3e05a41d58359039e1c1408485d70ad62ac409684c50c96046455d41f783ea1daa0b4c6b906de06aa0a8c1b503621ae40d5830d0da61b04007861f0dae10440a887050bd211741ac837d0662073c09280e5021215ac0968271014e07dc58781a1129a0f7c51789b518320ddc043817f0f4a1eb40b4897f05ee0934140899b1506352444f424d85ee28bc4da808706ee06c446e85eb05463fc20b4c37d0256097c0d8816909fa266c46e83471ac617bc7f841f7801e029c30f837d039e0394095845d082206d40d8895712aa25844a7893d0b8224ec0fb8c1906f219dc499816909fa0a0c49b895b11660d1c0d38085049a0a847f842718366003c1f580a104ad07de4a789610956097c0d9800f0362029c49d83790cee1c94452875b10d207dc459808501623fc410cc1f9200107de143898d23ea256a0a8c1b503621ae40d5830d0d82002c0d9800f0dae1bcc10c836707560ebc1c280a703ee25144aa8961129e24f449d85cb0e4a19dc452886904e224cc1318b0b02a2357a138c6410dce256a0fbc6d3129a07dc95c803d0c8a190446e8271160e228c45288a7101a21a43d683a7134e280c51484bb0fe90e9e1d389ab1346151425781be874f148437389f684e325345228a2f136a28445288087074d07de4a681a1036a06c418681f713fa28bc4e6897f136a098c0438271185a1e945768125024e214c4984271836635343198d6283ef06840d981b503621cd458388a7113a1eb41e18271010e19dc2908ff12002403c4dc896d054607dc2f7c2a124bd09c64ce89650bea09c413489af05022602290c1b5010e19dc576831d201d0f0e4f689bf12e6269c1318c2c843306ac37981b503621ae418686d30d8206cc36b81cf01ca0f0c10c81a1129a14842f7873506f62c1c453889d0f5a060c03f825714d62c3c1b2812b04be17d423589ed185a25ca2fac9a1185a25922f7c9fd139a24c44bf836d067e0d9417b85eb05020eec2db45eb945e06840d98a5112a61e940c1807f010e095c4da4521843206ac35c86d30dae14844fe893106ca04ac13e82770b6f266c10b89b48a43253436086d3039e03941bd8b07114e1eb40c1807f259e29ac1f3c36506df1b3438d4219836a06c435c81ab061a1b4c005800f0dae25144aa89611212253c49e836f0b960d94392812b113a0864499827d04ee24dc10b893a8433097c39a836f185a069c10c88b3050e256a1e1c6c10d721b4c0e7810901ca06ac37981b503620c34005800f0dae057c0d183c307ce1cd42f585cb0a4217bc4a2836f0e4a22742db80e28bdf06cc36b837b160e049c45389ed0f5a11ac0c189a100fe095a2dbc0d10c8a18fc49e893312b609c461645218dae03942f585cb07861044005800f07be25141a1836f0e4a2284931858f02ca16ec2db894b254225421f3c1ab0de61b0435c86d3039e039436b83c3021215ac1f3896087df17d463d43e78de627f4093836d06861b0435c86d3039e039452285cd14b628842dd8c7a87870f0c522896113fa28bc50885cd06da049c1fe854502fe148441f87a887870fbc2f583c313d20f9c4a345eb92aa27c41f3c12707bd0f0e005800f0a8a0f0c4a2894f06de0ff458f8724878715141ef8b07024e228c4f6883f15d106ae35c86d30d82187c36b86ff0dfa0df40e780e5021215ac1e186810356173c52d83ef0bd6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29244e281a10b9a151c30482fb0d1621fc449846f124e16d40658a32837b12ac0d9800f0b8216bc0de836d0a8e150c1bb834315ce13443cc825711b21e9462289b086db06842d785c10e6e180c4208ad50f464ac41a186091382032c489835110ed0d0e2d78a3713920d2c0658877125906f64ae893d0a8e0d2c304868b26b501461c4861d0dae1bb45d98050826b16c42d6891c80a323dc007815d0c3e331c2558279014e06f426984cf00a2255c5138a0911a60ff40418f1a80a3003c053839300a225744a58947129e22cc39c85ad034e233a028c37700a21ce44fc88c3026a362a0dec393001e057430f8cc709560d0c26881bd0a8e29244ae89f9136228ac50e8a4d026a10ec33790e4837b2d4c007815d037a003c05380511296253c4ad88b3127610ec337808520590d0e5a9800f014e0e4c0ae8377037a01444a58947129e256c49d85ad087619bc71688ce80a3068402889ed142604d41b685ad28ed01460d083431342269409a805086ef151c2a28a0c868706841bb80870f0e34742bb8573205106f64ab8a27148e11244d641ab8c1a181c255861d0c3e1c0c5258a550bd6170439c85470d5206ac26084cb04f20fba0d5c95f0342187450f85ad15aa28e42878b2b04f228b43c589b282ff0544087838902121acc07282ff0c0e12ac033800f0c3e06c436b86eb0df206ac1a185c7037a05fc0af81550b4611640b484c50986131c1188b530b66257c4fd8a1f159a26622d9c15f162a002c2d985cd12a2252c4a383f3126d16ce0d18603015a1d7c22a884d0cba2d5a0dec5c70c1a181c255817b0982132c266827907262d4c1f785b312a222cc2da81a7037916ce0d085f50b6628d42f78a288beb28144d18a03119216d41bb8ad28b6706842d989a9134e17be2da88ce8b6706841bb8449144623342da80810f0d0fbe4af8a2d149e11244d9417f8b8e043c0848307095605fc4af8a39125e295450f81a10b9a16cc11e87391082272c958868c82ff171c0878109060e0fbc0bf85cd07262574484894b098a08f44ad893d0cae21220bfc61d021e042418380e50c0e12ac007861f02fe04942d18bb308b10e76261864682ff1874353800f036a06c40bf823d252205543bc890e82ff0fbc0bf81a1073a25744a8893d0c121a249ad45c78a8e150c51b43938b9a17244a7417f8e6e0fbc301884108de1d7c958889902fe2574304893c82ff05fc1c9836d0efa1c321f7c5b50b7228521a1c607001e0d0c2d180cb02a90d0e30686070c3a003c30f80d10d52143c2388b2b08b106ae0a886f90dd6043c08486b301ca0bfc03384d71802197c1a183ef0356242449781a10b9a24b439c84ab0a3e21c43fb85b911ee24721f7c547019624b21a1c0e519fe12ac2e383430bde1734093836d02fe1ea441f83ef0a3d17be0d184ab12ba257c39c85470b7a32e42e4894f09821314263825d1296256c459807f0cae4aba2e3c1a3128627e44fd85cd0e72151c2de8cb88b6f020468942ff82a20bfc27e458f848a3f3a13cc1b3001e095412b82790141162e3698565801606d40d885218ac61b5433d44fd8e5613e60fe86bc888f2ce452e88e285ff054417f86d3060a0c0c183872b025a002c30e92a70c990f7e49d80eb11d90bfe0a883890c3a06cc0da82eb02121cac359812d0ad2053e08e80f591d61932033c15100ce1cac07a83df025903d60a88067021e0e2408483070d66290407a814f07d60bfc95c43eb8c3a1934267844485ff0edc4d58955001e13f4141827d147e234404f899111ee020450b865b1e4107ee31a8e84829f12ac0d9800f04ae2ca412a827900fe2b9c4ba825f11a2281c17f814f0aa2011c31a81fa874f0e9c0d981b509f23fd21d3c1b3036a090c944433f801e148207ac58f00cd02ee0d983eb04a9019e4aa81510366003c07a89f100ce1cac39681cf13b61af419f80e9120215ac1898565025a02ec163828d074e270c0648155218218c485d40bb8366003c0da8447227e02ec12a89ab04923fd4290c0b7013d02ee0da81b3227e003c05d83eb013e26ac1248ff4888f255407489010366003c0da852104aa26ac0ed8243048a25d4223900e8a43003c0da80bb07d626ac04f824309f3091480743eb8176002c0d9800f04ae09dc5738062867f019c0a8872d039e276c4aa80f513e20db40d981b503620cfc82a906520f609144d5825510da09dc13c827b132225d44688a3f0452089c1788666867f03d44f8831d01ea27c40da81b100ce054439681cf0d7a276c14689c3061a290c1a287370c3e1c0c1f5895506da06840d9800f0dae0cfc16084f902aa248c82785bd048a26ac12a825f0e4113e60d081b503620d7415e812b01ae1a1c12f8a310b6a13e219fc56f208641a4837940b0b3e41b483584e100ea12049ce423d8c3a06d40d8835d26220af2033c95501ea27c41b681a10c3a0eb41de82ed0da6290411e890100ce270c181830914ba25d4290833f06820d144c88a4305021922290c1b304c609544d5433f8aaa1ce431e4067847a24043698a410e720ef41d6895501ea27c41b681b3067e0b24182897504aa26ac131806685931b4c35e423d8da604a618386bc81eb05443768a43059208f42c58a5d120203d4369830b0a4103d616481510dda290c11e858b14ba2404343895507061be451e8129001e06d40d888591386) (ReplayFast.packedGroup 6 0x243c497826b144a0d3c25c43518b8e26544cc82730cae0d4425c45c7836609ac512834d1f663dbc25c8245136516e6369800f0b66187c66381b109aa19144b9896312ee16de21d8b0c8b6733fc26884c70a8612dc578810b00ae1c9a2d8c1b111ae236c45788d31176195c58686130b023eaa0b2c6bd00ce01441c78cff0366003c30f86d70e06059426884c309922c142bb8573116e0d842d84573836208c42d9890f0ae6247a2d9c1b1046216cc2dac999145a15ce5628a250ae516ce0d88231036616cc03f8257183a0494309898f010a26022bbc1b11436284c50f8b090cb22b142b9cb0d09023eca0b2c61f0e06019c67f80510dae059426084c70ae601fc04e85770b6a27ac4d28217161116d60d882310b6216dc48792e70b6a24ba2dbc1b1046216cc4cc89fb144a1efc3bc45b3836208c459e83510b6a26544c485b30cae1efa2dac26b144a12e22d8c1b1046222fc4638217117515de028816519fe187c381857300fe06c426384c104621af4033838f09561b5c09281850ed615dc01e858f0b62236c4578613117516c636984ab167a00f4108812b067a16c42d98349255e24a22d9c9950e3e243a2d8cb3d144a1f1438f89948b1f21ac46545778362002c35e86d3036606d410a8b270c762d122b9cc1d0b3e09720b2c6bd0da6019c0288165099a150c578810b01ca151c4bc897512e225cc4b7890d0e76172459e81a3119d151e0d981b10506015c10a454399fe06c405c80b7257208c425b416599fe01441c7841b001e028c60e812500a2003c67f838f0836028c578810b02320592224c1b1121e2804562441b836609544368277096d059635e86d300ce01441c78cff095606d40d886d7083604ac12f876b04fa1b3431d82ff034e05442568b1b02ca112448744ad8362290c4cc82c5141d05962de81650f3e1e843ad88990e1e115404280ae88371b4c30e83b72572192a033c051071e003c26284cb09a6133c24f80a3183a0494578868305ae04ac0d484ad0d7a19040b5815b0dd6106c4ba88b712e225cc4b7890d12fa15140d38b3d00cd106e0d88231083512b600784d3098a0e3c24f80a30c0e1acc28d84ac8837002c265800f09a607d4028838f093e1a0c26280a3183a502c092861d099e0fd467f860d09561b5c17f83eb034e1b4c366812b0352143c0b5815b0dd62c5420d804716be21ac2a18991131e2664033890e8a87133c2628cff095606c456283491401106e30e861f1316106c48c8613141d12de0d8897512c625cc162896e895b134c00584cf00c24ae41f5449f836609ec12a446f81462bc2224c0510c3e06c438d8ac51402214c69683ef828a1c0a1c9c9950cae26621a2c7ef1e410bfe0d888d11176233446482c587fa2b120dec8af101e236a05dc9d3143627ac05d89bc82ff17f42ff80a882a3275451489ed137e02ee39d80a986d20c92033c5c9095901761628d5880a305fc369805105fe33fc033815103661cb4359805d017606f4054834506c309dc12a4345898e130c26084ab0016003c30f81b50dae06ac12e8cc70dc61bac37c834512b6252c4af89450cae41e418e904c868b0e4c1f78345134202040df43458b9a06840da8d130102268c4d289b30a8a0d141b043ef836a27dc2db89ae872717340d088cb1192236c4638545068a235c1b0c5b90e76195ca2a870e837f06cc1b040a9836609e40d581bf129e269c514873b04ce02a4466808106c3163c7e140a993aa269c1b881a1036202a41418a7b254a04ac2a2803d00ae0cf447e8ad705e631da0dfc279035612ac0d8836106ee134414192a5025600f402b833d0726021c4cf89a311da15140df878d15ad0e4e4a0893b12b6238c1b882670cde0694179926086ef0ddc49d808511650d860d9800f0c3e3f247e18fcf07fa12041228fcb1346132422c41bd85fe33fc028817f02a21cb4359805d0176002c0de83611acd0dde0438083117d0d86028817f05fe33fc0a886b300ba1cb405d861d184506f630e8313184606cc007861f0ed62b9c26184c904ae11640de837707260d840218a8b119a19bc46b436183663a5474d83611d390e4e0d989e710ba3f0a1bbc1b3036241bc82f81f91d4106f60d98257126622dc4bc897312ca19bc0418fce817706cc007861f098a132c26984cf04f2116405d83130c8206f453c8e951d363a74750836189022a820deca7f11cd02ee269800b0fc501760a8817f0d661cb402882ff19fe019c2238313007a02ec19f81bd00ba015c32083611276251c459895b06ee253c33783fd010a40921bbc2650956002c007861f0dae130412e894b198e1bac37c895f128a16e432b83450e1e225c3ad88690162092425b43618956003c30f81a10b9a03cc4cf89df13a2231439d85450102127c3b7875b104a212c1b089d5098209744e98cc70b721bac4f143618cde067a0dec33f007a12ac00581bd06da0d84079899f13be0ddc03189d1098e15144ea81bf0fc21b9a1bbc4d1098623144ea80810cde059a1b0c1b3001e187c4a0893b03b61dac26884c3099222cc4a7845906c10db600584d3099e018a0bfc05105fe05fc0a843438c3a191a0dec96b01e624ca0bfc72d02fd06ae007809f098e029a0bfc6bd039e0c141f5405185fe33fc255806702a2187c36b80e5021e04241c486b302fe13ac0288703035617ac39b81bd12ae)) (q (ReplayFast.packedGroup 6 0x279227ec185094d09fe0d381a51155042e024806700a206cc0da810b0316061417584fd04fd12361b2835084ff002c0248129025a12342b1856b00a215dc06e4275801e09fc13a80a2891b06cc028810b031606d4033818505030bac35e410b809204a4096805108a62bc408580ff0501106e52a880f1259042e024812908a60144578810b0d66150c24685ef025a106c285856c883701442298af1021606cc35980490252150c24685ef04ae1a1c096861d0ac21a9c9fc86ed083517be0da81b10c761a12246c45300ce06d40288af102161acc0248129025a002c30e81b10bde123433d45ef80a2114c578810b03661acc12b8049025218740d886870bde1a9c3768231083517be359812d0c3a12322a1c45300a22bc408586b3009204a4096861d166e014400580db06a205ac38d4453809204a45b3812c8503187408584530ad6053a094c06700a206cc30f81b50bb6179c14086fd07020d64198818905d61b02033c6d30252019a25bca79116e29f447340678da6019c18186bc80cf12dc369804900a2002c03392a7025912de369861d0c9a0b2618282c8891b158432342898c3a1932140c61f0bb6179c38240678bce1ae2024c0510016019c2f78049076a1b4c2a1871b0b6a4a3c1f540498512134c00584cf0bde018434184cb0c3a0fd430f800f098a116467f81b303624ae42fd8281058a12dc02483a31cde39ac7368e671cca39d41148467091917be144868309a61314033860700a206cc00785ef0bf61c6c1d582550146146c36045fb8512134c2628067073a01422f7c289098a134c0338051073a17bc144868300ce0144389812b0beb0e1c36045ef8da616e618783ea8a870ed41d6861f036a1bfc37e8153066103e60da81b101f10e7630f86ff070216e2144c0670c0e0144005861d036606d40d8839d0da60a242688543061a192c2a38283042a02dc169857701b50b1616288fc8a87019c028839d0512131c26886d30c3a187c37f86fd169a53342a145b98366003c30f86ff0dfa054c5a685b9014617ae1db82548513014467f80670512130426481b104621dac05688dd1f360da42e3c1b10b8d0a2603382890d81171e7af85bd84523eca2dcc1b5102116d630f857710a61c4c1ab86fe85131d9c14445b1861a036a2bbc61f028e05143824289873a1b4c0288387039e019c30386210366003c30f81b50aee116414480a3030a09541db92870dfe1c1438d869b258d0a262bb84d500a20e1c303819b00ce06cc1ce82570da6073c07f81b50016187c0d88645051204ac0d486ff061a0d9406d457780a20e1c67f86070aee0974371819a8aef002c028839d0da60e1c0e780ff0986018430e861f036606d403381b1030a4f3c3258215076e32021b0c1b306c10e7603386b886c3027412b4325933626543368980815b06cc1c5836080cf014403380ad0d660c9460e839d088915ce1808758873b187459481a30c3a003c1ce80a2864b02b4359806700a20e3c0d981b5064a0614175830508890b160d8890111f20b144744325864a01441a8836500ce02b4359838f15e20b5c095857304fa1112289c97b116e239c4b889770aaa144a2b9c32500a20d441b2838f15e2181c056851b028a1acc0d982570e361a1c20dc0e50377002c00781ba864b02b4359806719fe014430e81b3001e187c19288f707d6191c21983051652130c4728459014630741b1857707260f9e7b786351f310d8e007836286d3298c4c543638dd61bb40ad4325815a1acc033861d03471344323412f8c622b12056c60d001618740da81b10d7a02b4375830d09d60f9c09784d1099a0fd458980e2825f02b437586ed07ce13ac0da81b10d7a0c34033800b0dae15cc0978363083504be30f800f198e0c942d884c1123e233451489ed13aa289c4df81a304d61cec09780a8864b26544c3890f131222ec4c189930e7609cc1b481a3025e0c922d8c00f02b606c43bc8b0d0b6216042d9cfab04523d6a2d8ca1913e6291c32d87be8ae701441c7800f015a1bac37683e702b630740da81b10d7a0c3400581b308fa028c12a83b70837106c0714513834e1d8a1f3c0ad07ce1af20a8c8cd034e0542256c25d036a28a44ef89f7138e0a3460c441b8d361c6a1f7c36510a502b6028838f0c0e187c0da80ad06a230740e983ef16ba1c0a1f7c6070c42003c30f841b099a131c22c83ee8837181c31081b3001e214c1db80cb04aa4b1c24980a287df032c96343518c3e051c1f740ad836208c403380ad03ea18741a884c30c950e4e5128392874706cc0d88f6f1eba07e4739435180a2019c056835119fe0e8c268861f001e11642bb81b10b6a187c00784590aee06c420d8ac50cba11263188fb28837187c00784590aee1b5c45d8995131e15cc32b86f91f4610ec4c943a380ce07dc056435183ea18740b2c4c90c9502b630f800f02ca1be466386bd0da6019c028838f19fe1b5c05684c10992133420d80a3183a2bc409281a901ca097c67f84ab036208c422482ff03460e8c39b85bd06a226444c7898b0b92233a1a8c1b1158a0d4458643a3836208c42568a2c86a30e8c3cf87a10eb6226405788510906196451440ad89d633fc25581b10ece0d4450d8a17143e247450c8b090e7619642e08ac51f56144c05643518da6003c2d9861f198e13ac67f85b10b72097403f809d06a2) (q (ReplayFast.packedGroup 6 0x178430e86b10a56068c09643818c3e0d8c02485e10e0a0e04096805d09a6134430e842f03521b4c323442f8c3a134c26882830c95108e06080bf050608ca1c0c3630aee002c05c80490c3e1c141c08bc507df156406e4363817201242f0861f033630741c0870484ff06ec07040b9809202e42ad861d0aba191c02e827f016a02e4306868484ff017402480b90ab615742ba83428173017402485e1025a134426980b9016e09fa1a8c6b10c8d04a6007812b035212340ad40af9eba21f47bf405d86a201242f0805d0abe04b408080af0c3a003c32383eb098a1034056853f014604a21a8c0490bc201742af812d0202002c007861f036a06c43588351061a0d8c3a1819921aa2c8c1d5870509262a6442980e2873b230495789c686c706d40d8804900ba0404057855f0d620d44186800b0626018c369861d0c3e15dc071869b042206a4382859d1a66108c2874351952e01242f0861f0a9a435437f405d8092187c0da81b100ba0d441b1830d073a122a1a8c0af0016018402e81bb8c3a221459f405d96aa01741a883650e36012402e83ef0bc20d441df8559028a02bc0d981b10d0e1a6c11885ed06861314206853f01ca061412b81ba87df01741f7835180ba02bc024861d0c3e0d445aa842f0d5211dc245c6b10dfd11de1c085fc885f01242f08559025a0d44005861d0c3e02cc37e8703071e17f2059c55908ed017605780490bc2002c30e861f00ba21bc1ce842f0b0e156409680b30e0611de2718a990a1e11c41fa40b3801601740da81b110de02bc03080b30c3a11da217c05d10de02bc0058061016618740da81b1085e11de186864c885f012402e886f073a02bc005806101661874007861f0dfe1c0c3b586b10d4e0cdc54c841d898a132c22c439d836a1cfa1a6c61d036606c4133427f8c3a06cc0d8834304cf1b4c30041bd898a05fe096855d0c990546005811380c202ee30e8b3e8167002c0d981b503620c242fa82150c761a7c2c3405d801601741b180da80bb02bc005806100ce02ec02e928f0be90176005806104fe06c44bd896b12de239c45b890d0e720c0402284bd00ba08c44b1405d836606d41a6826b0166399c02e8e68817702bc30e8c78815f02bc00581130092040406d841d0c3e02ec4299439274102ee02480af0202044c20e85e10ab604b4267839d02da132403386d7024a06140a28b5304fe187c00784590366095c29e81bd14ea12b413380bb02a21d8c2aa88f311e205fc47a441d8226012405781010c3e003c0b685e10ab604b42648459001621bc0a38a992875099e1338273117d0e760898049015e04040b6800b083a0edc217839d0e3616d406d442f8d62012220ec0490d6201242f0855b025a133c0b6800f0216028c20dc8dd05f306c411881b31e46171c46a8f708227044c17c8363836a06c418680490d622a5a089c11305f3012405781010c3e003c0b685e10ab604b42648459001606d40d882f901460644085863b0b0e17f454c93fe85f30124057810102da178400581b50362066c60e83ab075a0e7415e88530d4a03720dec1bd136109d60d98fb303a718cc7b74113809217842ad812d015e044c080800b278a0d4406e8535085e143a089c687036208c4057818500920404072861f001e05b42f0855b025a132422c84cf00ce06cc35d825708ee044c0a381bd0ae623f447489030b6e23ea0dec1b1046228ac4cb8a4d0cde171a089c1250dae0d8c20d857303a502be02485e10ab604b426484cf095605b4033800f036a06c436b8113075e097c1db83bd03320674092807f014609d4056848b057a1a1c2f68837083a109c93b84fb16a61aec17c81470dd606f40e9841b015e31a43a842f9801e187c22c82f90b56114c4cb88e90a2622ea2d5ca1d11f6232c289c043292513ee00581b503621a7c186835101b9122e00580490bc2044c1d78199077a122c27d86b10aee2d1227dc0490ab610cc096448b801e01242f0855b025a044c0b683af033a028c05683ea88a71fbc1d142f98a2625ca0e9c905101e237a094c0490bc2187c0cb8af11592500a089c0490bc2156c096816d001e187c08580a3032e2bc456487050b3a109441b410b83660e2c12a4067809217840d9800f036a04145d4838712b2019c0b6855b025a134454f4067809204140da81b3070e0bac18280518d6a0a22024c049025204b4492805100ce04a4024812d0216114c1c781d30d7a2b1c2fd84fb0a1616ac085805108a60e3c0948049025a17bc0e986bd158e17f42fd84fb0a16158460e80e50a82187c38185a3087215cc03f8a41141a0be408987830f1220943ad848b06c202544d888d9097a011456c448b941a28ac46184af0b92122a17cc61d036a06c417c89c90c761a1432345fd801606d4198835706a6036a2d5c00b036a06c41f7888301b513ee028838f0216019c0948049025a17bc0e986bd158e03942a0800b0c3a06d40d8867b0d0e1a9c37585fd149228dc2d58a410b82136427d45fd860220543a845fb80a20e3c08580670252012409685ef03a61af456380e50a82002c30e81b5036224042fd85610cf623fc34386a70dd6240c2e084d90b5613ee28f84fb0fa220f22fdc38f0c3a0a242fa82110c8e1a8c09545f58c3a2cea0e9c38f0ad61acc0e945ef80a2042c2a681290bea06622b6c56301b9150e4ea899f0cee) (ReplayFast.packedGroup 6 0x85c07c89bf127a260c46085d104c212cc176ccef050f1a643d54217801e029c134825f001606cc08382ef13aa26dc42c83090cea017c033896a8347003c053826904be05540d182170426041c17742179372085c4c1421386ba03e2093c0bd01661a84007805d014e1d9c024812702aa18f4324840d0b6e084c32481b50362267c4d0828d133a0d7444282bc8427192420681b3034607945fa41df848a406a0d1c987042e273a093c00f00ba029c05980bd024a06cc194812705da1b4c14381a301f20c24083821305de25ac4ea867503be4002177c00f014e0e9c0df81b30c420b1c33a90008427003c02e80a7020e0b043b389811276269c4cf8213136223b42e88739044e1f3a160c1b3036a06c47f18fe504d224fc7e04287801e017405380bd036606c45da81270da602f4059800f00ba029c3b3825f130224ec4d3899f042626c453383470ba21ce418787cf11d9097e1d382a504bd068e007805d014e1d9c4ce89bf127a26dc4c189c904d206841b985d104c21ce467787a5044e497a093c0bd01660494007805d014e1d9c0d9885903520a0c14381270346097c13482a5138e26fc4db8b4b12d109a60d981b10aea3fc212fc1b30a4e40ea0d1c9811276269c4cf899d12ca26bc0d083730ba20bbc1a389530f4a0602093c1b503623f941d38a67133902f605986a1001e0174053876700920ddc2f780bd074e16dc49d89a7081a0dcc32485df0c7a084c160812710b206a42ff828705de221c0d14127801e01740538377077a2ef205ec05d0bde0ddc059800f014e002c0da81b1024e0c5414681550bfe18ec1ae80f9057a0c2470f80bc824f01742f783770166003c0538767024e24ec4d389a106e60bc410982c103460bb417788590bfd084e3b3898104be09a413681a912ca26bc1098c2e85e301744d389a106ee1a8402481b30912121c178842f0c921034a5d42f180ba0ddc00780a70dda2ff446e42c193020d3c1a389b3278a17fa0d1c05d127617440d080490dae1ca44da85df0dda1be43588649136626b44d889a30e6e16bc25785510fe1049e02e85ef06ee02cc3508767009206cc0d886d704920dc409381a3129e24dc13082c11266076c1788dd722ae43f42418485044e4534394840d12c2177c32442c18ece017449b83770dae0a0c0d482ed0da60c3c184895d11c617fc39c81a50aaa0d1c92f9353113a4ac439189610dda18244af41a3849201742f783770166003c05387670c3a021c4c782c1068206a436984450426068c061434184920ddc0d981b503620a0c31d89730bfe076c0dc90fc8583017430e81b3185e0a1c0d486d3042619344b9805903b6041c47e80e920dd049e16089428167003c02e80a70092002c30e81b5036217ec31e80b3024e0ddc2698c2f0c9204b42ac855d0abe193417ac2130cf50b0604389ec824f003c02e80a7036a3c5c2fd800f00ba029c3b3812705ea0d444c0893b134e267c2e8837303420d040d981b1063a3f547e98d4303020b04112938086a306cc18e82451fa90bd64d0867513d9049e0d983a8816717ec007805d014e1d9c0d980b306a20bd409383a99fbe400418e89a1072307944e742f5801e01740538767036a06c47f283a7130208a480641278722049c4c78217134d049e5a98127132a085c4d741278cde260449d89b1133e0d0413681a10ba20dcc17a828d07521f3c4ce87ad11da0604064812712210e464fb89a10cde27b21a8c00f00ba029c024861f036a06c436186b10dfe23743838fdf201e3fc481d831d0bf902ce2fd863d00ba012430e83770c9202cc1a886d30d620e44325828302550d4602485fb0c7a01741bb8649068502ce02485fb0c7a01741bb86490c3a187c059835f06a102ce02485fb0c7a01741bb86490016187430f83430aba1ac409686ff0e0a02cc1b288628c93156c268812c8c7b012430f85d515f517ee007805d014e012430e81b50bf618f446e83830d620cc41db8649177a191a324c00f014e06d40d883771e2e3c947898f210fb63c4231ec00f014e06cc5fe83772931188600780a7134e253c47e80e9037d184e2ae86ba8bff26744df8087127917f691782a50d261f522fdc00f00ba029c17c4133858e04ca2f7c94113aa021c4cf45b7836a16da2e7c12d0ab223ba2dbcc19074e269a1f7c55f07dd16ae20681b30aee16ac2da8415048a3fda2dac1b3048a3fe22d5ca0b0cde280a13fc06104fd15de0d982451cfd15d61228fe28ae706cc00782390492027c293c2452005144e49d89af117e26d44d189a51352174c39d84178a96105a27dc0750e0112b600d8d3c891b187c37e85cf0dfd122e260838088ef149c09643c9879211d2217c0490c3e1754538435186a21bfa1c0c12d0a4e129a1bbc377129e233404089a6843340ec80d8ff1159640ca094c943118e02044d040b98492269a033c2191d19017602e800b0092178405c836309a22ff430e835100ba02e40248129070210bc00585e106c61834268840d0b3a14fc080814700ce06d40d88a970b621aea217c61f001e002c2f08363099a11643a18a990202161a1c0c0b900ba01242f084c7025a0e043a184238a52129a1c0c0490bc2017405c84c70252167c2524363825a157c211412981720e0402e838f00922f141b185e1001610bc61782870466084c094442f870202e4578805d0092)))) (q (q (ReplayFast.packedGroup 6 0x45121fdc6cd279e1af41c4875c878f179416943398ac20ce2135c26b09710ef612782d515250ea6174810e874f008c31482b087330ebc1e3439580ea20b208ac1a502290dd630c858886db01b493e436b84ba16da1afc5cb06e90d7620f877286ab01cc20140418c0e01021a8c0730f390d3e03993b8869301d497a415186f605421a3cb190d010d161c3851a868301b49c5433180360f8a194c5d708850c9631293ec86170d6434e42f78d9a1894353835f27d90bd635e85df0d750bc603a922485df0f2c28042a7803608a43db87cd243e071c10f821d05ee098c15282a706d61fa2136c6311e45097e3188f4c842f20dc19b41c18d821aec41b85e10377157409640bd817a0182046c12711c623e447f8aeb120e023447d405b85e60c044f040498092016c2ae861d0ab618340b2d4a50c8d02ce038831d06aa481a02ec0610375016e02e81b3016601fc0e0805b02ca134c12b837682cb016c0e080b300fe0174096863d02461f041bb41238366097a02dc1c1016601fc10b805b0ece017402481b30dae059409685df04ae259449d89a7135e23744da8aad0962048c1ca41658382181c0b240b380b60124059826c84eb1874543426d842e1d9c02e8049001e09b40b285df0c7a09d4053828786fe09e213ac1b30362095c4c088dd1fe208a481b4165842e016c3b3805d0c3a04b40b2861d001e09d4573864a84eb187c00784590366095c4c089a7134a26bc32d82ef27261034213824084db085c02d876700ba002c30e81b3001e187c136812d09a60db426784cb01420fd422c8257048109b610b876700ba003c0d88607285a2604053824c84bf0dfc5a4424d9e2608a4790424192ca260422989a4842f003c02e82390382029c0e941c180b60124059c61d02da1774557405b8ece0174024800f0c3e1b5c0fa80b30472085c30385bf0bba17542ef863d014e0ec418a93f711ba07041bb82830186016c206825f0366090c8b09157229a08a4241898e83830e9c0d98269205a40dc8008d5f00ea08a4120823b043e266c3e3824d0381097e12481b30362097a0e9c23903a5085e02e80b3047204b40d581d3842e0be20a1c41502cd020611c81ab001e187c22c84c7098a256c46b8081042e3c8a059c0b30ece0124007861f050e050c1d88593025a074c20e89ae83a7003c30f83b11302074c4d38681134a196c13a41d38cf204b4007861f08fa1164264817882870174143893b0ece260402486d703a6181c2df85dd0bbe269c4da837b27ee26bc46e826d0962050a0e9c767050e260402e812d0356074c26884cd09a6131c4d289af134e103432d82ef85de0bc48e38487236d0bc6244848323b10bbe0d882ef1fdd074e0d589810362074c9ee84c9134e0ddc20682ef1fe23fac2408fe885df0bbc114902285df08a4667903683a72604005861d134a171c28e81b30fde074a143c0b300ba18740d9800f04ae09dc109825506fe18f40968ae7016e50740504233863a518a093c1a1034a238a07cc00b01ba038c1858858815f0e4c0da81b1015d02ce024861d01661ad407c8305024e08cc217812d0ab61932130c9bf0cee2672119c0f9076a1c6a093c0f901660c1402486b507d503e602480b30d6e03e400581b3036a049c1d783b712b2040c38d848d01b5049e059861f024e04ac1be871b0dfd05462e98182824f02cc02486b500ba003c30f83ab039e14ec081852b0a6a04b4119835906ca1c140aa85a302a2049a119c0b3075601240e7853b0a5604b429a81030d6a187c37e86ff0652168c1198151899a13240a84233816601240e7853b0a5604b408186b5001e187c093c45902da131c0a840f98092187c0da81b10c760c0c19a82bd0d6e0d7c37f40bd8366025c12b40b3809202cc0b681b3036a06c409380bd0c760954442873c817b012405980f9017a049c005816d0c3a0fd402e81b3001e187c06d80e30abe143c27186fb04661c0c382871b071a17aa119c1b3036a0dfc2f58330824f02f402480b301f217743b3805d024e00f42e784ab098e06ac17c82171302244445f89a50b760d2210bc1b30492091478a4127809202cc09385dd02da06f630e81bd02da1daa093c0bd001606cc0d88127089e4a3c10a412780ba003c05980f9017a002c024816d0c3a0fd430f81b503620ebc1db83bd0c7617d42ae86b10e361bfc19886fb14ed02f607c8049016605b402e800f024e02f41cc8213013e085c2fa92b90d620ebc1db871b0919085e02485dd02da18741da86d310a6191c37184c50949084e0d981b104ee27fc10a40bd824e06cc30f8211042602f412a42138092049c00580b302da06c40da861d0ece03e410b84c700c2131432386b10c1a084c01e83f500ba003c04f8119019609841fd82330a25098602485dd001e097414b853e8467131c007809f04660be212fc24321f908ce263800f013e0e9c2628325049215cc2da82c109220a941a289bc842f177409685590abe0bd20d1c0630466131c5604127809202cc2ee816d0c3a049c2ae8aae824f0124059816d051103e602480b30bba05b400581b50362130409685590abe19ec44280e08167017430f80b304f202f61d5871b16a102ce3b3805d0166049405e812701f2260449d89a7133e22fc1b985d1096609ac143818081f3049c05e80b3024a003c02e80a70ece09a412f81a30652) (q (ReplayFast.packedGroup 6 0x13942fa42c5809206cc812903d20663f3c800831f1949099e005861d00ca099c617864a84cf002c0328049001e187c0bd8da708ba16942ed84110bb218740d884b70c9a192c369823104ce09341b48e8484cf06cc1bb825307761b020bdc61f001e117422c858d09fe05ec005812d099a01840d88231081a06cc0da858709c6141416982c50212099c66583ab076e0ed412982eb042a0ddc52e84b71cf5099e00584cd00c206c4265861d036606d431d826711ed13fe00584ff0b0d1c6e266892502591c3e0078b008e1b214c1f743c5878a04b2381c049036a033437981b5036208c44c48f53036a1c061148f7e8dff08c44c443fd948a0ff450846fda5a609e205ec00b0c3a193405e82128807187420146fb934a26a41ea89a285f7130c17d46f9934e26ac1fe89a28de701240da88008d9f158c367856b0cf51bb620786eb9562480a1dcc00f0c3e0ee2373c0491b751b5631a91788d8727b451786db14591aa631a868c846f002c11b46a5870a09e21dcc4e9077213aa351c51108fa301234fc07504411a7629e810e8d330e0c398469786b21c6228ec4930a391a5612482451ff51a4e1228ab88d23134c05146738ce640ca347c09328511a36346831d0646460a346d0c7063e4382345c09500c10086010835c88ef14dc23b46898842189c0b246759b1e038a333c04917dd19761918437250231fa32dc07915c91966294812c8b2720742c9465795e20702161c0170585192600c8e5e8c7b006c7ad462180da2dea30dcdf706460c7c8624615863e04ca304cf55002e39aa2fec1f910e917ee20684110a7205ea10ec21d04523d522f7c325109e1c221f2d09309e6423214dc3e5261e200c14f920926ba0a6a2f5cd6b1aa1171e7b082291f6915f638986a882c309f40b0450da20e42bc89080ab20b5102e8a3857f22850d2e8719099230e02ac8e942fb8ac204b216ec2290f910b3e7198f9684973cc43348f34800b0d2c286861908163e8ca728f2100da00147bf85c70a1a185400d840b1f46092c73982dd1e721864a728f21006200147bf82fb03f23eac2be8f4b27b248343c8829f05360c54167847284971864a728f2105ba3ce430a864f18a23dbc23e82fb1f663eac125857d191a3d2a205c6150bd601d428685fb081517ae0028f7f0b8f0a747b742dd8c2a00147bf80e505ba17f47b7450d87ce0a740028f7e8737187445c4375803a0e6a002c34b0a1a39cc31e80051ede16bc15281f910ae0b1c31040058c1216bc1a582a5000a310c2f7874e800b186c79c850d1ce6182418a85af000a00a40178f211f3217ac18e83751f563d2c7d184a90ade185427985c68c370d2c2868e73005618f430d85af054a192415f81f103ea4832324c5af054a4d8431ec50d1ce6005c1a5461b8c1217be03a83751f4514362f7850d1edd17be1a586271f1a006c2f786490b5e2e6c4fa87df0c7914361a586271f1a006c2f786490c36193c596850d1f320afc034803926c119263248ddb1e7119267b786218bfa1852304c6090696006c30a46098c2a188430487df0fba1d3c31ec0690b5e186403880751e963e8c2be81751f55188630a86211ede00dc2fe4621800a18243ea87b1069617bc6ef88748c2b189c7c646098b5e48bc1a543758c3a186418a831d063e3d2c7db807b0dc6167c663870302b60d941ba847a8bdf0d2c15285ae88cb4dbc0f5440b85f63eac2fe80370696006c3a9881d10120f8c20986351f32102c62b847285f717f401b834b003617bc7da8d2909e618247d186150ea64ef4419880910e6119426f8e5725da21842e0854505f5185630480751f45182631a8f990c1217f401b834b003617bc7da861929ca05d45368f208c1317f401b834b003617bc7da80690ea620cc4048e291b663e622fec5fd1f561824310802d006600ec7398f210c2a3e6421680771f464ccc7a546218c1217bc7da85fd1f5613cc1a5801b0c6a3e64310860900d217bc7da85fd1f5613cc1a5801b08264dc4198462180d2103c288939a8c13187430d86090c421e6c73946218bde3ed42fe8fab09e63ce41a581f90c6a3e642078413039a0a7c15288551efd182679c86350a7a3e622fec6350bd517ee2f78fb509da13cc5ca8faa8bdf1a1c2d745eb9e720acc7cc45d19102119c96445cf806600ec78d40d380120cbc669859f01a6056a14bc07b052d171e26f882928a64c7207ec51901f916de15280028737187430d92ee869718a47ae42fb8b6e118462087f9256222441a586c907360bec387869686971a54348834b0e1d16de39b87390d2116be3128fb485bb0b7414c45a38e921d4c40b8593901250622c4c5e1020206622bac55f14bd15ce4b38965002515562e881808aa301dc05345279e8201dc78a4407890e092492742cf8ade31fa14cc3a5080e316c14c42ab81f604ac15582cf0531147624d812c8a3701d4228c57f08a21f343ee851392361072280c0711e8d123600b8e68890b123401b8484891b12347e1802d1cf512360198031091912e601b80331f9512ce3a181970bca1042258c30f183d114e0148452891b00a474a4485806200ac73f40038452000c5c74453800e1d3c3d88c3e888718cc8d5442fa69e4ada213c6332221107e22f8dae883b01d472740d1804e18bc06882b724f20fda201c64d29a2191a0efc40303be3fda201c2430492) (ReplayFast.packedGroup 6 0x1c0c18e817101061b9c4f980ed010e131c26289f70986187400584c107ea27ac0bd8129918e01240d98257134204a40ef819508ce161448b900482f7020c0768171032e0d140808adb04b905c60768703063a020c02481b5019a002c30e81b302f6135c1d083b9025a0ca426284c302d20fd44f589f713d226840ef83d513de138c4f8854504de30740b8866d13f909be381831d009206d4066808301da05ec1d0812d09860ee419481b30c3a002c1fa81691342077c26289f7098e231c038812904d2192c0fa82dd255d05ee0768083010a04b42af8569073d05c60768703063a01240da80cd183a065c1a289fd01ca0d7a076c703063a020c02481b5019a06cc2ee85d70bca300c4f889f308d2245412b89a101da1364099c0cb13dd03b60d986930ce5021e09684a10abe15a420740858092003c30f86070b4a331a041c087010a06d402480830d1a1c0c0d9831f04dd020e0768083124210442f08539026503b60428703063a03b40248083010a1c0c18f8fe121ce121c24140ed8092020c04287030366021c0768267063e05c47f040ed8092020c2d38087144e021438181b309d213ac0768fe1218605c61218257134d03b6024800b001e1b7c36e8a2f145a1adc5db846d051a26fa043c085063a1c0a041c0850e0606c40418231131e0c743bc40838c3e003c22e8085010601240da80870aea05ec20885d90d1a24d424188dd01da18fc35c40ed87fa19dc37c40878c3e003c22c8085009206cc0da84cb099210343468257010e06c411880851302120c244824c810f06c4118808509061224337824d132902160418049036a0334007861f036227b4076845908ba24d44d08171010e05ec04286fe810f01240da80cd010627b4076800f0c3e116422e8935134205c4208856f0e06002c2c685d90bb627f445a8945010e0b14072846a82f701242d283a1025902161118411001e187c22c81b1099a132404282fe82e306c42ba84cd0462231c4c48085810a0932076c93501da01242d385d9010614cc1b7800f036a03340058171128a27b40d989a1116a021c5e740ed801e01240da80cd001605c44a289ed010627cc0bd855f01da177c09689351342021c3588195087623dc4f5419583661a5481640ed809206d4066800f001605c44a281b304ae03b20bdc1b304ae01240da80cd09d6099c05cc9a1048a02e20b8c0830e4605c40bd84b3032a0e1c32b417b8106307408080ff0d8105c60b8810109d5020e02481b5019a002c0d9800f02f6020c3548721126a12e44f68945134222d439189f318da02e602481b5019a090c05c47238092176c2d344b982f612e2390cc1d0d8b042435b81068d53020c0bd816f0212041c29986b7126a03b425cc4830e0601240d9831d063e439c8618fe1048a121c4d344838e06012418e831f21e903b602481b5019a27b44d088b5010e02e67ef902d115a40f2041c17b009206d4066800b0366003c0768171010604ec4f68945017227cc2d38533124227c407589351342021c362435f86be273a05cc049036a03344f6800f02e2002c4a280b91342021c2b784b90d52273c0748483115a3f2a354c049036a03344f6800f02e2002c4a289a1010e13ac35b8473116a3474456902c897327b44d08087009206cc8028245207902e62b7800f009206d4066817100162514381861d036606c411c863b139e03a424180710172418c8398fd100660fb4119801b2111120e8248fbf090611cc82340b98e0601240da80cd0c3a06cc0d88071115a41ac25c905b04660fb400d9080810703b40b8817b01720eec354863b0ade13ac27485590e0601240d981b5063a0c7c8738fe121860b1c4ea89410876120c04189d30d1a23142668a688c7706cc0da863a8d5315bc3818049036606d418e831f21ce3f848618243134e11cc241868c87771c0c18e870300920c7c82840b981da05c40bd81b50776344c05c8533144e255c49a8087135914ce02487ea817306d46898703009206cc208868d04ae14cc24480b88a67012418f90a4877703b40bd8049036a14cc2d389210baa0eec34643df87be26aa1ddc0ed02e205ec3818049036606d418e831f21ce3f84861824309060eec4d3863b92b24902299c0ed02e205ec38181b3036a289c481895701d227744ac8473248226b4043831d1a3905c66a7874309d503b60bd81330e8606541c3838b09fe099c02481b5019a002c007813b13e2273c4d080ed048606fa099c267009216a438181b5019a002c00784ff13e6251409981710b0a160c84b8615205105c62998581206a05c484f4533a06205c484e4133809206d406685a913e6099c381853320a204cc7f045338a663f6c30a904a8a6715fc82481331fb113fe1338703009218740da831d063e0c9c8288fe107d2006c00b861b1d5a14cc3544267809216a438181b5019a06cc62989f3063a4e520bdc049001e187c22e817b0b4a369c2ec86c104ce0124007861f02f6369c22e85a50bb6042420885d90c0e15bc38181b3036a256435c92410c7e2374162836981820dda133c049001e187c0bd845d0b4a181c005826706d2018414180c089cb1c0c02481b322d243048a6915d20de0c7c3ba43bb94ba0b1c2238ade86d3099c024800f0c3e05ec6d3845d0b4a176c08484110bb2181c2b78703001606cc0d88757296e0ddc16288dd0c82))) (q (ReplayFast.packedGroup 6 0x4b2058c049001e1cc464b8b42810b021c0418049010a1b049a585e318120e3c0d584f8810b01240da80cd010e27c4005800f0172049c07f813b0a92020c04e89a1070e30244fe83790b96025446382650bca021403f9203156227a425e804501621dbc08a889d10e21c9428f84d70ae216944f940b9810a01240da80cd010e27c4041807f0016003c4a285cd017230244fe837b02a21eb4453920324ca1b4c0e781090ad61474284863304cd02e602481b5019a021c4f8800f001625142e68085010601fc1b383ab075a0e241c2818313421e943d688a7017105862b5864c817327f439a89f10b9a068402481b50362480c932866d13ee19049e7896d057a1c5c13189b9152230a2042c049036a033404389f101061c0c0728085058e273c05c812705ba03cc18386e70a12480c0e789f30ad60e1419689a10132091428c8fac824f06cc0da854d070e1ae436982ea81e7003c35280a6817301240da80cd0e06021416389cf0106003c30f80b901e611742d285db0d4a1c3a079c0e5036a01240668703010a0b1c4e780870106147490186d30ad6073c1c382dc8173039402480870106139c09384eb0b1a020c007861f02e1021607280870106003c30f80b901e602140b0817188b21c6c5914161810e02e404284e70092020c093c51d0ac6480a042c083010e01240da80f30016187c00781b10b4a021422e812d24061b4c36740f38c3e003c24d845d0bb6176437e870e817301240da80cd010e27c4041800b001e099c28484eb0b4e1c8c387894504f203cc1c289ce810f01240da80cd0172177c4fe85e10bba021c4d08279075e181c4f681270cd61a144fb4127809206d40668087134202e42ee85e104f20e144e785df13fa003c005894506f617544f986050c3e0ec42df808300fe1c0c0d9926518da229c16387ad02a102e602481b5019a021c4d080830c3a02e4096812709a6134405b81338426192a093c049036a033409389ed010e268464b89fd010601fc005800f164602844638191015a040424f896d0276010e4fb80430cd6059a093c0b9025a12ac02481b5019a021c4d08c9713fa1cd4041807f0016003c28e816d098e131426083610b4e27a446389f713d625144f981a704e616b41bd85d3024e23d499e8c890ede1e940c08469122a152c0994127834e154c0228603181e12fa05cc049036a033404389a1192e184c02481b5019a021c4d0838515f202e413c4087810e020c11c800f15f2029c08880b90756002c38640b98aba05b40d981b50a560bac1828288810f08e40418049036a033404388f50abe02e408885e10b1204b41c781708223003c05381ab0bba04b205cc049036a03341c84087809206d406689cf06e208e404181b1022206941798087020e2a9c0c892b513fa1cd4295812d024e05c42d381db13e625b42e285350d7631d4122823b24ca22a4928833d044e05844c44087809206d406689cf0e06002c007808701d20b1c4a2854d0bc202e43bb8171809206d406689fd0472020c0d981270b4e27cc63688b50cda27b426289f6824f003c30f865b0926133405140b98a9a020c30f826729ca0702043c3710e0606cc0d881e52086414c837823f010e06c40d9905305e6069438182a30bd5021e17981a50cc6089c2f54083809206d4066800b0366003c0438197024e1d0c0b8813b128a020c4e780e904ae26840df824904863132041c171009206d406681970c7626840d98083024e05b44f485dd0172002c30e800f0c3e122c22d83f513d6169427181df07aa27ba0b8c1270172020c3818049036a0c7407686350d1a124423b4127832e021c04181b3024e179412b819b02e20eea0cdc1b3010602e40938257092e300c2f28197010e01240da80cd05ba26840df824904861392093c1970172021c0418703009206d4066800b0c3a06cc00782d3024e066c19384d70772139c2b7832905f60fd41a2813b13e225144f582dd13d215242e684b506de41148338fc71ade090c1af80b286df065c38183d7009206cc1ff8fc9212a4cd4834435f8b7632e21a2c08705a6065c1dd826f0c7605c61ef870300920c740b842dd8016003c16e813a864f020c0cd80b9010a129a17fc6d10d7909be52e84471201066e04180490dd9065e043808305fe02e40cb85350109065e04185dd084604b205cc1b304ae021c04180b90336099c0cb826f05ff0f1c084426f8bba1964250419b810601246018509156e12820cbc0b90106223402481b5019a020c04380b9032e066c137850909fd09be005800f027609bc2ee85e505bb27c4075894484df128423b8b310d71066e04186e7009206d406683bb134227cc1218fcb1f7e16147e84197810602e40bdc5e3094902e604186e704ba11cc05c417182e203b2094c633090502e613381970106130c30e800b09820fd426284c70dce01240da80cd025205ec05c412981061b9c3818049036a033418e89f713e604a44f54197810e020c263800b0986018426286070c3a06cc0d8819b075a0ebc3004087926a021c0cb86f3009206d406681b31342090c12490c0832f021c3818049036a03340d98fe11faa0c7c4d082451fbd05ee0da80490c3a002c1fa861b01da1c0c26d831f064e05c47f0801b13462694019863514da0f5491a868c82e30c7c1218fe081db1c0c02481b32729021e02481b5019a) (q (ReplayFast.packedGroup 6 0x3a404f934b0d8103a626286d30086002c0da81b1031a04ca05cc00b00ca03a425b8001081e18740d9876b098a02e4326813504de3a6c31a8e94826b1b4c00581b503621794099c521025902e63b584c50002103c05e80b882631b04578826e81d300042078049036a131c06183af076e0ccc05cc4a700a3010c00785d70bca0572000c61d0bba00040bf82750003000430e85dd00a2157c09684c50172191c1879277007a13042628043036203a40b5871102530124093cc2b022302ec076c39316b102ee02481b3036a02ea074c4c1098a12ac18785470092002c0d981b50362038c186929b0b1e0e4c05dcfb71efe3c847b786151e7102e62ee855f025a010c024800f01961994271853f012f12442d0405180a2000430e800b0a2e177402180490366003c0da81b1012e04b426284c700c21d5c32386d3254a0ebc1db819d0666057405c84e3152902e630e86470da6002c0da81b10d9a19ea04bc0010bba002c306855d0ab203841b1830900c217d2022c9a311da011445f4051800218742ee86b50c8e13141c040018086012400581b3036a06c404b82390172256435b86b5017a049c0288305042a00f4000868b02224bf42a085590a4a0d1c33d8687011a21ec52b895d141a28dc5328a1c80a3014405cc5dd001602ec0d180bb012e08e400580b9010647dc34240b98bba187405c942f025902e605d80b9012e08e403f861d0016145c02180490926125441b81ab0316302435d84c7098212ac01e804304221b34095816b01d206bc1e183590b1e02bc1c9839c81d3131c26080430092002c0d9800f036a056c27182a901c604c43d783931efe092c7b782c7151102ee05c8097047201fc2ee8043009206d40d880bb0aba1ac40968111098a1304263818b0ed64a9447286cd076e0af438b83330f5e02bc4608b1d13960e4c4dc89cd13061b6c13540bb817602e61d686d30092357204ec0491811025e02480971346027405c80ed11da03a40998129075a1b4c6ae41338bba06f2094c049036606d40d892a5075e0edc1418333117e26840228a6f1d8503a60d981b50362256435a8a9d051102f60a8837d039d02e604b89a300fe010c092800b036606d401e80b90d160194476893b0aa602f44cf813306fa0c1417540bd86e603a40be8ad6817300f404b807f0bba010c092855f026a04b44d08133098a1304263899f135e269445f873b04e612fc0d387710eb6498c3a28163133a0324488409d8c6a02e204bc0b90c6a025c05c81b3013a03b405e84b70c623b3205ec1b3036209dc05e86d3042903b66588152813b04dc04b809d00924d2c2ee80430016003c0d8812900c2018c18a855f04ee0554096868102d6032406584c502920c9438b87af07261dfa05cc0490366187c0da80b901da04dc0c094e52276454418f8129017203b409b81810c3e539404b81b30276054c7638213096d06062b785dd08fa01240d981b50b4205c489d915128da45220b8c523065904de04e804302e24bf2076c0b90bba002c00789a3026e04ec4cf815311da0604196849506ba03b20c0c1b320d23b1c07480451276025445f41538bba01242af831324ee0eb46ce4137817201240d981b502a6157c09a832d134204dc89d415381721774005861d03661a2c0d5811110863da4076c5590092002c30e81b30c3e539429183c90b421bec4d6840b228102e6076803d017201fc2ee8043024a012400581291342268c09a88ed0d16154c088893b0aba26c41808699136a31cc36c87a882a301240da8180826b01fc2ee8043024a01240da855f025a044426284c1098e062c0a98145135e22fc19989ad122204d419e871e825317740218049001606cc00781b50362027404b806100c6157c1878277025a095426284c107560dfc0bc89eb02aa0af438b8149015e26e2076c0b9009206d409d8151098a125426381832696084c35d8313025212dc0764183809206d44d089a3133e22fc57980ed062601144764181875a0ed41994171809202744a441518bba04b42ae813b0172012435d934b15e6268209dc049036a1ad45e9813b06fa0ccc1da81ce81730c5405c86b517a604ee09981b3036a256435a81270bba04b42a080c5017a268c4d888ed117e0c0425e8045106904ce0da86b5024e1adc03f8043024a002c345806500c24bf43fe84c7066e26c447689b51276153c1808c7319061b22093c5dd0c3a157c08acb75025902e618a80b90bba010c02481150abe04b429f84c50982131c093899f13a2277c4e988c52696027439d86bb13ca4bf44a083130ba6138c01e841713b1049e09381b50265045605c81270bba06d408a812d098a131c0948133858e3de2094c00b00c21874099899e822b02e4093855d0ab2045405e899e822b045404b809511da03a449d4127809206d483b831f21290456005827e81db3b541638e9a8173125423b408792f225fc3358972810b09844e64043810a04a4021408580861c0c18e80ec8107003c2628690808702140438083001e010c05c86c10bce1cbc13c80a68173020c0798193024d010e02481b5019a02144f68087010601fc005800f016227f436086b901e60e1c09380ff027602e43478b29093e231c021896c817301240da80cd0106021405889fd010e27c44f685c900fe003c4d080a3116a0de493288a5104e067c4f484d10ace) (ReplayFast.packedGroup 6 0x38419b86bc812f012404e8043012e003c0ae85e7107502760218097001e057404e86b90d761784081812d060a03e204ec04300b6014400583ad075e063c0c5823d025a030407085610225025e021805b02d601240da833307060df435d405b8092002c06d805b025a023404e809f10150236021800f0ff5016e00580dd07de181402486b918360f82028c04900a2016c39885e70bb20232028c0510d76025c02d8051020602e435c85e1077d040e0e781050d7102e6024861d076a0c0c3568716812f016c04b80510086012430e800f02aa0d9438b80b9025a1ae41df86ad02060c0c29581ce8207184c35c40b980b6023402885d50d71025e02481b5117902360218049001e06d40ab815d06ca0cca02dc0510086003c081805b025a017435c85d502ba0df417a405d8086003c2ec838302b9016e02483ab0e2e142c2a0809700920eac38b83af00a2002c30e86ad0172016c060805c80b7025c02183ab00a2012438b81030d0e0ebc1b38001024a003c03f80a10aa203141c2838d007a100c046805b022e1e0c9a287a510fe1b1c515855512b902e62ad80b8822315441c2838d0d8102e605c86b8820f03040304103871e0e1c02886ba81f3156c1444097875a01440218097031e04b42b481210bea049a04bc04907561c5c0288097024204b407c8043001e032c0aa8157013f0df404f40f980920eac38b83af0086187400786ad019205540ab8335013f175435e4097875e0eb40d981b1042a025c0968569024d025e1d783ad00861874007860524ee025c35680cb02aa055c2ea837d021d025e021800f019205540ab83350baa043a04ac0010086003c30f81d080a31b3402840818002010c007818d014101460da81b1061a010c024800b001e1c5c1b2835902aa056c2ed83d90259000602880810016025c04a81b5036216c43b38001012e054c0fe8094800301440408095000211f402180490366131426080ed0efe3dbc09d81090d6a041a04bc097012a157430e80510016145c0008049013e035c615871d0a6a143a04fc0510102002c04b85dd012a157409684c50da606d40d881790cf5025e0288081012a0004021800f0c3e04240c48147012e331c0fe409780a2020400080430c22103c12e4051812a05b40288ab08103003c000809f0202010c040815702aa02542b585dd025a130426281030da601243b3830b01da07dc08c80f909c6025c0a740f980860494005800f0362038c07c809d0d0e0ebc1cc92a510b502060248c2b012a010c000809f0202003c09b815d0ad6177409684c1098a18740d981b1046203b408c80cb069a1ac432582770a6a04440d585a1010212ec08a866d22c104de04a856b013e177409684c50002187402481b3036a06c41ab8333075e192c08c844e80a3014409b835702a5027e20780950ad606cc0da81b1029e027c18680c902a604b426284c1046203b41f341538002010c0078152829f02542b580010086003c065814f025a054e0c485d702ad053e04a8049036213142608231029e03b434d8714829f06cc1f3413b82de061424e8f20826f00040218049036a0624028810f06fa0cca04fc0430016038c0b580490c3a027c38c86ae813f0254021800b01c605ac273840f0ad6000402481b3001e06d438b809f021e0b9c199805102ba04b41a385a1098a1d9c249816901da044408a914b0c62458208ac24504863c8a04fc0950086002c071816b00921c5c2b58001036206140c480ff028a04b436084c509824d2c11880ed0222027c0d98f6e8223002c30e83f70092268437d878e813f090c790409582760444000809508561814306804309fa0004088852b0211025608a8137013e00046178095020e0a240a5c3050be9045608886050c1a027c00080430016054c2af852900c2052c08a85f48297027c144413b8222027c000861d029d04de04f8342826b182c0ae4115860a13f40834111813e18740a985dd022902f61d783b70665027e0b68152813b01240da835306650006024800102da027405e80510dd50276000816d0d821af42f18ab08003027400086c1013e04d4187809d0002010c02481b3001e06d40d889590ffa02f417586b9042a01441d583870ad619040bc812d02aa0cfc38b84c10292044209ac09f0016049c09b80bd060e014409a4137813a04da093c61d02c1027604f80010bc6049c1c4809d0ad61af204ec09f0bc6027409383ad001604d6096890b24ed049e024873081d30c1c0e7409d813e00040d981b5061e02740a5856b050202e61c486bc813b02e404f830f00924d2c021800f0362183426284c124ee02741d7838f067e05540a4812681730124458409f800202e404f84c7026a04ec1c180e8827704d405e813780021b0209ac09f098e0004028812d16ce027c2638051025a02e400080e907120bfa074c1b3036a0bac07486bc813f02e404f80010092002c0d981b500c24ae41d783b712b20ccc028932c8173027c00082c8813f04dc04f80b9000204ec0b186d3026a073c1c281aa82c700040a9c049240504ee04f81b3036a02e4021861d027504de04f80bd036606d405c80430c3a04dc97e813b83160bac369864c826f000405c809f017a014402485a10a3a1b44901409f8002027c263861d01d2193209acc03078903a636086d10295027e05c800100921874007864d0c96))))) (q (q (q (ReplayFast.packedGroup 6 0x113c116806680b7016402880430016187400780810992016c1fb847100ca09c202dc1b300b6095c02c800100a2020426683770c1a17ec26481b1046209344c0898b117626542d5805d0286077a040c1b300b6095c02c80010086002c30e800f0c3e06c422c806502ba055c046844f019605241fc806783a60902032c051008e181c02485350b41016e02c80510c0e000402180490016187400781b109462fdc57380b104f2019426683ab02aa08c438c80c901961abc3d780af137627044e583f31305011e02c810f008e014426784c909a2003c5738607009206cc0d8805b089e19141d78dcc80b70004208800f0c3e11640d9825706ee025c02d8067088a1acc46e405b80020ddc02884ab00860494005800f0ae622dc4b9893312ea09942e482ec808f0164087805b00021044028800b0c3a06cc007861f03621a0c26984cb089e028422c83f524820ddc04b808112ca22fc37c89a3008e3a12040c001082206cc0ef819500ba29cc033857709021054501405d8b6a409202dc059021e0c1c02880010822181c02481b301e6095c173873111ba2f3c000861d06ee151c32540598202010c0c380ff00a2181c024932c80a3020402d8121025a01640288043001e017404e80dd02ad0276040805b024204b408f80be80bb020402d8121025a047c021816b017e02740218049001e06d402e85d925f5027602886c100b3016402d8001036606d41838935013a073c4ac83870182027a04ec05b02320206028805b01020c4c35c86bd071203a2040c00100a2016416b8081025a02fc04e8935013f0ddc02c81b10ece025612681d31301020602d861d0ad615a407a405180b6010c007855f025a17842ea815d02a2014429d927680a3002c028861d013e0fdc040804300b6157c09685e1001e17540ae815102ae0124046833b012a016429d8af30fc608b423a8128813f016c2af812d0baa1784021800f04e1020602d855f025a01642ea85e10086003c0ae808d01810146209804300b6157c09685e1001e17540ae815102ae032400085df00922524046833b0a220164028861d036214bc29d8af3019649dc24786af06ee10c431f88dd0431016602d80010086012400780590abe04b42f085d50aa225240ae405980b60004021809f0ad204b404080590081027e02d8043001e027c053856b025a06340ae85d9000203cc36040a7813e016c0008043036606d435e86b9060e0e2417584a9030a2fdc2ec812d023a027204fc06502a2016c0008043001e029c051818d0a8e049c0964065811a00041bf810b04f1016e00581b50362016c369809f00ca035c099406580ca016c322809f011a002c0d881b300b61b4c03281070429023602481b50179019602d81fd013e035c02d86d3017e002c05c8065013e023400080c3024630bc25b83770d9a3a3a061c76b0173027c046805b0da6000402481b3036a159c09680b90c7e035c36680bf04ae03841ab8333075e0e0c06188dd06ee40ea070c05b0da6027c42c886e81af0004021818d050e154205cc00b00be016c2b3812d013e000402181b3017206342a880b5125502e604f8049036a02e419983af177902e61db8bbc813f010c007809f02ba016c36980b9017e04b205cc58b00b5027e021809f028e002c02d85db0ada04b204fc05b0da602e404f805b01ae042436981cf01bb1764360409f8086016c06b80010222016c04f85d90b1604b204fc05b01ae000420881b304ae027a06bc5d50375027e1d7800106d2023402d8043036a027c808836b0b2a195204fc05b0da6010c04f859501731594096409f80020ebc1b3805100860494024800b001e027c81e9025205a0c7c361847f128a27f42aa87ad114e499204fc00100b60144024800b11ba190431f8065018212dc7488e851d0e12043614097800206c47f882691fd63fa424089a6811b016c3698001008606cc00781b503621a1c04b8563025a025454d80b90a1e023405f809f02ba15bc19b85d902121b044ac82eb070a029c1b580c106ee08dc162821511ba021431f82a5096e39f204fc1b50d0e012404f805b0da6025c2b1812d017e010c005808d01b605ac0008a9b012a13b40078315029a0ccc4a483af07060df405385e906d62a9c060851106ee137416094691065027e02d86d3012e158c0968687017e010c005808d01b605ac05c800115360254024800f036a06c404f80dd02ba252419980a7075e035a06ec05b012e158c09686870da602e4046809f017e000454d80950366003c0da81b1066e176408486c112b20bac1c280a701af0dac06082a506ee3fb205fc0b900022a6c05f8042811b035c42c808c81731644021409f80b6025c2b1812d0da6002c02180db02d6027c0008a9b017202fe0c4818f031a073c32b40b9937223c402889cb00b6158c09680430092003c0ae893d066e17644e18109139a03ac36d909e813f00040218049001e06d40a2814d0666252455e8383014e17fc0429032812f1a1c02d86d3001606d40d8867a80b70144005861d036a06c404b805b013e1a9c070867b06061af42ea81c8813f016c04b833706721ae202dc61d00b6193204ec001008602fca12855080b7010c02d8097028e0144000800b0c3a06d40d8809d050603042a8809f066e1a9c07083090cf5027e0da81090ffa1af204ec097001601840a585f50612) (q (ReplayFast.packedGroup 6 0x43c2041d4d707e218943668081103207d410281650256104c17b84ed0105010e85680bd02163d24859846700ea0f742798043216d04de12793a282670a9400b845282634bfc82640eba5fe3f7205ec0bd21a2042c85880eb1e91049e70490d881d743ac075863121b103ae97f90e8817b02f407541238056047a089c0751bc102f605e810b1e92015c09181270226006c79480390c62433487a8129863e047a093c0ef1e8d047e03a93d32842518a089c29d021502f605e80eba1a603bc31890ce817b042c0918f4901de006c36b805701d601d405e80bb0452047c962874f0e6610146c58d87015e437a05ec01b21b6432c08986310f6e1f7405e8c7121e1044e86d8d8d2099015e29a805681d73d2407586310225048e07781219c7a42b208fc0751bf9047600d831f023a0afc14787d50fb21ec490481c52566107208ec1f103e607d411c88752486107208bd2ff2195044e04a90ee822304b42128050821704147a041098a064974273852f0b4d041e0168866820b18cc7a641038c623aaa080c63121dd017641c842100b903fe62886a3173d03e615284f3247903d615a832481e701d441792ec81db0b8429e870b182a0b92075c09521b50006000831081d3000417740e780022cd2072c0010cf9014e000805281c3000409c40dd80024d0a06dc0010f09035e000879a81970004a0340c980024dda061c00125dd030600092828027000400940bf8002188a05ec0bb21dd02464408807012102ee11480a68173078c0f48856816f006c90681e126c102c615a87f30de21c72057c4670122201c40d888117461ccc91084f509ee12bc2e19258815b18d431990dc814308a412180a11649029e233801b0bde13b42e8930f0e0e0a7c38e40a1a4864e3204fc53502b10276000862507a2188c28286510dde1c2204bc63321a50256114807508ce006c30b941705350146028840e812301d4153408d806652c2043c6cd0c4e4dec043881907e214dc102808504b60bda043d39126f61774210862b196619342628654810b0b540958b8b03e5020e02286cd186a0734288829f02e647ea040c1ef02ee1b34312827b06b5019e276923480c30a94023405d80020f2c3668bef15fa10641d6830506120bd435d871d0dd21cc202dc01f041e31449f2850701222ff202cc6970e390116000804480af00041e882e901ce13ac36086230bb21bd42d3405182e21032024c0230635011e00b81f9058e215a022c62514a5010e3e18ea70d9a010c85985f320822064015868902ca42ac209801901de0abc85890a9008a081402381f3057e0b5417b84ed1b6a0f8c3ee8805052248e414f84dd0afa1444a3340478d9a07b435d82f5192e0c5c98290ae808b07bca16817680871a1c724403d827a116a007c075002a4d22005c02501c50006000800b008e02ea005c0430016014402284c9099a018c2658067009200040078719007a09dc13e8454807b0124000800f0e32014402284cb00ce06cc0d8822f04ae1152007c04503660eac129803c8003010c02880450992002c26680630002003c05180ad01410116022800f0002187c22c804300ce011c02881b308662a9426a80b70ece02ec12b89810fde2692022c00f0002187c22c8067008e0144005861d0362133c04283f50462020c4d289810fde02ea01ec00100a2132c2668067117e26bc021803d008e181c024819d0e620ddc46e81668087014430380010086012430e81b3001e011402e864b09a2132402b8257192e02840c5810b10da0edc38c80ed1f660e8c0434057801e000430f80510c3a011402e864b0992116426883eb00b2016c033804712ca028c545836b00ae237404086b10d660ddc0988e7a80bb011402c805104260174268806080bb019c4d7804700a2181c0008043024a0124007805d117e028c0ce873112760ddc46e820b1369011602c805b00ce014400081b3001e187c26784d30996021422c89a7014601141b580570c662d02042c05109a6000402181b3001e095c24f818b014102060238001001e11bc46e406783a6014400782390002028c05b86070162020c02c806680c3014430e84d30506191c36992b880b7014400093c280b3011c028860d24ee0c4c2dc4057808e01240d98e8d1d9a3c2c30a8ea0808f003c000861f00a2016c26584590086134c5fb80470016133c030861d07ea06cc0d8825700b2015c25b808104620902040c2490aed015e02c80010086014402d84d317ee003c30f84cb08b2133c20681b304ae0dac02b80470016018414292b9060a0c240a88543010a0a3455489ec80b30004021805100b6134c5fb805880b7011c02b805b00cf000402884cd09a2103430e81b30362192c32382830da6085405b825711ba1d9c024800b036a06c403380ed061a30ac06d406783664584032c635238d016e02b805a80bb014400583ad075e19fc95c405780a2181c0248731071e015a02dc0010366010c5fb8257083501660d9825705f1015e36280478002003c02c8051008e133405084cb01ca06cc0d8825706ee08c4126898f126e26045a78994808f0164023805b00a210cc000805109aa015c3b5405b801e000402881b30362134c050825704620ddc04a404780b20144303800100860124005861d0366003c30f81b1008e016c26784d309960fd405084590a6a16840ae808d0246) (ReplayFast.packedGroup 6 0x18cc0a991c723da42849028107106620246d9810482c700049ab804282a70d241148cf082a300040a880010c6600cc036924702d103262408bac80fb18cc0808ef0804318d4010800100fa058c5e18017005a0c6415980c902a601cc0b68bb1270e1edc3ee8171200e2e6c04e901c82e3005c2c985fd201a0a9404e903882db01cc7e385a31f99054e000802100fa058c5e180c9201601c408382a5013a40ba064c319002e00b4064807302a6168c6d440c980e203220b1c07d02c6397c03e8021003605b42988b9e82db0ab4809416380fa008400081631d0a3a1c03981d91d0e0c641598e831d1612142d14153856640647e3803715a101f603e815302c605b43198171006601ac3a492090286463a0b8c1f900d600cc3a387bb04861194a31416d80d600cc3a492090c66050c7814169828647620a9c06b0066054a03ec0010042049400a83d100fa004a0b1c001004204941e8807d01ad025604a94d28043008400b816302d23a2400d9017107236020b4c1630042005c000816d1d0e07ec00d801702d23a0a0b6c6350042058c000801b02da040441c901e82db4054929901282c718d4010816302da005ca4b8633107247020b6c01b0885058e31a816282d300540b44101954a04049c44169a77e0404409416582be482465f41638042005c00d800102c618cc0b2810482cf20e473a41658b02005c00d80150486050c11487cd09f6206c23e8c4708be059462893bf1dc905968cd8aa51de1058e00b857b02c620e4a4e41638036057631991a4820b46b47818839238d008631a802081932b4481540bf8eaa4e92010c0ad017e041478d800110721084010802d26663a1a010c0210e9a48e40648f1c82a318cc8164149907207643e98484820b02fc0008021251a00cc3a692390c6603247d2410189da107a064d385168d02fe00080bf1f1600847c48f871e3200cc9d340bf817e000401080c91e3e3e846d58faa8193000423c802102023c74790846701922e72080c0330ea6207408091f9112a3eca080c0330e9e1f340a18fa281a718cc7d240c98066076412b8db9049a08c45e687b703ba070a05fc5cf00023e5c0108753103a3e548fc8f98804301cc0358f1c800318d40108101000248ca010c02100024c4a056c6331f590006056859f0d421b8c115800109320084045c63526990006010808b0002167c35086e30456194c1e78e31017d0006000808b1e8a18d40a4408b804202b4371859f0d4208ac78f86a10b3e11f403d801b00da022a056c001020900860108b648117090c0199463064205a2010c6350116008435084992519022e0a880210ca6539405640218c6a054404580d302921a84371807b02ba005c06484970fda00840a540c98116034c0a8814902ba005c03d80c882bb058c0ae83c107d218cc79d4163958a34f478d415d8dc6058c350414982923d1a069c08b0ca6059c35086e30b3e01ec069815d1ef2125c3f68021091a3cbc78b8f810e020db2069c6e30d4201ec0698f7902c7125c3f681ad1795022e04580978dc61a84260847a8117054404b816302ca054400d808b0c66413a0b1c16502c6194c350859f00f649ac0aec32f02ba178c382415da60e0cbc9ac815c82c705447a2815100363c44036816282cb1d040a8816500360f3c0b386e308be035c0b683c1006601b49d884130e1505b67368f1b00da2b0c161416980da00cc121876882cf0544082416580f60412069c3cf01a6004a0b1c03304861d3c3e68633164a43ba0b0d10d015641620acc62701b5054e3a787cd063a492a0a8c00116c9053e27684d90ce9000631a8000829b3bfca268efc829718cc73a408384520b0a000c0010106051c0a4c6270d7e4e420a3c01b0e81020e00084570296020c01680330801020e041800108ae01c43a78653079e199c0a4814d26fa18cc0a3903b170e403a0a3c147170e3e020a6c0710e9e1f340ec814c82930f3c32986670e9e34144198457159e05220a5c00108ae20e40a580330781052e041800108ae01c43a787cd1a0a202441981d9029605360ef821d0c6646b20a5c3cf0ca6199c22b8db302933c940a3c7cd04862c940a2c5af01b5050e1218b2481930f3c06b8e6c8003032400d81251f0e0004329937d166504f6152810682632e840e3410b8c66466a081d17d045204c2064c633079e194c3338083021603245628145028604f4081916c828b042c56281251666173c9904143879e194c33388e126fa0b0c09e839b1db904f603c91cd02ea1ee43a981e3243d04c669e9008821704942804103a6624662041c633010504062cc84728107020c8e084572066036c31391ab23ca08a425640838b3211cc7cd4043810604c4021810b1e922084047810102063aa2080c075002e0404114813d208e18c4827413da70e04ee3db87cd03864acc1a441218d6a1d2a080c10121b5020e04181208263010c0858f4902460ba409081310276023c081413b80ea0ecc080413180ea436c1d9808f1d51048e43c82e9089a1a742f29434822f0c7c00b8122817b00ac9a440839042010e0218f44810302043668625040a15f4042404384be010c05e810b01063d22075c12b0e260ae438e4083853a020c86390db045201d400d874b057e4b8c05d90de8107006c2f98131022e020c03a80eb00624f5409cc4671e95045e08b92f325fe))) (q (ReplayFast.packedGroup 6 0x3dd20c3c06102f1060e3278f6682ff3c8c0188f3a82fb03bc7d64179803e010a030c83902f201840aec64f22790186030815d003e05e409280ef10ca14320aec06102f205fa030c17d02ba006c09282df063a01840c0c1e903ce49220aec17902ba05f60c0817d02f23dac092812282fb049416f817d015605e409280ef20d60d2c00d8d74830305e4327914082ff007c887417d82f203bc8ea864f288505e6929864f02e703bc7d686331ed905c600c8e6282db4f9c7b74169899a11ea0b1c59d0c864eea0a9d1a51dca02bc8d9414d896249da0a4c0191cdd051e18f931b28c61f7448d414389224f0a09ec31d294d04ee18f94a6826339047c4411981aa3dda088d11100323af205cc0b91ecd042e085801b00323ac2085d103002e3b4a082c6491e310406789801b1e31039e0738e7d00363a0a073c01700323f9a06ac0191cd102fe7618019227102e600c8abf1ccd02de31783ec816b07546e381d681630adc3b240af805604a202dc31f080d007e1e6801f00b6004a053c229027502965518608813f138c10b4007836e001a04ac629276d0246036928480ff01c41194065847248a4217405d80624a62026d39f1d31011e0238e8100623a5a023c02900563f1201dc01d0185008600d8064800f00ec0108001000e502c9dd86f70ab2039c2f6804700fe18d41e8859d27760244a05855900ba17b40738e6d002e00b403a815300ea0132048c0c301aa039203fc0010042001c01d940b0dee4eec2ac80e70bee17b4023805d024a18d426b86d722da46046f18de5015e45f2023c05d0daa017431a8eeb23760a94023405d8a5a0442023c0470be1013609e9092800f008401d807701d2001a025c07701d1001e0a3805d02961d0400080d3000e01d42d982c2800f07e4016803b004201fc03a82c3000e1d4c31a8633044a1d847cd83cd246a030c9ea84ef09e2003c23083d50af2013402581a51a624cf2045cdb31f05020e279930e80cb04140e3405d8c6a00ec010807701c24a32028c0770b2e06340ab403b80ba00ec03282ad004200ec02e8065003618d43048f87085a0142032c01500ca2b84045406580363e2a02ec63500ba019418c803b0c66058a032c6350002010c01d805d289601cc04180910c6601940168efe80cb01cc3a787cd00c902463198eff005a2b448f2408390723e5a02ec63500b901968c6921923c9017603280ef00ca020c000804300ba01cc01d80911dc200b404a9171046609148d5409580e62b448d44091807600040218091005a01cc3a993a528c1024677e80bf02990196041800100860174032810b00e602548bf86331de200b40304083807602440418b9f0a62110a041c08301230004021805d007602940488c51173e11f4298831d0b662f442338faa81230004021807300764d340488ac51bd21f343aa874f0b2600dc847809f2391029602e928d173e14c4000804300e600ec7be80a70b6602949d28faa814f00ec2d99320814b1ee43aa945080cb00ec9a6405d800200ec2bd863301de475201dc001008600ec02e80650c6a00545708017020239b2032c6350002010c02e803b003618249298f8680bb00ec00d80010c6a0172030c31d0e9e08cc3ee92ca807718d4030803b000201940214091970e0a9405c407d89da183a032d3310c66471c9298bb91e0600b4682406180760004021933128b9017e1528130807749ac01d863500360004021805d00be2084929860880bf005c03e809080bb3e54022c8211f1100ee00080430042011402e858100ca00ec016803700be0184929909080bf017c076820080cb01c45688633235a208403240458002010c010805d0c6a029401680370162029c02292531e72449c75140a78c6a135c8478dbd0452029c1f240b1805a017c0768eef224e3bbc05d8ef2814b01c456886331f65017602e802d006e426ca4e805f803a046416d82ab042202d402f406180e20294030939108fa0bc4220802d006e207474f8ea10eaa5132030c07100c200dc3198ad12359018684180611d3102960388633238e3bc4030c02d15a101760388ad128b901160588044804318d4010801700ba18cc052405d828e008631a80b7028600845e1805d00ea052441c874f0f6e36a4114938d0801017641c800103b23a1c3e9805d1f96018481741438c6a02dc0a1802082c70ab48e0414380da00cc1f4874f0f9a050c31991c70fa6516a0a9c2c7270e07e42ab40b7816e0f020a8c02d1d1104163db804f900e48eca38833109ba137c2e085ad0a8a12d402740b7800200840a880d2811b090c0368033011a34f4a3187bd020a02da0a8c24300da00cc0468d3d28c61ef41148105016e3e32082c1b9051a07aa081c0e118a210b458b8e2526e900860108017028e18cc31a80a59cea20e47cd40918036020e31986352335008631a80a502a200848079009201a01d4122822906921f343e387b1271a3a0441c92e9200d00860a880a5004245fc041831925a9020ea5a81430f9a01bc9748f768043008436b810300de041404888390c66463c0418ed8812318cc6f78df3231e45d48c984f3012104160ec805d0c66463c05d9174814b05440528075000200840218cd3053e18cc81b822902a6079c99040a58c6a0084000804319a60a7c37b80a50486054ca3040a58002010c19780a500de334c14f81630486) (q (ReplayFast.packedGroup 6 0x37e12f8f4681b307347cf40d79bfe0326017874e818b0f4c0c591050d1a42b488f81610b0621e411c84370f9a1f2c91d8ab51876447404fc4ed03a9011614e800d013e028c02288211eed01160218cdb0089028e06e8079093250fc00e840d0f2604dc0628aff0146178412885f30331027e006809f0192010c02083230b060b7c6ff8795103648ec0a08c59187605bc28884ed0752035c0e7834f08be3e1c5e0862b1665035e79a85191f290326006809f008620ac6ff881b1f763ea40648f9e813f4dfc00a8025013e186c7a2807101ae37fc7bb40d78b061e5491d874f028231640b780f10a220ea4798409fa33e18c48d94011a216336c894400d853a0034008809f017b05cc7d0409fa04e0042031ce0722f5004600682ce801f062c88b400d80ee003407080c100c6027c0088f851e5e3dec2bf800f005639a2033d0551d62441c0d980bc8023003404f806300ee03a407080a50022038c03392f329ae4b4403b80e901c2029406080d7023a04dc21483f1053e0534095816b01be13b491a87550fbe144a06bcfa70b420fc40ea80d901ad019e9798e791f523ef479e8075005607543a9806681c701dc07080e9014a00447b180af836602bc0948e6500563caa057d05b03563ada008c07701d200440578f9329ae01dc074831f1f1201d41ca813708520fc4276814d025605ac06f829f05261f7473593871e6102be887911320ae02bc759409fa04e0032031c5f3001901060e48f78801b00347c0800d0c623de2006c09f0ade010403194d700ee080c0068f9b07e22cb409582bf02d604ba04fc07729ae04d40c6804100c6080c00e800d0e62070415f82d502d6056c18a8353052a038c3ee84ed24763e6c6128f3a80c706141748adc80830034031856f00ee03a405280410236535c3988f9b0316535c2b78077026e0fc404f812b02d604bc79d851909c220cc3ef8c7d051a0392097cf3b0a3206e491b816f26f1046e03b8185180e0ba41d48a930a2205ac270815510660c541a983590fbe1c7407280fd8316446a072d22f1f71035ea6b8077026e1c74095835906ca056a031c0770306535c09a818d001a1cc40e08f9b00ee535c09a818303160afc0b7807701d2029409b82d502d6056c18a833506b20a5438e87d70ef6018c2de92de80c7062c54282a5005e03f4851401182a64212006c06300ee046c06b820306ea535c0ab80e507e22cb40dd812b1a6605ac1fd800d066a00442d0406380ee046c101801d29ae055c07281db01d204d40c6873103820afc16a816b02b60c541a980e309da0a543ee87d92412201c00e820917fe08e4049806308260cc434f8f888237055c08d80410b41046e0ab80e503b604bc03b80e9014a0fc408d83bc825f01dca6b813703de07d40f982bf18be03a4095816b02b60c541a98359052a1c743ea87b10c6205a409788748083175c0204169a32e467c83f81171db9055e07281db00ee03a41e780d7014a055ca6b85950e6201dc074856f013e18c47ce82a518fa20cc26f84f31f0d027e0ea809f279d055e0ed94d700ee03a41e780d7014a04dc1f8812b023705ac0ad831506a60d6438e8631023504be1528f9c82372b1402f8f9c81cb03940c28077026e4ebc547812b02d6055c1d4853b0b4103960ed83cf01ca15bc0c283cf00ee035c0da937f002a04dc9d78a8f025605ac0aa8315023633240f8851103ea138441487b1025e070a08dc18500ee03a415f92370a22184408d851d025a05a45bc8bf715ce134c30c82fc83b7062c7ab41d5a9ae04dc1f882f7025501963a4920900c9074e8c29097291a3bda0e8c515103637fa0e7c3551bfd060e0c28077030612a20e6c6311f7507263188f80837f14045618d72837b4c6c6fe415d80e205720ddc209086a1b44326416980f22fdc0b48458837300e428c8c328307055c1ab8182836b01e4303849b284d06ce03a8f58836300ac00741af8052529a0d6c74f0ea648d46ff90aa835700ac0a341a59fce02ac0918fc08347048c749419f805204f20cec1732241066e0169348817b15fc05e4197804a032a0cac3d10321064e0378f1281cb030c0c284a901ca0d5c199837d2435064603c8012831f14d443c818f05a20ea2067c535019e197a0c7c53509d5062e3188f5e83130ba466441878f9a019618f822100ca1d32026ce83006201320c1caf5066505e601494b082e703bc7ad817902e505f6319817c82f32084077817925fe3e2a0bcc0ef1f550576a1e82bf07650186030815d01ff007c03080ff026201d45cf8c510a2211f47a98007180a3e12098c0ef1ef903fe030864f1ec9018600f803b907200ec07f93cb007601847a480ff0262006c0bc83cd003a030c78e4179800e4cd47d4413181fe00ec0308f49000e469c1e6801d0262030c99a901481ff00ec3278f6a811b2cbc6ea403b9072007c0c4806101fe060c0c3807502f202341e68b9f18a2144423e8c0500763c9a046c243011a3d8c5d2946e811b006c046418981fe001c5b24187803e01d40c180ff030e03bc31e8fb1063e4c244328f36830f03bc00393128307007c07f818703063e4c03a83cd003a030c0c481031e61062618f861502024c220c1c0ff000e007c21340ff80c2193c0c18075031603fc36b816d00ea34446868f6f03121f0c6dc82a71ee5062e0778f6c8313007c7a840ff81fe) (ReplayFast.packedGroup 6 0x8a49b4400581de0014028805702e640a202bcf13007620840738063049a3c7403a80572631018e01d80e7049a3c640468f2480a30014028805581de3c7a028c00500a2056408083171fce3fcc2798b2f1bfe3f4c32785f30dc639f47e0845f048e00ac9de4051800a056418b80459e324bcc792400581de01b44108005007601140b98021033a3bdc02a802929b6474a022c821000a00ec02280511eb200a403680a51eaa4f542338f5c80a301b47598eb71d762afc23393d50be600c474940459042001401d804500da029473a8b211f4a029c7d94045808a0294036805116421edc3ee8c2100af0fc414f808080a339ac73780bb1ce50116036804525e604cc735404580da39dc59087cd0b8e0d02002c005008a03bc7ad4045800a193c18b804500da03bc0998e70808b03bc7d74005800a193c0368317008a194c03680a51ec2014402b86e300f6117c7aa84f302ea4ef490280290be63a4a02bc06d1d4e42ac01484f30359014618e813d104600a43e68b2f1d650116888811122663af42798029257d0016327806d008a04cc18b8fb901b601b459087cd04922c940024045862e39dc9798e6a80831f743e684630d3d00e600d80171db900be0348012801b0724006800b15de00e4021818b05be00bc15694dd007b006c70a402f801e00f41568045005e3ce40208de8808b006c79840418eaa164c798403d95de3cd201cc00b001a1674022402f84523ce2006c1cd001a062c0178039007a023c18f86311f1e3e9400d811e805f0734005800d001e00f418f81131e69003e0678195005d0036020800b087200bc0e6800d014a04a401c800e801b002c21c800c809714140ea40419c8600f60c5800b039a11249bf80150b6e35dc3188f4d0b3619447dc402f80ae033c06540118c623cea007c02f0c623a82006c1970211002e008800d0016115c007817323a5003e005800d08ae003c0088021033a4bfc7d0402182e64682008c0210016003414e804b00223dfc979803d1f690086007800b001a115c14e8061014a012c01091a322e6420c0208ee280970044005800d00964bfc22b829d1ef6115c979803d1f4d012e025800f0016003422b829d00c202940088021045201d4053874b057e0144769938720e90146007800b001a115c14e8061014a004401092e30e9e00f4773802b210d012e007800b001a115c7c4401180160084007800d08ae0a7400880612246442482e80a51d76010603a8cdb0056010c03193488043048c29e818880230044010846700ea003c005800d08ae0a7403080a525164f5427985f3007a3afc015906080430044006800b08ae0a74030800f079a3acc8818cdb0086030c2f9804520ae15bc0d840118016003422b8f58801f2084005c00b001a0b6409b8299059a03ec095400b80163e5c719800b8082004400780210086012c7ab80730b020c746ff93150f2a206c91d8511027e050426f815f02de13b41d4800b00a24664055908e80a350f48fc8a6080172b14331829f0015012e88a91b70fb605748dd81ff1dd50086008800f001a1b5c01e80210096019c7cc83f1026e06a4a6b812b00ea08a4022856f00a2365c8ce8edd054a005c98c406780ee446488e80e9221a119c07b80638ade0116a6b8077026e0fc409581a90089008609291151c1a382c8db91bb04520a94025919709e6008201ed4d7026e0fc40754011801e062c006803d00860b7c18e8dff039e018c6f080111df1018e00b80c880230574008403d80c600f2028c20917fe01dc0284063840601dca6b83f117fe08240d4812b00a300741ba816b037601440aa80931ace04b202ac01b002e3b7a01ec07729ae04dc1f881a90256390c03a80e902d602940aa815b030a15bc31880891e7500463188efa801f00440318011007a4dfc0078015001a194c1e791bf0452535ca2f8317026e0fc40958dc90bf201543ed805f21b20c54707404582d6056a01ed37f0022003c00a800d0ca618c4a6b83f1062e04dc095863923ca2dfc6b68229062a43ac02a8e0e80230114008800d00ce3de49bf8015007a06fc18e8f4680cf01c4033804500224dfc00a8079001a007409286531c6e3ddc18b8099005e261204ccd050e9e05d46fe919080e3019c9bf8015003a18c46ff80710e9e00bc73a406780220034318803d1e990116008800d03164dfc882910d002a01e4329803d215a0c7418b911d1c0205d201ec59f00f2194c01e4011804a4dfa006c00d002201140338099053a010c0388061024605cc0e9409f82e6475a04cc01100ce06740224067813e01160088045001a010c14e8fb11f2e3e847be81d11f590116008800d26fe007400a829d024e3e5c0388f7d01ae39c2008c29d008a00440068099014616a400d804300e20334033858325a2535c0918731015e4ccc5dc8d3f08261e5c400843f06a2050409f8c8506f61e0465a86e509de13c4445881b247636e46758c5908c219c458840af9ef602ac79a406780863e1405581231e79004604c80a3001a011414e804307a601840528011024602bc03340a38132027e00680a281330a7400680d9008a031406f80990d1a3e7c7bc8f9501f23e747cd809f0729037e06c800d008618c47d281cf1f01031600680c50089036614e8045001a031406c937f002a007406f832301c606fc7bc40e380e218c47c080d71ce9)))) (q (q (ReplayFast.packedGroup 6 0xe47be803700be13cc93d8f851ef2018408c8e69005a03ca02dc0390c6a016c7d780371f4e01d47de8f9d0afe0184a508e7680b700e431a803700b6512c7cb8fb100c2011402ec075063e060418f807527a60794a31405b806e034c279805d063e15fc9768ab510661f2c3ef805b083900e601b802300be18d401c916d22ee45bc8b8806100e615fc7698119033500e631a80390046017c7c38f891f1601e47a2806b1f1d00e602f8f91006e017c7c48f8b1f2600e478c4037806e01f6077844a806f00dc1d3926a808f011c0304079879a030a038c023056101460198150806f00dc0564045803239c201bc023089601c403b80730516013c1e6805f008a030c028863300f601e401b80ab27aa119c877407980f619a49da8ea080a30f3401180c301820a2c027844d0e1614f423e809b0826043c15f8c6b00a204e490a40458896008c038807700e60a2c02780790c52008c3198f3b00f627d414f80b5008a2d1203dc0191ce901e6011843900e61134385853d098618a40bd86b90d82191415f811527f501de02f874080e701a406040718c5218cc06d8fa480df24e4107823480d709142c0831d248a05940594067848a52ba032c62f004a075c93f922c80c700cc0168e8680bf2084225405d8c663eea01cc31f0afe2ad43e5803880b7079495b405587a605b2004c00902c501460b88f44809b18dc7b3400d80da0132002c00d0009013e21c80fe808b08340584041836e0012005c00b000900d65b28034807b01f419240398486107201ac0051ea100761148cf8800b0a74002818b000a007401e808f003a005c00286311ce9007600e826d00090076002863100da00d43db87cd1f6608a49614005803a3d5c00e80051ea5005655f8064800b193c00280ef003a00e400a819d008201147af404180823faa022cf590afe016a020c19308a1005603d80e91ebe014c00a80411fce091c02285f31f81011673e805d028d01060298015008200a409d404180a6005403d82492952188474982bf03e650ac1bf838b05c6031c0aa4039803a03bc01c8fed1fa620840d24039803a3d7c00e8005007200a441080a5027500e60778eb91cfa3af47538583049219740d14005803a00147b1401d803a3de400e8f1b0072010459682bf17fe08e43104041807200740288e6c807300740028f9e803b007478b8041003a03bc0028f7d007200a47c2806d00c21234a408f7a8083007432780411cd200a400d806d29b63dfa020c64f00da12347bb814326f61a243808120807701ac5cc401d803a015400e8041008a00ec78e8e5f022e17cc787404d80ea3c72022c005003a050c410804508ee519a020c01d000a3c9a00ec0ef000a013c01d801d009a01040b98ef700a300a400b806d00a10106002804f003a01340368041002e00a4028cb21030d0106002804f003a013418f803b00be006c02880410be652cc730405f8a36208476f405180763bea026c03b00da03bc04f8051104246ca00ec04f007603bc002804d017a0c7c41187cb11121b8491487c70f621f3491d824900da0764149924916420a8415182bf03e607c4a1581f506ce208400e801b243e018ca548225059633fc3f2851124be513c672404d800a013c01d806d01de027c026805180364bcc02f8e78809b0014026404f800a013c327806700363eec18f806d00a20afc0f9823928c600a473a40678c9e01b4033831f0c9e01b402882bf03e608e411087cd164220847724067a3663c2c9c88133081247ca028c31f00da0a543ee8b211ce9013e0a1864f009e006c0288063863e208c3e588890dc248a403681d905260a5409d82a105460afc01881f303e250ac3a594b706ce2bd41c5822505961f9492f81a1034e2a32028c0ef00da014478085f3213e06f48f34051803601b497985f300a2017e0148b2114da1edc3ee9235184213b414f83251f79014675280911e0d013e026831f10461f2c91487cd0c9e01b414a8b21245e0afc0f981f1074a096410388211dce1b34042404d90423e4a023c07b01c1007676f8ee900de15fc00e80a52691008661d814f18b100762f9804c800b00147a980051ef2001400e8021201a021c80392ff062e402a010c01d000a208418b864f021600847bf864f0216029c97f81791da5008603691871dae45bc01494da803b001478b801d087203bc00280471042008497f918a808f00740028821087201840858047005229b4419880901163dda023c43900730184734401d800a04c40028f1700da001400e806123123b5c0289186803b00142f981590c9e042c02387011eee01b400e94db0f9a0d048c7401d965e2c8476d4005803a00147ab401d800a3c6c00e80050072013c7ca8f8701763e62027c05700da3e741528ac5263100e6002806d1f36023c7368ac316421f341a0401d800a3c6c0028f57062e0074002815900722cb47cb8599052e036c6ab8c00807300e40368ac3009e017c7ce8029054a480202fceed052e3aa200ec317000a007202bc01b1f0d013e18e804f00be4722027c06d0fb648647798b210f990076036804f1bc20c747a3801d00a5013e036865302b200e4027802900ae29b4031919b239a437403d817480c701b459087cd04922c940998144809f10e436b8edd19c2337477984f31dde1f6c02782a680af00a400b813d170e4732028cb210492) (q (ReplayFast.packedGroup 5 0xca00ec069002203bc7ca801d157e39b401585a31f3100760048ae300d1002600480ef1ead0026034804100120a94077804b1f39002600480ef003a0c7c7cf401d80d206dc156802f01de2b140e387b30f6a482491493010435002603482ad005e002400e402f81de015a00ec04115de03bc017803300390026034800900822bbc0db831d0bda010a004c0ef1f3a0ab4034806b057e07c40f981f5047203bc02083d100ae07143d987b5241248a4651922f1e8e0c5418f80c300123e7a035c2ad036e03bc02b8ac525c501a6034806b01de4a32035c63500d301940778f6880cb18d40284027804e140c03280d10b0d004600880ef1e65019e0778f7880c70fa400b4061a66a005a005c31b0015017621c828b00c2399a02dc439051601849b9807527ce08a402e92e900b63b1202ec7b710be070c0e3866103ea0a9433c81771ee5016e40d9387087a4dac79640598092002a029c467021a4f8421f40518c623dc2022c2291edd00fe31287f3056a238402c403d80ba005a01dc6cb031d00060068000806f1414312809d2865005e9358017006e00ec3198f2301423eca01dc017006e112c01d801b01da18cc791817f00da2b447d9403b807a112a00bc0370896005c24c943f0a22103420980ef007618cc7d68c3509da13cc07a8fb8807718cc9c88f8e802f00dc01d844b002e00b4003817d0c663e940228fba8077112c01d849918a2052a01dc037089600fc01d404580ea520201fc633000e052c7d2947f1f7500f631981671f1d00ee0be844a8073040c79d40378c6600347af403380ea3e52017c0ef1f3100860118190801b01f400640138046014a006c3a700be004c2218013001a18cc8c686350c66008c8e080dd003e019c0288eff003201fc02990ea802701dc0068013003e18d47bc863507b63ccc01180dd00dd004e0098023006e0aec04a40138c66003400980d5006e008c06e9193201e465402984f3006600ec8664013801a00dc011805f0c6618d406e8629002600cc0168e8c80270f3c010807b00a6004c034874f0ea64f2441988091b6643ca010c0dd079e00e4010829f03ae088c01e802f282500f600c8e6c80730c7c8e7402185261f743ec9209249a0414017874e801b008c01c803f007200340108633231a0aec01b805f065646ac022805d23d500860068039072e088c15d863300423e042bf8075063e087c01e87cc804318cc01b8fba801b512c01c86350c660e5c11182bb0c5a00dc02f832b1f1205248f0927b00460c7c010800d00f23e52010c31f00463d249e486ab0f2a0082006c00d00c6504a010c2df00423d2201cc62900e2016c7c1863500b6) (ReplayFast.packedGroup 4 0x16dc61a800303963dca005c01d1eca003c0238e670022004c00d8009005200547b8813b0015005600d806d00521d2440b8f711ed601549b640139ea2008c00e800f002a3dac06e8f150026007c0108f64803f003c004801f0171008600f80199cce3d040cf8f708027004c7a84015803a3d94004800f002200747a880150032008403a8023079a01745ad93d507ba00a427985271ee64ca45dc831d05761e5c0a74019809e006402e80be80430154008401d874e3d440078011074e005400e80211ed601d40298f6e80433dac2c0857f00863dd49ab8cd31ee60a7c0228055010500761d38f51001e00540048011074e01347b880ed007e3cb40228f7306da13cc78a94e70ffe50fa00ac0051ed9004600480771ecd003e22588308017025c7ba4009800a0094005805f104220c2002c07d0012014414e80090c6200240028f808013003c14e8008801f03bc00791c7229a003400b80fd000e473c2db80372399003e07786331ed10026007800900cd003e007803a800b0194145800480130a2c0348009000b0124002400987a2002400e802101de00240348f1b15c603bc036801100620074034802715ee0a5c7c380151f3d009e0778e6d001201a40158abf004e3e1a015c0ef1e8e0c740d78f9a803b0024015801d01de02dc7c3402b81de))) (q (ReplayFast.packedGroup 2 0xb4121807f00da07e4590810705860184a3187bd044a395472880a903d5000e00e8f65000a002c00880130036003c0048f6d1e8202ac79680031e2a040c00c4003800a000c7b6400b800a0044009801d001e00247b68f6500163c54001c0031ed6016c7b74003a9ce5394a1f8457082618647b785111eea) (q (ReplayFast.packedGroup 1 0x18cc7d2803d1f7500060018001001e005c319800d0022002c79180350036002403180388013006c0048e748017001424c8fad089a0f6c79d4009802e) (ReplayFast.packedGroup 0 0x28059000618cc0068f5f0022000c00080070036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38812 : (runProg 6 (evenMask 217) (s38812,get4 s38812 0) p38812).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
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
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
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
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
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
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [15] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [63] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 54] [63] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6689 := (m.poolC false [54, 57] [15] 0 0 (by decide))
  have Z6691 := (m.poolC false [54, 57] [63] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 60] [15] 0 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6699 := (m.poolC false [54, 60] [63] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6707 := (m.poolC false [57, 60] [63] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h6 h9 h21 h50 h51 h57 h67 h70 h73 h74 h85 h110 h116 h118 h119 h121 h123
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u59 := (R u123 Z2999 123)
  have good : Claims4 f s38812 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3633,(R Z7103 u119 119),(R u1 Z3 1)⟩,⟨(R u116 Z1019 116),Z4556,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u51 Z1775 51),Z5462,(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u48 Z2469 48),(R Z6552 u118 118),(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z308,Z3864,Z7354,Z308⟩,⟨(R u96 Z1242 96),Z4764,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1989,Z5744,Z1989,Z1989⟩,⟨(R Z2866 u52 52),Z6737,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z545,Z4098,Z7500,Z545⟩,⟨(R u32 Z1432 32),Z5067,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2170,(R (R Z6041 u6 6) u70 70),Z2170,Z2170⟩,⟨(R Z3154 u121 121),Z6868,(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z748,Z4314,Z7702,Z748⟩,⟨(R u96 Z1601 96),Z5225,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2313,Z6300,Z2313,Z2313⟩,⟨Z3430,(R (R (R Z6988 u6 6) u70 70) u119 119),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3675,Z7138,(R u65 Z65 65)⟩,⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z4618,(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨(R u116 Z1847 116),Z5499,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u113 Z2520 113),Z6597,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R Z348 u67 67),Z3882,(R (R Z7388 u118 118) u119 119),(R Z348 u67 67)⟩,⟨Z1309,Z4877,Z1309,Z1309⟩,⟨Z2025,Z5814,Z2025,Z2025⟩,⟨Z2989,(R Z6775 u119 119),Z2989,Z2989⟩⟩,⟨⟨(R u74 Z606 74),Z4160,Z7539,(R u74 Z606 74)⟩,⟨Z1485,Z5104,Z1485,Z1485⟩,⟨(R Z2214 u59 59),(R (R Z6066 u6 6) u70 70),(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨Z3226,(R (R (R Z6896 u6 6) u70 70) u118 118),Z3226,Z3226⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4378,Z7741,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1637 32),Z5266,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R Z2342 u110 110),Z6352,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3456,(R (R Z7009 u6 6) u70 70),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z152,Z3725,Z7293,Z152⟩,⟨(R u21 Z1159 21),Z4682,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R (R Z1897 u33 33) u53 53),Z5558,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u116 Z2672 116),Z6652,(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨(R Z403 u70 70),Z3998,(R Z7419 u119 119),(R Z403 u70 70)⟩,⟨Z1362,Z4922,Z1362,Z1362⟩,⟨(R u112 Z2058 112),Z5865,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u123 (R (R Z3051 u115 115) u121 121) 123),Z6805,(R u123 (R (R Z3051 u115 115) u121 121) 123),(R u123 (R (R Z3051 u115 115) u121 121) 123)⟩⟩,⟨⟨(R Z644 u9 9),Z4206,Z7589,(R Z644 u9 9)⟩,⟨(R u32 Z1521 32),Z5144,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2242,Z6110,Z2242,Z2242⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z6933 u6 6) u70 70),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4442,(R Z7778 u119 119),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1654 96),Z5362,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2402 48),Z6408,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3512,Z7054,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3817,Z7317,(R Z189 u67 67)⟩,⟨(R u32 Z1203 32),Z4735,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1925,Z5671,Z1925,Z1925⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z6715 u6 6) u70 70),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z4052,Z7460,(R u74 (R Z509 u73 73) 74)⟩,⟨(R u123 Z1402 123),Z5001,(R u123 Z1402 123),(R u123 Z1402 123)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5995,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3127 u53 53) u57 57),Z6841,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R (R Z692 u6 6) u10 10),Z4250,(R (R Z7623 u118 118) u119 119),(R (R Z692 u6 6) u10 10)⟩,⟨(R u96 Z1559 96),Z5193,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2279 112),(R Z6154 u119 119),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3351,(R (R Z6956 u6 6) u70 70),Z3351,Z3351⟩⟩,⟨⟨(R u51 Z945 51),Z4502,(R Z7814 u119 119),(R u51 Z945 51)⟩,⟨(R (R Z1735 u33 33) u50 50),Z5436,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2434 112),Z6496,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3564,Z7081,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3641,Z7119,(R u65 Z20 65)⟩,⟨(R u116 Z1025 116),Z4570,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1796,Z5477,Z1796,Z1796⟩,⟨(R u112 Z2475 112),Z6568,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z321,Z3870,Z7361,Z321⟩,⟨Z1250,Z4770,Z1250,Z1250⟩,⟨Z1996,Z5749,Z1996,Z1996⟩,⟨Z2958,Z6741,Z2958,Z2958⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4122,(R Z7517 u118 118),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1450 96),Z5071,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u74 Z2177 74),(R (R Z6046 u6 6) u70 70),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3163,(R Z6878 u119 119),Z3163,Z3163⟩⟩,⟨⟨Z763,Z4326,(R Z7708 u119 119),Z763⟩,⟨(R u96 Z1605 96),Z5236,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2318,Z6314,Z2318,Z2318⟩,⟨Z3436,(R (R Z6993 u6 6) u70 70),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3697,Z7145,(R u1 Z89 1)⟩,⟨(R u21 Z1102 21),Z4634,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u116 Z1852 116),Z5504,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u116 (R u113 Z2552 113) 116),Z6604,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩⟩,⟨⟨Z353,Z3886,Z7400,Z353⟩,⟨(R Z1333 u10 10),Z4905,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R Z2029 u119 119),Z5830,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R Z2994 u121 121),Z6784,(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨Z622,Z4174,Z7545,Z622⟩,⟨Z1502,Z5111,Z1502,Z1502⟩,⟨Z2224,(R (R (R Z6081 u6 6) u70 70) u118 118),Z2224,Z2224⟩,⟨(R Z3236 u59 59),(R (R Z6917 u6 6) u70 70),(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4394,(R Z7749 u118 118),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1642 32),Z5283,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R Z2346 u110 110),Z6364,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3463,(R (R Z7015 u6 6) u70 70),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z161,Z3756,Z7299,Z161⟩,⟨(R u21 Z1164 21),Z4698,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z1905,Z5580,Z1905,Z1905⟩,⟨(R u116 (R Z2676 u115 115) 116),(R Z6688 u118 118),(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩⟩,⟨⟨(R u74 Z497 74),Z4010,Z7437,(R u74 Z497 74)⟩,⟨(R Z1383 u59 59),Z4929,(R Z1383 u59 59),(R Z1383 u59 59)⟩,⟨(R u112 Z2067 112),Z5871,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z3077 u52 52) u59 59),Z6810,(R (R Z3077 u52 52) u59 59),(R (R Z3077 u52 52) u59 59)⟩⟩,⟨⟨Z652,Z4216,Z7597,Z652⟩,⟨(R u32 Z1531 32),Z5152,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2249 48),Z6115,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3321,(R (R Z6938 u6 6) u70 70),Z3321,Z3321⟩⟩,⟨⟨Z920,Z4458,(R Z7788 u118 118),Z920⟩,⟨(R u96 Z1658 96),Z5418,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2406 48),Z6416,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3521,Z7059,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z194,Z3829,Z7323,Z194⟩,⟨(R u32 Z1212 32),Z4740,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1941,Z5704,Z1941,Z1941⟩,⟨(R u51 Z2794 51),(R (R Z6720 u6 6) u70 70),(R u51 Z2794 51),(R u51 Z2794 51)⟩⟩,⟨⟨Z518,Z4062,(R Z7469 u118 118),Z518⟩,⟨(R u123 Z1406 123),Z5053,(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨(R (R Z2134 u73 73) u121 121),Z6002,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z3133,Z6847,Z3133,Z3133⟩⟩,⟨⟨(R (R Z697 u6 6) u10 10),Z4262,(R Z7629 u119 119),(R (R Z697 u6 6) u10 10)⟩,⟨(R u32 Z1573 32),Z5209,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2286 112),Z6237,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3385,(R (R Z6962 u6 6) u70 70),Z3385,Z3385⟩⟩,⟨⟨(R u51 Z956 51),Z4514,(R Z7827 u119 119),(R u51 Z956 51)⟩,⟨Z1750,Z5440,Z1750,Z1750⟩,⟨Z2453,Z6504,Z2453,Z2453⟩,⟨Z3589,Z7086,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3658,Z7125,(R u65 Z30 65)⟩,⟨(R u116 Z1034 116),Z4586,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R (R Z1817 u67 67) u115 115),Z5482,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2483 112),Z6573,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z330,Z3874,(R Z7366 u119 119),Z330⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4779,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2004,Z5794,Z2004,Z2004⟩,⟨(R (R Z2967 u50 50) u57 57),Z6747,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z565,Z4134,(R Z7527 u119 119),Z565⟩,⟨(R u96 Z1457 96),Z5089,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2189,(R (R Z6051 u6 6) u70 70),Z2189,Z2189⟩,⟨Z3184,(R (R Z6886 u6 6) u70 70),Z3184,Z3184⟩⟩,⟨⟨Z767,Z4346,(R Z7724 u118 118),Z767⟩,⟨Z1624,Z5258,Z1624,Z1624⟩,⟨Z2334,Z6322,Z2334,Z2334⟩,⟨Z3445,(R (R Z6998 u6 6) u70 70),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3704,Z7151,(R u1 Z99 1)⟩,⟨(R (R (R Z1144 u70 70) u85 85) u118 118),Z4650,(R (R (R Z1144 u70 70) u85 85) u118 118),(R (R (R Z1144 u70 70) u85 85) u118 118)⟩,⟨(R u116 Z1860 116),Z5524,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u51 (R u49 Z2587 49) 51),(R Z6616 u119 119),(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩⟩,⟨⟨Z378,Z3980,Z7404,Z378⟩,⟨(R u74 Z1341 74),Z4910,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R u48 Z2038 48),Z5834,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u123 Z3031 123),Z6795,(R u123 Z3031 123),(R u123 Z3031 123)⟩⟩,⟨⟨Z632,Z4186,(R Z7560 u118 118),Z632⟩,⟨(R Z1513 u85 85),Z5127,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨(R u123 Z2229 123),(R (R (R Z6087 u6 6) u70 70) u119 119),(R u123 Z2229 123),(R u123 Z2229 123)⟩,⟨(R Z3261 u119 119),(R (R Z6922 u6 6) u70 70),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4410,(R Z7763 u119 119),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u96 Z1646 96),Z5303,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2352 48),Z6373,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3488,(R (R Z7021 u6 6) u70 70),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z179,Z3761,Z7306,Z179⟩,⟨Z1191,Z4718,Z1191,Z1191⟩,⟨Z1912,Z5597,Z1912,Z1912⟩,⟨(R u116 Z2680 116),(R Z6697 u119 119),(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R u74 Z501 74),Z4026,Z7446,(R u74 Z501 74)⟩,⟨(R u123 Z1390 123),Z4955,(R u123 Z1390 123),(R u123 Z1390 123)⟩,⟨(R u112 Z2074 112),(R (R Z5954 u6 6) u70 70),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u123 (R u116 Z3086 116) 123),Z6817,(R u123 (R u116 Z3086 116) 123),(R u123 (R u116 Z3086 116) 123)⟩⟩,⟨⟨Z659,Z4226,Z7604,Z659⟩,⟨(R u32 Z1535 32),Z5166,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2259 48),Z6132,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3326,(R (R Z6946 u6 6) u70 70),Z3326,Z3326⟩⟩,⟨⟨Z931,Z4474,Z7795,Z931⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5427,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2410 48),Z6424,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3533,Z7067,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z3848,Z7329,(R u21 (R u1 Z211 1) 21)⟩,⟨(R u32 Z1219 32),Z4754,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1951,Z5720,Z1951,Z1951⟩,⟨(R u51 Z2804 51),(R (R Z6724 u6 6) u70 70),(R u51 Z2804 51),(R u51 Z2804 51)⟩⟩,⟨⟨Z530,Z4070,(R Z7480 u118 118),Z530⟩,⟨(R u32 Z1418 32),Z5058,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2141,Z6020,Z2141,Z2141⟩,⟨Z3140,(R Z6852 u119 119),Z3140,Z3140⟩⟩,⟨⟨Z735,Z4278,Z7690,Z735⟩,⟨(R u32 Z1577 32),Z5214,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2301,Z6266,Z2301,Z2301⟩,⟨Z3393,(R (R (R Z6967 u6 6) u70 70) u119 119),Z3393,Z3393⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4530,(R Z7847 u118 118),(R (R Z986 u67 67) u115 115)⟩,⟨Z1758,Z5454,Z1758,Z1758⟩,⟨(R u48 Z2459 48),(R Z6518 u119 119),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3614,(R Z7091 u119 119),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3666,(R Z7132 u118 118),(R u1 Z39 1)⟩,⟨(R u21 Z1050 21),Z4602,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨(R Z1843 u52 52),Z5490,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u113 Z2507 113),(R Z6586 u119 119),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z340,Z3878,(R Z7372 u118 118),Z340⟩,⟨(R (R Z1304 u73 73) u121 121),Z4804,(R (R Z1304 u73 73) u121 121),(R (R Z1304 u73 73) u121 121)⟩,⟨Z2016,Z5809,Z2016,Z2016⟩,⟨Z2983,Z6769,Z2983,Z2983⟩⟩,⟨⟨(R u74 Z593 74),Z4150,(R Z7534 u118 118),(R u74 Z593 74)⟩,⟨(R u21 Z1474 21),Z5096,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2204,(R (R Z6062 u6 6) u70 70),Z2204,Z2204⟩,⟨(R (R Z3208 u110 110) u118 118),(R (R Z6891 u6 6) u70 70),(R (R Z3208 u110 110) u118 118),(R (R Z3208 u110 110) u118 118)⟩⟩,⟨⟨Z773,Z4362,(R Z7736 u118 118),Z773⟩,⟨(R u32 Z1630 32),Z5262,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2338,Z6340,Z2338,Z2338⟩,⟨Z3451,(R (R (R Z7004 u6 6) u70 70) u118 118),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3715,(R Z7164 u118 118),(R u1 Z103 1)⟩,⟨Z1148,Z4666,Z1148,Z1148⟩,⟨Z1871,Z5541,Z1871,Z1871⟩,⟨(R u116 Z2668 116),(R Z6636 u118 118),(R u116 Z2668 116),(R u116 Z2668 116)⟩⟩,⟨⟨Z389,Z3988,Z7410,Z389⟩,⟨(R u74 Z1352 74),Z4915,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u48 Z2045 48),Z5852,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u123 (R (R Z3046 u115 115) u121 121) 123),Z6799,(R u123 (R (R Z3046 u115 115) u121 121) 123),(R u123 (R (R Z3046 u115 115) u121 121) 123)⟩⟩,⟨⟨(R Z639 u9 9),Z4196,Z7578,(R Z639 u9 9)⟩,⟨(R Z1517 u85 85),Z5140,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨Z2233,(R (R Z6092 u6 6) u70 70),Z2233,Z2233⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R (R Z6927 u6 6) u70 70) u118 118),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z894,Z4426,(R Z7772 u119 119),Z894⟩,⟨(R u96 Z1650 96),Z5308,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2362 48),(R Z6388 u119 119),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3496,(R (R (R Z7031 u6 6) u70 70) u119 119),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z185,Z3787,Z7311,Z185⟩,⟨(R (R Z1198 u85 85) u119 119),Z4730,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z1920,Z5648,Z1920,Z1920⟩,⟨Z2749,Z6705,Z2749,Z2749⟩⟩,⟨⟨(R u74 Z505 74),Z4038,Z7454,(R u74 Z505 74)⟩,⟨Z1397,Z4960,Z1397,Z1397⟩,⟨Z2084,Z5978,Z2084,Z2084⟩,⟨Z3108,(R Z6835 u119 119),Z3108,Z3108⟩⟩,⟨⟨(R Z667 u73 73),Z4236,Z7609,(R Z667 u73 73)⟩,⟨(R u96 Z1549 96),Z5185,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2269 112),Z6138,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3333,(R (R Z6951 u6 6) u70 70),Z3333,Z3333⟩⟩,⟨⟨Z936,Z4486,(R (R Z7808 u118 118) u119 119),Z936⟩,⟨Z1727,Z5432,Z1727,Z1727⟩,⟨(R u112 Z2430 112),(R Z6434 u119 119),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3557,Z7074,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3860,(R Z7348 u118 118),(R u65 Z233 65)⟩,⟨(R u96 Z1235 96),Z4760,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R (R Z1975 u70 70) u110 110) u118 118),Z5730,(R (R (R Z1975 u70 70) u110 110) u118 118),(R (R (R Z1975 u70 70) u110 110) u118 118)⟩,⟨Z2840,(R (R Z6730 u6 6) u70 70),Z2840,Z2840⟩⟩,⟨⟨(R Z536 u9 9),Z4082,Z7493,(R Z536 u9 9)⟩,⟨(R u32 Z1425 32),Z5063,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2158 u10 10),(R (R Z6032 u6 6) u70 70),(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3147,(R Z6858 u118 118),Z3147,Z3147⟩⟩,⟨⟨Z740,Z4298,Z7697,Z740⟩,⟨(R u32 Z1581 32),Z5220,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2306,Z6284,Z2306,Z2306⟩,⟨Z3399,(R (R Z6983 u6 6) u70 70),Z3399,Z3399⟩⟩,⟨⟨Z992,Z4542,Z992,Z992⟩,⟨Z1763,Z5458,Z1763,Z1763⟩,⟨(R u48 Z2463 48),Z6536,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3618,Z7098,Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3635,Z7104,(R u1 Z4 1)⟩,⟨Z1021,Z4558,Z1021,Z1021⟩,⟨(R u51 Z1782 51),Z5463,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u48 Z2471 48),(R Z6556 u119 119),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z309,Z3866,(R Z7357 u118 118),Z309⟩,⟨(R u96 Z1244 96),Z4767,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1990,Z5745,Z1990,Z1990⟩,⟨(R u116 Z2885 116),Z6738,(R u116 Z2885 116),(R u116 Z2885 116)⟩⟩,⟨⟨Z548,Z4102,Z7512,Z548⟩,⟨(R u96 Z1440 96),Z5068,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u74 Z2171 74),(R (R Z6042 u6 6) u70 70),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R Z3156 u121 121),(R (R Z6874 u118 118) u119 119),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨Z749,Z4318,Z7704,Z749⟩,⟨(R u96 Z1602 96),Z5226,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2314,Z6306,Z2314,Z2314⟩,⟨Z3432,(R (R Z6989 u6 6) u70 70),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3677,(R Z7140 u118 118),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1095,Z4622,Z1095,Z1095⟩,⟨Z1848,Z5501,Z1848,Z1848⟩,⟨(R (R (R u113 Z2521 113) u115 115) u121 121),Z6599,(R (R (R u113 Z2521 113) u115 115) u121 121),(R (R (R u113 Z2521 113) u115 115) u121 121)⟩⟩,⟨⟨(R Z349 u67 67),Z3883,(R Z7392 u119 119),(R Z349 u67 67)⟩,⟨Z1312,Z4900,Z1312,Z1312⟩,⟨(R Z2026 u119 119),Z5815,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z2990,Z6776,Z2990,Z2990⟩⟩,⟨⟨Z616,Z4166,(R Z7541 u118 118),Z616⟩,⟨(R u21 Z1486 21),Z5105,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2217,(R (R Z6070 u6 6) u70 70),Z2217,Z2217⟩,⟨(R Z3233 u59 59),(R (R (R Z6897 u6 6) u70 70) u119 119),(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4382,(R Z7743 u118 118),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1638 32),Z5267,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R Z2343 u110 110),Z6357,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3458,(R (R (R Z7011 u6 6) u70 70) u118 118),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z158,Z3733,Z7294,Z158⟩,⟨(R u21 Z1160 21),Z4686,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1899,Z5562,Z1899,Z1899⟩,⟨(R u116 Z2673 116),(R (R Z6676 u118 118) u119 119),(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨Z404,Z4000,Z7422,Z404⟩,⟨Z1363,Z4923,Z1363,Z1363⟩,⟨(R u112 Z2061 112),Z5868,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3052,Z6807,Z3052,Z3052⟩⟩,⟨⟨Z646,Z4210,Z7590,Z646⟩,⟨(R u32 Z1522 32),Z5145,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2243 48),Z6111,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z6935 u6 6) u70 70),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4446,Z7779,(R (R Z906 u17 17) u50 50)⟩,⟨(R u96 Z1655 96),Z5368,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2403 48),Z6412,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3514,Z7055,Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3823,Z7319,(R Z190 u67 67)⟩,⟨(R u32 Z1206 32),Z4736,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1927,Z5679,Z1927,Z1927⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R Z6716 u6 6) u70 70),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z4054,(R Z7463 u118 118),(R u74 (R Z510 u73 73) 74)⟩,⟨Z1403,Z5007,Z1403,Z1403⟩,⟨Z2110,Z5996,Z2110,Z2110⟩,⟨(R Z3128 u57 57),(R Z6843 u118 118),(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨(R (R Z693 u6 6) u10 10),Z4254,(R Z7624 u118 118),(R (R Z693 u6 6) u10 10)⟩,⟨(R u96 Z1560 96),Z5195,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2280 112),(R Z6155 u119 119),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3352,(R (R Z6958 u6 6) u70 70),Z3352,Z3352⟩⟩,⟨⟨(R u51 Z946 51),Z4506,Z7816,(R u51 Z946 51)⟩,⟨(R (R Z1736 u33 33) u50 50),Z5437,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2435 112),Z6497,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3566,Z7082,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3651,Z7120,(R u65 Z22 65)⟩,⟨Z1027,Z4574,Z1027,Z1027⟩,⟨(R Z1812 u115 115),Z5478,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2476 112),Z6569,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z326,Z3871,Z7362,Z326⟩,⟨Z1254,Z4771,Z1254,Z1254⟩,⟨Z1999,Z5785,Z1999,Z1999⟩,⟨Z2959,(R Z6743 u118 118),Z2959,Z2959⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4124,Z7521,(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1451 96),Z5072,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u74 Z2178 74),(R (R Z6048 u6 6) u70 70),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3176,(R Z6880 u119 119),Z3176,Z3176⟩⟩,⟨⟨Z764,Z4330,(R Z7713 u118 118),Z764⟩,⟨(R u96 Z1606 96),Z5242,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2319,Z6315,Z2319,Z2319⟩,⟨Z3437,(R (R Z6994 u6 6) u70 70),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3699,(R Z7147 u118 118),(R u1 Z90 1)⟩,⟨(R Z1121 u6 6),Z4638,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨Z1853,Z5505,Z1853,Z1853⟩,⟨(R u113 Z2556 113),(R Z6612 u118 118),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z359,Z3974,Z7401,Z359⟩,⟨(R u74 Z1336 74),Z4906,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨Z2030,Z5831,Z2030,Z2030⟩,⟨(R Z2995 u121 121),(R Z6789 u119 119),(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨Z626,Z4176,(R Z7548 u119 119),Z626⟩,⟨Z1505,Z5114,Z1505,Z1505⟩,⟨(R u123 Z2225 123),(R (R (R Z6082 u6 6) u70 70) u118 118),(R u123 Z2225 123),(R u123 Z2225 123)⟩,⟨(R u123 Z3249 123),(R (R Z6918 u6 6) u70 70),(R u123 Z3249 123),(R u123 Z3249 123)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4398,(R Z7750 u119 119),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1643 96),Z5286,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2349 48),Z6368,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3464,(R (R (R Z7017 u6 6) u70 70) u118 118),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z164,Z3758,Z7300,Z164⟩,⟨Z1167,Z4702,Z1167,Z1167⟩,⟨Z1906,Z5582,Z1906,Z1906⟩,⟨(R u116 (R Z2677 u115 115) 116),(R Z6689 u119 119),(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩⟩,⟨⟨(R u74 Z498 74),Z4014,(R Z7439 u118 118),(R u74 Z498 74)⟩,⟨(R Z1385 u59 59),Z4931,(R Z1385 u59 59),(R Z1385 u59 59)⟩,⟨(R u112 Z2070 112),Z5872,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z3078 u52 52),(R Z6813 u118 118),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z653,Z4218,(R Z7600 u118 118),Z653⟩,⟨(R u32 Z1532 32),Z5158,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2253 48),Z6118,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3322,(R (R (R Z6941 u6 6) u70 70) u118 118),Z3322,Z3322⟩⟩,⟨⟨Z923,Z4462,(R Z7790 u118 118),Z923⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5420,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2407 48),Z6418,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3522,Z7060,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3830,Z7324,(R u1 Z205 1)⟩,⟨(R u32 Z1215 32),Z4743,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z1946 u6 6),Z5706,(R Z1946 u6 6),(R Z1946 u6 6)⟩,⟨Z2795,(R (R Z6721 u6 6) u70 70),Z2795,Z2795⟩⟩,⟨⟨Z519,Z4064,(R Z7470 u119 119),Z519⟩,⟨Z1407,Z5055,Z1407,Z1407⟩,⟨(R (R Z2135 u73 73) u121 121),Z6004,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z3134,Z6848,Z3134,Z3134⟩⟩,⟨⟨(R u74 Z703 74),Z4266,Z7631,(R u74 Z703 74)⟩,⟨(R u32 Z1574 32),Z5211,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2287 112),Z6243,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3386,(R (R Z6963 u6 6) u70 70),Z3386,Z3386⟩⟩,⟨⟨(R Z957 u17 17),Z4518,(R Z7829 u119 119),(R Z957 u17 17)⟩,⟨Z1755,Z5441,Z1755,Z1755⟩,⟨(R u48 Z2456 48),Z6508,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3591,Z7087,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u73 73),Z3660,Z7128,(R (R (R u65 Z34 65) u67 67) u73 73)⟩,⟨(R u116 Z1035 116),Z4590,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1818,Z5484,Z1818,Z1818⟩,⟨(R u112 Z2484 112),Z6574,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z334,Z3875,Z7367,Z334⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4782,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2007,Z5800,Z2007,Z2007⟩,⟨(R (R Z2968 u50 50) u57 57),Z6765,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R Z588 u10 10),Z4138,Z7530,(R Z588 u10 10)⟩,⟨(R u96 Z1458 96),Z5091,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2191,(R (R Z6052 u6 6) u70 70),Z2191,Z2191⟩,⟨Z3191,(R (R Z6887 u6 6) u70 70),Z3191,Z3191⟩⟩,⟨⟨Z768,Z4350,(R Z7727 u119 119),Z768⟩,⟨(R u32 Z1627 32),Z5259,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2335,(R Z6332 u118 118),Z2335,Z2335⟩,⟨Z3446,(R (R Z7000 u6 6) u70 70),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3706,(R Z7154 u119 119),(R u1 Z100 1)⟩,⟨(R (R (R Z1145 u70 70) u85 85) u118 118),Z4654,(R (R (R Z1145 u70 70) u85 85) u118 118),(R (R (R Z1145 u70 70) u85 85) u118 118)⟩,⟨(R u116 Z1863 116),Z5534,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u51 (R u49 Z2588 49) 51),Z6620,(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩⟩,⟨⟨(R Z379 u6 6),Z3982,(R Z7406 u118 118),(R Z379 u6 6)⟩,⟨Z1342,Z4911,Z1342,Z1342⟩,⟨(R u48 Z2039 48),Z5837,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u123 Z3032 123),Z6796,(R u123 Z3032 123),(R u123 Z3032 123)⟩⟩,⟨⟨Z633,Z4190,(R Z7561 u119 119),Z633⟩,⟨(R Z1514 u85 85),Z5133,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2230,(R (R (R Z6088 u6 6) u70 70) u119 119),Z2230,Z2230⟩,⟨Z3264,(R (R Z6923 u6 6) u70 70),Z3264,Z3264⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4414,(R Z7765 u119 119),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u96 Z1647 96),Z5304,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2359 48),Z6376,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3491,(R (R (R (R Z7027 u6 6) u70 70) u118 118) u119 119),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z181,Z3762,Z7307,Z181⟩,⟨(R Z1195 u85 85),Z4720,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1917,Z5603,Z1917,Z1917⟩,⟨(R u113 Z2724 113),(R Z6698 u119 119),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R u74 Z502 74),Z4030,(R Z7449 u119 119),(R u74 Z502 74)⟩,⟨Z1394,Z4956,Z1394,Z1394⟩,⟨(R u112 Z2076 112),(R (R Z5956 u6 6) u70 70),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u123 (R u116 Z3087 116) 123),Z6829,(R u123 (R u116 Z3087 116) 123),(R u123 (R u116 Z3087 116) 123)⟩⟩,⟨⟨Z660,Z4228,Z7605,Z660⟩,⟨(R u96 Z1546 96),Z5176,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2260 48),Z6133,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3327,(R (R Z6948 u6 6) u70 70),Z3327,Z3327⟩⟩,⟨⟨Z932,Z4478,(R Z7798 u118 118),Z932⟩,⟨Z1712,Z5429,Z1712,Z1712⟩,⟨(R u48 Z2411 48),(R Z6430 u118 118),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3540,Z7068,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3849,Z7331,(R u1 Z212 1)⟩,⟨(R u32 Z1221 32),Z4757,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z1971 u110 110) u118 118),Z5721,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u51 Z2805 51),(R (R (R Z6726 u6 6) u70 70) u118 118),(R u51 Z2805 51),(R u51 Z2805 51)⟩⟩,⟨⟨Z531,Z4074,(R Z7483 u119 119),Z531⟩,⟨(R u32 Z1419 32),Z5059,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2144,Z6026,Z2144,Z2144⟩,⟨Z3141,Z6853,Z3141,Z3141⟩⟩,⟨⟨Z736,Z4282,(R Z7692 u118 118),Z736⟩,⟨(R u32 Z1578 32),Z5215,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2302,(R Z6274 u118 118),Z2302,Z2302⟩,⟨Z3394,(R (R Z6968 u6 6) u70 70),Z3394,Z3394⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4534,(R Z7850 u119 119),(R (R Z988 u67 67) u115 115)⟩,⟨Z1760,Z5455,Z1760,Z1760⟩,⟨(R u48 Z2460 48),(R Z6519 u119 119),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3615,Z7092,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3668,(R Z7133 u119 119),(R u1 Z45 1)⟩,⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z4606,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨(R Z1844 u52 52),Z5491,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u113 Z2509 113),(R Z6588 u119 119),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z341,Z3879,(R Z7373 u119 119),Z341⟩,⟨(R (R Z1305 u73 73) u121 121),Z4814,(R (R Z1305 u73 73) u121 121),(R (R Z1305 u73 73) u121 121)⟩,⟨Z2018,Z5811,Z2018,Z2018⟩,⟨Z2984,Z6770,Z2984,Z2984⟩⟩,⟨⟨(R u74 Z595 74),Z4152,(R Z7535 u119 119),(R u74 Z595 74)⟩,⟨Z1478,Z5097,Z1478,Z1478⟩,⟨(R Z2210 u59 59),(R (R Z6063 u6 6) u70 70),(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨(R (R Z3210 u110 110) u118 118),(R (R Z6892 u6 6) u70 70),(R (R Z3210 u110 110) u118 118),(R (R Z3210 u110 110) u118 118)⟩⟩,⟨⟨Z774,Z4366,(R Z7737 u119 119),Z774⟩,⟨(R u32 Z1632 32),Z5263,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2339,Z6346,Z2339,Z2339⟩,⟨Z3452,(R (R (R Z7005 u6 6) u70 70) u119 119),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3716,(R Z7167 u119 119),(R u1 Z104 1)⟩,⟨(R u21 Z1149 21),Z4670,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z1873,Z5554,Z1873,Z1873⟩,⟨(R u116 Z2669 116),(R Z6638 u119 119),(R u116 Z2669 116),(R u116 Z2669 116)⟩⟩,⟨⟨Z398,Z3990,Z7414,Z398⟩,⟨(R u74 Z1353 74),Z4916,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u48 Z2047 48),Z5859,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u123 (R (R Z3047 u115 115) u121 121) 123),(R Z6801 u118 118),(R u123 (R (R Z3047 u115 115) u121 121) 123),(R u123 (R (R Z3047 u115 115) u121 121) 123)⟩⟩,⟨⟨(R Z640 u9 9),Z4198,Z7579,(R Z640 u9 9)⟩,⟨(R Z1518 u85 85),Z5141,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨(R u123 Z2234 123),(R (R Z6098 u6 6) u70 70),(R u123 Z2234 123),(R u123 Z2234 123)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R (R Z6928 u6 6) u70 70) u119 119),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z895,Z4430,Z7773,Z895⟩,⟨(R u96 Z1651 96),Z5309,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2363 48),Z6392,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3500,(R (R (R Z7033 u6 6) u70 70) u119 119),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z186,Z3810,Z7312,Z186⟩,⟨(R Z1199 u119 119),Z4732,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z1922,Z5649,Z1922,Z1922⟩,⟨Z2750,Z6707,Z2750,Z2750⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z4042,(R Z7456 u118 118),(R u74 (R Z506 u73 73) 74)⟩,⟨Z1398,Z4961,Z1398,Z1398⟩,⟨(R (R Z2105 u9 9) u33 33),Z5992,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3109,Z6836,Z3109,Z3109⟩⟩,⟨⟨(R Z669 u73 73),Z4238,Z7611,(R Z669 u73 73)⟩,⟨(R u96 Z1556 96),Z5186,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2273 112),Z6142,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3335,(R (R Z6952 u6 6) u70 70),Z3335,Z3335⟩⟩,⟨⟨Z941,Z4490,(R Z7809 u118 118),Z941⟩,⟨Z1730,Z5433,Z1730,Z1730⟩,⟨(R u112 Z2431 112),(R Z6436 u119 119),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3559,Z7075,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3861,(R Z7349 u119 119),(R u65 Z238 65)⟩,⟨(R u96 Z1236 96),Z4761,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R (R Z1976 u70 70) u110 110) u118 118),Z5731,(R (R (R Z1976 u70 70) u110 110) u118 118),(R (R (R Z1976 u70 70) u110 110) u118 118)⟩,⟨Z2843,Z6732,Z2843,Z2843⟩⟩,⟨⟨Z537,Z4086,(R Z7496 u118 118),Z537⟩,⟨(R u32 Z1426 32),Z5064,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2159 u10 10),(R (R Z6037 u6 6) u70 70),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3151,(R Z6859 u119 119),Z3151,Z3151⟩⟩,⟨⟨Z742,Z4302,Z7698,Z742⟩,⟨(R u32 Z1582 32),Z5221,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2308,Z6293,Z2308,Z2308⟩,⟨Z3424,(R (R Z6984 u6 6) u70 70),Z3424,Z3424⟩⟩,⟨⟨(R Z1014 u52 52),Z4546,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1765,Z5459,Z1765,Z1765⟩,⟨(R u48 Z2464 48),Z6537,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3619,Z7099,Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3637,Z7106,(R u1 Z8 1)⟩,⟨(R u116 Z1022 116),Z4562,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u51 Z1784 51),Z5473,(R u51 Z1784 51),(R u51 Z1784 51)⟩,⟨(R u112 Z2473 112),Z6560,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z310,Z3868,(R Z7358 u119 119),Z310⟩,⟨(R u96 Z1245 96),Z4768,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1992,Z5746,Z1992,Z1992⟩,⟨(R (R Z2890 u118 118) u119 119),Z6739,(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩⟩,⟨⟨Z557,Z4114,Z7513,Z557⟩,⟨(R u96 Z1444 96),Z5069,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u74 Z2172 74),(R (R Z6044 u6 6) u70 70),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R Z3157 u121 121),(R Z6875 u118 118),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨Z761,Z4320,Z7705,Z761⟩,⟨(R u96 Z1603 96),Z5228,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2315,Z6308,Z2315,Z2315⟩,⟨Z3433,(R (R Z6991 u6 6) u70 70),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3680,(R Z7141 u119 119),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u21 Z1096 21),Z4626,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u116 Z1850 116),Z5502,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 (R u113 Z2550 113) 116),Z6600,(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩⟩,⟨⟨(R Z351 u67 67),Z3884,(R Z7394 u119 119),(R Z351 u67 67)⟩,⟨Z1316,Z4903,Z1316,Z1316⟩,⟨(R Z2027 u119 119),Z5816,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2991,Z6778,Z2991,Z2991⟩⟩,⟨⟨Z618,Z4168,(R Z7542 u119 119),Z618⟩,⟨Z1489,Z5107,Z1489,Z1489⟩,⟨(R u123 Z2218 123),(R (R Z6074 u6 6) u70 70),(R u123 Z2218 123),(R u123 Z2218 123)⟩,⟨(R Z3234 u59 59),(R (R Z6898 u6 6) u70 70),(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4386,(R Z7744 u119 119),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1639 32),Z5272,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R Z2344 u110 110),Z6361,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3460,(R (R (R Z7012 u6 6) u70 70) u119 119),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z159,Z3735,Z7297,Z159⟩,⟨(R u21 Z1161 21),Z4690,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z1900,Z5564,Z1900,Z1900⟩,⟨(R u116 Z2674 116),(R Z6680 u118 118),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R Z405 u70 70),Z4002,Z7434,(R Z405 u70 70)⟩,⟨Z1371,Z4926,Z1371,Z1371⟩,⟨(R u112 Z2064 112),Z5869,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z3073 u52 52) u59 59),Z6808,(R (R Z3073 u52 52) u59 59),(R (R Z3073 u52 52) u59 59)⟩⟩,⟨⟨Z647,Z4212,(R Z7593 u119 119),Z647⟩,⟨(R u32 Z1523 32),Z5146,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2247 48),Z6112,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3317,(R (R Z6936 u6 6) u70 70),Z3317,Z3317⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4450,Z7781,(R (R Z907 u17 17) u50 50)⟩,⟨(R u96 Z1656 96),Z5414,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2404 48),Z6413,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3515,Z7057,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3826,Z7321,(R Z191 u67 67)⟩,⟨(R u32 Z1209 32),Z4737,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1929,Z5692,Z1929,Z1929⟩,⟨(R u51 Z2792 51),(R (R Z6717 u6 6) u70 70),(R u51 Z2792 51),(R u51 Z2792 51)⟩⟩,⟨⟨Z512,Z4056,(R Z7464 u119 119),Z512⟩,⟨(R u123 Z1404 123),Z5030,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨(R Z2131 u73 73),Z5997,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z6844 u119 119),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R Z694 u10 10),Z4258,(R Z7626 u118 118),(R Z694 u10 10)⟩,⟨(R u96 Z1561 96),Z5197,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2281 112),(R Z6156 u119 119),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3359,(R (R Z6960 u6 6) u70 70),Z3359,Z3359⟩⟩,⟨⟨(R u51 Z954 51),Z4510,(R (R Z7823 u118 118) u119 119),(R u51 Z954 51)⟩,⟨(R (R Z1737 u33 33) u50 50),Z5438,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2436 112),Z6499,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3572,Z7084,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3654,(R Z7123 u118 118),(R u65 Z23 65)⟩,⟨(R u116 Z1030 116),Z4578,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R (R Z1814 u67 67) u115 115),Z5479,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2481 112),Z6571,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z328,Z3872,Z7363,Z328⟩,⟨Z1255,Z4773,Z1255,Z1255⟩,⟨Z2001,Z5788,Z2001,Z2001⟩,⟨Z2962,(R Z6744 u119 119),Z2962,Z2962⟩⟩,⟨⟨(R Z563 u67 67),Z4126,Z7522,(R Z563 u67 67)⟩,⟨(R u96 Z1452 96),Z5077,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u74 Z2182 74),(R (R Z6049 u6 6) u70 70),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3181,Z6882,Z3181,Z3181⟩⟩,⟨⟨Z765,Z4334,(R Z7714 u119 119),Z765⟩,⟨(R u96 Z1607 96),Z5250,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2332,Z6316,Z2332,Z2332⟩,⟨Z3439,(R (R (R Z6996 u6 6) u70 70) u118 118),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3701,(R Z7148 u119 119),(R u1 Z91 1)⟩,⟨(R (R Z1142 u70 70) u85 85),Z4642,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨(R u116 Z1854 116),Z5506,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u113 Z2557 113),(R Z6613 u119 119),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z360,Z3976,Z7402,Z360⟩,⟨(R u74 Z1339 74),Z4907,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R u48 Z2032 48),Z5832,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2996 u121 121),Z6792,(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨Z627,Z4178,Z7551,Z627⟩,⟨Z1508,Z5116,Z1508,Z1508⟩,⟨Z2226,(R (R (R Z6084 u6 6) u70 70) u118 118),Z2226,Z2226⟩,⟨(R u123 Z3250 123),(R (R Z6919 u6 6) u70 70),(R u123 Z3250 123),(R u123 Z3250 123)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4402,(R (R Z7759 u118 118) u119 119),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1644 96),Z5293,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2350 48),Z6369,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3465,(R (R (R Z7018 u6 6) u70 70) u119 119),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z165,Z3759,(R Z7302 u118 118),Z165⟩,⟨Z1173,Z4710,Z1173,Z1173⟩,⟨Z1907,Z5583,Z1907,Z1907⟩,⟨(R u116 (R Z2678 u115 115) 116),(R Z6691 u119 119),(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩⟩,⟨⟨(R u74 Z499 74),Z4018,(R Z7440 u119 119),(R u74 Z499 74)⟩,⟨Z1388,Z4932,Z1388,Z1388⟩,⟨(R u112 Z2071 112),(R (R Z5879 u6 6) u70 70),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u123 (R u116 Z3080 116) 123),(R Z6814 u119 119),(R u123 (R u116 Z3080 116) 123),(R u123 (R u116 Z3080 116) 123)⟩⟩,⟨⟨Z654,Z4220,(R Z7601 u119 119),Z654⟩,⟨(R u32 Z1533 32),Z5160,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2254 48),Z6119,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3323,(R (R (R Z6942 u6 6) u70 70) u119 119),Z3323,Z3323⟩⟩,⟨⟨Z927,Z4466,(R Z7791 u119 119),Z927⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5422,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2408 48),Z6420,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3524,(R Z7063 u118 118),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3831,Z7325,(R u21 (R u1 Z206 1) 21)⟩,⟨(R u32 Z1216 32),Z4745,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z1948 u6 6),Z5707,(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨Z2796,(R (R Z6722 u6 6) u70 70),Z2796,Z2796⟩⟩,⟨⟨Z522,Z4066,Z7473,Z522⟩,⟨Z1413,Z5056,Z1413,Z1413⟩,⟨Z2136,(R Z6016 u119 119),Z2136,Z2136⟩,⟨Z3135,Z6849,Z3135,Z3135⟩⟩,⟨⟨(R (R Z721 u70 70) u110 110),Z4270,Z7688,(R (R Z721 u70 70) u110 110)⟩,⟨(R u32 Z1575 32),Z5212,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2292,Z6244,Z2292,Z2292⟩,⟨Z3388,(R (R Z6964 u6 6) u70 70),Z3388,Z3388⟩⟩,⟨⟨Z967,Z4522,(R (R Z7843 u118 118) u119 119),Z967⟩,⟨Z1756,Z5442,Z1756,Z1756⟩,⟨(R u48 Z2457 48),(R Z6516 u118 118),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3595,Z7088,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3661,Z7129,Z35⟩,⟨Z1036,Z4594,Z1036,Z1036⟩,⟨Z1822,Z5486,Z1822,Z1822⟩,⟨(R u112 Z2485 112),(R Z6584 u118 118),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z335,Z3876,Z7369,Z335⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4800,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2010,Z5805,Z2010,Z2010⟩,⟨(R (R Z2970 u50 50) u57 57),Z6766,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z590,Z4146,Z7531,Z590⟩,⟨Z1466,Z5092,Z1466,Z1466⟩,⟨Z2193,(R (R Z6058 u6 6) u70 70),Z2193,Z2193⟩,⟨(R (R Z3205 u110 110) u118 118),(R (R Z6888 u6 6) u70 70),(R (R Z3205 u110 110) u118 118),(R (R Z3205 u110 110) u118 118)⟩⟩,⟨⟨Z771,Z4354,(R Z7729 u119 119),Z771⟩,⟨(R u32 Z1628 32),Z5260,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2336,(R Z6334 u119 119),Z2336,Z2336⟩,⟨Z3447,(R (R Z7001 u6 6) u70 70),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3708,Z7157,(R u1 Z101 1)⟩,⟨(R (R (R Z1146 u70 70) u85 85) u118 118),Z4658,(R (R (R Z1146 u70 70) u85 85) u118 118),(R (R (R Z1146 u70 70) u85 85) u118 118)⟩,⟨(R u116 Z1864 116),Z5537,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u51 (R u49 Z2591 49) 51),Z6626,(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩⟩,⟨⟨Z385,Z3984,(R Z7407 u119 119),Z385⟩,⟨(R u74 Z1343 74),Z4912,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u48 Z2041 48),Z5848,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u123 Z3035 123),Z6797,(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩,⟨⟨Z634,Z4192,(R Z7563 u119 119),Z634⟩,⟨Z1515,Z5138,Z1515,Z1515⟩,⟨(R u123 Z2231 123),(R (R Z6089 u6 6) u70 70),(R u123 Z2231 123),(R u123 Z2231 123)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z6924 u6 6) u70 70),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4418,Z7769,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u96 Z1648 96),Z5305,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2360 48),(R Z6384 u118 118),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3493,(R (R (R Z7028 u6 6) u70 70) u118 118),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z182,Z3763,Z7309,Z182⟩,⟨(R (R Z1196 u85 85) u119 119),Z4722,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨Z1918,Z5606,Z1918,Z1918⟩,⟨(R (R (R Z2731 u85 85) u118 118) u119 119),(R Z6699 u119 119),(R (R (R Z2731 u85 85) u118 118) u119 119),(R (R (R Z2731 u85 85) u118 118) u119 119)⟩⟩,⟨⟨(R u74 Z503 74),Z4032,Z7452,(R u74 Z503 74)⟩,⟨(R u123 Z1395 123),Z4957,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨Z2079,Z5958,Z2079,Z2079⟩,⟨(R u116 Z3092 116),Z6830,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨(R Z665 u73 73),Z4230,(R Z7607 u118 118),(R Z665 u73 73)⟩,⟨(R u96 Z1547 96),Z5183,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2261 48),Z6134,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3328,(R (R Z6949 u6 6) u70 70),Z3328,Z3328⟩⟩,⟨⟨Z933,Z4482,(R Z7799 u119 119),Z933⟩,⟨Z1723,Z5430,Z1723,Z1723⟩,⟨(R u112 Z2428 112),(R Z6432 u118 118),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3553,Z7069,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z3854,Z7343,(R u21 (R u1 Z213 1) 21)⟩,⟨(R u96 Z1229 96),Z4758,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z1972 u70 70) u110 110),Z5727,(R (R Z1972 u70 70) u110 110),(R (R Z1972 u70 70) u110 110)⟩,⟨(R u51 Z2806 51),(R (R (R Z6727 u6 6) u70 70) u119 119),(R u51 Z2806 51),(R u51 Z2806 51)⟩⟩,⟨⟨Z532,Z4078,(R Z7485 u119 119),Z532⟩,⟨(R u32 Z1420 32),Z5060,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2150,(R (R Z6029 u6 6) u70 70),Z2150,Z2150⟩,⟨Z3145,Z6855,Z3145,Z3145⟩⟩,⟨⟨Z737,Z4290,(R Z7693 u119 119),Z737⟩,⟨(R u32 Z1579 32),Z5217,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2303,(R Z6280 u119 119),Z2303,Z2303⟩,⟨Z3395,(R (R Z6970 u6 6) u70 70),Z3395,Z3395⟩⟩,⟨⟨Z989,Z4536,Z989,Z989⟩,⟨Z1761,Z5456,Z1761,Z1761⟩,⟨(R u48 Z2461 48),Z6524,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3616,Z7096,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3670,Z7134,(R u74 (R u65 Z63 65) 74)⟩,⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z4610,(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨Z1845,Z5492,Z1845,Z1845⟩,⟨(R u113 Z2510 113),Z6590,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z346,Z3880,Z7376,Z346⟩,⟨(R (R Z1306 u73 73) u121 121),Z4848,(R (R Z1306 u73 73) u121 121),(R (R Z1306 u73 73) u121 121)⟩,⟨Z2021,Z5812,Z2021,Z2021⟩,⟨Z2985,Z6771,Z2985,Z2985⟩⟩,⟨⟨Z600,Z4154,Z7536,Z600⟩,⟨(R u21 Z1483 21),Z5098,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2211,(R (R Z6064 u6 6) u70 70),Z2211,Z2211⟩,⟨Z3211,(R (R Z6893 u6 6) u70 70),Z3211,Z3211⟩⟩,⟨⟨Z775,Z4370,Z7738,Z775⟩,⟨(R u32 Z1634 32),Z5264,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2340,Z6348,Z2340,Z2340⟩,⟨Z3454,(R (R Z7006 u6 6) u70 70),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z141,Z3718,(R Z7169 u119 119),Z141⟩,⟨(R u21 Z1151 21),Z4674,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R (R Z1894 u33 33) u53 53),Z5555,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u116 Z2670 116),(R Z6640 u119 119),(R u116 Z2670 116),(R u116 Z2670 116)⟩⟩,⟨⟨(R Z400 u70 70),Z3992,Z7415,(R Z400 u70 70)⟩,⟨Z1355,Z4917,Z1355,Z1355⟩,⟨(R u48 Z2048 48),Z5862,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u123 (R (R Z3049 u115 115) u121 121) 123),(R Z6802 u119 119),(R u123 (R (R Z3049 u115 115) u121 121) 123),(R u123 (R (R Z3049 u115 115) u121 121) 123)⟩⟩,⟨⟨(R Z641 u9 9),Z4202,Z7580,(R Z641 u9 9)⟩,⟨Z1519,Z5142,Z1519,Z1519⟩,⟨(R u123 Z2235 123),(R (R Z6100 u6 6) u70 70),(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z6931 u6 6) u70 70),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z897,Z4434,Z7775,Z897⟩,⟨(R u96 Z1652 96),Z5312,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2364 48),Z6398,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3505,(R (R Z7035 u6 6) u70 70),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z187,Z3813,(R Z7315 u118 118),Z187⟩,⟨(R (R Z1200 u85 85) u119 119),Z4733,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨Z1923,Z5652,Z1923,Z1923⟩,⟨Z2754,Z6708,Z2754,Z2754⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z4046,(R Z7457 u119 119),(R u74 (R Z507 u73 73) 74)⟩,⟨Z1400,Z4971,Z1400,Z1400⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5993,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3115,Z6839,Z3115,Z3115⟩⟩,⟨⟨(R Z670 u73 73),Z4242,(R Z7614 u119 119),(R Z670 u73 73)⟩,⟨(R u96 Z1557 96),Z5189,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2274 112),Z6144,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3337,(R (R (R Z6954 u6 6) u70 70) u118 118),Z3337,Z3337⟩⟩,⟨⟨Z942,Z4494,(R Z7811 u118 118),Z942⟩,⟨(R (R Z1733 u33 33) u50 50),Z5434,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2432 112),Z6440,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3560,(R Z7077 u118 118),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),Z3862,Z7350,(R (R Z244 u70 70) u85 85)⟩,⟨(R u96 Z1238 96),Z4762,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1977,Z5733,Z1977,Z1977⟩,⟨Z2864,Z6734,Z2864,Z2864⟩⟩,⟨⟨(R Z538 u9 9),Z4090,(R Z7497 u119 119),(R Z538 u9 9)⟩,⟨(R u32 Z1430 32),Z5065,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2162 u10 10),(R (R Z6038 u6 6) u70 70),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R Z3152 u121 121),(R Z6864 u118 118),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨Z745,Z4306,(R Z7700 u118 118),Z745⟩,⟨(R u96 Z1599 96),Z5223,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2310,Z6296,Z2310,Z2310⟩,⟨Z3425,(R (R Z6985 u6 6) u70 70),Z3425,Z3425⟩⟩,⟨⟨(R Z1015 u52 52),Z4550,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1770,Z5460,Z1770,Z1770⟩,⟨(R u48 Z2466 48),Z6540,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3620,Z7100,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3639,Z7118,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R u116 Z1024 116),Z4566,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R Z1787 u33 33),Z5476,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u112 Z2474 112),Z6566,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z320,Z3869,Z7359,Z320⟩,⟨(R u96 Z1247 96),Z4769,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z1993,Z5748,Z1993,Z1993⟩,⟨Z2946,Z6740,Z2946,Z2946⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4118,Z7514,(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1445 96),Z5070,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2176,(R (R Z6045 u6 6) u70 70),Z2176,Z2176⟩,⟨Z3158,(R Z6877 u118 118),Z3158,Z3158⟩⟩,⟨⟨Z762,Z4322,(R Z7707 u118 118),Z762⟩,⟨(R u96 Z1604 96),Z5230,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2316,Z6313,Z2316,Z2316⟩,⟨Z3434,(R (R Z6992 u6 6) u70 70),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3684,Z7142,(R u65 Z71 65)⟩,⟨(R u21 Z1100 21),Z4630,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1851,Z5503,Z1851,Z1851⟩,⟨(R u116 (R u113 Z2551 113) 116),Z6602,(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩⟩,⟨⟨(R Z352 u67 67),Z3885,Z7398,(R Z352 u67 67)⟩,⟨Z1325,Z4904,Z1325,Z1325⟩,⟨(R Z2028 u119 119),Z5819,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R Z2993 u121 121),Z6779,(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨Z621,Z4170,Z7543,Z621⟩,⟨Z1499,Z5109,Z1499,Z1499⟩,⟨(R u123 Z2223 123),(R (R Z6076 u6 6) u70 70),(R u123 Z2223 123),(R u123 Z2223 123)⟩,⟨Z3235,(R (R Z6900 u6 6) u70 70),Z3235,Z3235⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4390,Z7747,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1640 32),Z5280,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R Z2345 u110 110),Z6362,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3462,(R (R Z7013 u6 6) u70 70),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z160,Z3739,Z7298,Z160⟩,⟨(R u21 Z1163 21),Z4694,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z1901,Z5579,Z1901,Z1901⟩,⟨(R u116 (R Z2675 u115 115) 116),(R Z6686 u118 118),(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩⟩,⟨⟨(R u74 Z496 74),Z4006,Z7435,(R u74 Z496 74)⟩,⟨Z1374,Z4927,Z1374,Z1374⟩,⟨(R u112 Z2065 112),Z5870,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z3075 u59 59),Z6809,(R Z3075 u59 59),(R Z3075 u59 59)⟩⟩,⟨⟨Z648,Z4214,Z7596,Z648⟩,⟨(R u32 Z1530 32),Z5147,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2248 48),Z6113,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3319,(R (R Z6937 u6 6) u70 70),Z3319,Z3319⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4454,(R (R Z7787 u118 118) u119 119),(R (R Z908 u17 17) u50 50)⟩,⟨(R u96 Z1657 96),Z5417,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2405 48),Z6414,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3517,Z7058,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3828,Z7322,(R Z192 u67 67)⟩,⟨(R u32 Z1210 32),Z4738,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1930,Z5693,Z1930,Z1930⟩,⟨(R u51 Z2793 51),(R (R Z6718 u6 6) u70 70),(R u51 Z2793 51),(R u51 Z2793 51)⟩⟩,⟨⟨Z517,Z4058,Z7467,Z517⟩,⟨(R u123 Z1405 123),Z5042,(R u123 Z1405 123),(R u123 Z1405 123)⟩,⟨(R (R Z2133 u73 73) u121 121),Z5998,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨(R (R Z3131 u53 53) u57 57),Z6845,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R Z695 u6 6),Z4260,(R Z7627 u119 119),(R Z695 u6 6)⟩,⟨Z1572,Z5203,Z1572,Z1572⟩,⟨(R u112 Z2285 112),Z6160,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3384,(R (R Z6961 u6 6) u70 70),Z3384,Z3384⟩⟩,⟨⟨(R u51 Z955 51),Z4512,(R Z7826 u118 118),(R u51 Z955 51)⟩,⟨Z1749,Z5439,Z1749,Z1749⟩,⟨(R u112 Z2437 112),Z6500,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3575,Z7085,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3656,(R Z7124 u119 119),(R u65 Z29 65)⟩,⟨(R u116 Z1031 116),Z4582,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R (R Z1815 u67 67) u115 115),Z5480,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2482 112),Z6572,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z329,Z3873,(R Z7365 u118 118),Z329⟩,⟨(R (R Z1275 u9 9) u17 17),Z4777,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2002,Z5792,Z2002,Z2002⟩,⟨Z2965,Z6745,Z2965,Z2965⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4130,Z7523,(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1456 96),Z5083,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2183 u110 110),(R (R Z6050 u6 6) u70 70),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3182,(R (R Z6885 u6 6) u70 70),Z3182,Z3182⟩⟩,⟨⟨Z766,Z4338,(R (R Z7723 u118 118) u119 119),Z766⟩,⟨(R u96 Z1608 96),Z5253,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2333,Z6318,Z2333,Z2333⟩,⟨Z3443,(R (R (R Z6997 u6 6) u70 70) u119 119),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3703,Z7149,(R u1 Z92 1)⟩,⟨(R (R Z1143 u85 85) u118 118),Z4646,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R u116 Z1856 116),Z5508,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u113 Z2558 113),(R Z6614 u119 119),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z377 u6 6),Z3978,Z7403,(R Z377 u6 6)⟩,⟨Z1340,Z4908,Z1340,Z1340⟩,⟨(R u48 Z2035 48),Z5833,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2997 u121 121),Z6793,(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨Z628,Z4182,(R (R Z7557 u118 118) u119 119),Z628⟩,⟨Z1511,Z5122,Z1511,Z1511⟩,⟨(R u123 Z2227 123),(R (R (R Z6086 u6 6) u70 70) u119 119),(R u123 Z2227 123),(R u123 Z2227 123)⟩,⟨(R u123 Z3256 123),(R (R Z6921 u6 6) u70 70),(R u123 Z3256 123),(R u123 Z3256 123)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4406,(R Z7762 u118 118),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1645 96),Z5298,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2351 48),Z6372,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3467,(R (R Z7019 u6 6) u70 70),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z178,Z3760,(R Z7303 u119 119),Z178⟩,⟨Z1180,Z4714,Z1180,Z1180⟩,⟨Z1911,Z5586,Z1911,Z1911⟩,⟨(R u116 (R Z2679 u115 115) 116),(R Z6692 u119 119),(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩⟩,⟨⟨(R u74 Z500 74),Z4022,Z7444,(R u74 Z500 74)⟩,⟨Z1389,Z4953,Z1389,Z1389⟩,⟨(R u112 Z2073 112),Z5951,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u123 Z3081 123),Z6815,(R u123 Z3081 123),(R u123 Z3081 123)⟩⟩,⟨⟨Z658,Z4222,Z7602,Z658⟩,⟨(R u32 Z1534 32),Z5163,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2255 48),Z6120,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3325,(R (R Z6945 u6 6) u70 70),Z3325,Z3325⟩⟩,⟨⟨Z930,Z4470,(R Z7793 u119 119),Z930⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5423,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2409 48),Z6422,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3525,(R Z7064 u119 119),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3842,(R Z7328 u119 119),(R u1 Z207 1)⟩,⟨(R u32 Z1218 32),Z4751,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z1950 u6 6),Z5712,(R Z1950 u6 6),(R Z1950 u6 6)⟩,⟨Z2797,(R (R Z6723 u6 6) u70 70),Z2797,Z2797⟩⟩,⟨⟨Z529,Z4068,(R (R Z7479 u118 118) u119 119),Z529⟩,⟨(R u32 Z1414 32),Z5057,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2138,Z6018,Z2138,Z2138⟩,⟨Z3139,(R Z6851 u118 118),Z3139,Z3139⟩⟩,⟨⟨Z724,Z4274,Z7689,Z724⟩,⟨(R u32 Z1576 32),Z5213,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2295,Z6255,Z2295,Z2295⟩,⟨Z3392,(R (R (R Z6966 u6 6) u70 70) u118 118),Z3392,Z3392⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4526,(R (R Z7845 u118 118) u119 119),(R (R Z985 u67 67) u115 115)⟩,⟨Z1757,Z5453,Z1757,Z1757⟩,⟨(R u48 Z2458 48),(R Z6517 u119 119),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3613,(R Z7090 u118 118),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3665,Z7130,(R u1 Z38 1)⟩,⟨(R u21 Z1044 21),Z4598,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1840,Z5487,Z1840,Z1840⟩,⟨(R u112 (R Z2487 u110 110) 112),(R Z6585 u119 119),(R u112 (R Z2487 u110 110) 112),(R u112 (R Z2487 u110 110) 112)⟩⟩,⟨⟨Z336,Z3877,Z7370,Z336⟩,⟨Z1281,Z4802,Z1281,Z1281⟩,⟨Z2014,Z5807,Z2014,Z2014⟩,⟨(R (R Z2971 u50 50) u57 57),Z6768,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R Z591 u10 10),Z4148,Z7532,(R Z591 u10 10)⟩,⟨Z1472,Z5094,Z1472,Z1472⟩,⟨Z2202,(R (R Z6061 u6 6) u70 70),Z2202,Z2202⟩,⟨(R Z3207 u110 110),(R (R Z6890 u6 6) u70 70),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z772,Z4358,Z7733,Z772⟩,⟨(R u32 Z1629 32),Z5261,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2337,(R Z6336 u119 119),Z2337,Z2337⟩,⟨Z3449,(R (R Z7002 u6 6) u70 70),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3710,(R (R Z7163 u118 118) u119 119),(R u1 Z102 1)⟩,⟨(R (R Z1147 u70 70) u118 118),Z4662,(R (R Z1147 u70 70) u118 118),(R (R Z1147 u70 70) u118 118)⟩,⟨Z1866,Z5538,Z1866,Z1866⟩,⟨(R (R (R u51 Z2600 51) u52 52) u59 59),Z6628,(R (R (R u51 Z2600 51) u52 52) u59 59),(R (R (R u51 Z2600 51) u52 52) u59 59)⟩⟩,⟨⟨Z386,Z3986,Z7408,Z386⟩,⟨(R u74 Z1347 74),Z4913,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u48 Z2044 48),Z5849,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u123 Z3044 123),Z6798,(R u123 Z3044 123),(R u123 Z3044 123)⟩⟩,⟨⟨Z638,Z4194,Z7565,Z638⟩,⟨(R Z1516 u85 85),Z5139,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u123 Z2232 123),(R (R Z6090 u6 6) u70 70),(R u123 Z2232 123),(R u123 Z2232 123)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z6925 u6 6) u70 70),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z883,Z4422,(R Z7771 u118 118),Z883⟩,⟨(R u96 Z1649 96),Z5306,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2361 48),(R Z6385 u119 119),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3495,(R (R (R Z7030 u6 6) u70 70) u118 118),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z184,Z3764,Z7310,Z184⟩,⟨(R (R Z1197 u85 85) u119 119),Z4726,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨Z1919,Z5624,Z1919,Z1919⟩,⟨Z2748,(R Z6700 u119 119),Z2748,Z2748⟩⟩,⟨⟨(R u74 Z504 74),Z4034,Z7453,(R u74 Z504 74)⟩,⟨(R u123 Z1396 123),Z4958,(R u123 Z1396 123),(R u123 Z1396 123)⟩,⟨Z2083,Z5970,Z2083,Z2083⟩,⟨Z3105,Z6831,Z3105,Z3105⟩⟩,⟨⟨(R Z666 u73 73),Z4234,(R Z7608 u119 119),(R Z666 u73 73)⟩,⟨(R u96 Z1548 96),Z5184,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2266,Z6136,Z2266,Z2266⟩,⟨Z3331,(R (R Z6950 u6 6) u70 70),Z3331,Z3331⟩⟩,⟨⟨Z934,Z4484,Z7802,Z934⟩,⟨Z1725,Z5431,Z1725,Z1725⟩,⟨(R u112 Z2429 112),(R Z6433 u119 119),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3555,Z7073,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3859,Z7344,(R u65 Z231 65)⟩,⟨(R u96 Z1232 96),Z4759,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R (R Z1974 u70 70) u110 110) u118 118),Z5728,(R (R (R Z1974 u70 70) u110 110) u118 118),(R (R (R Z1974 u70 70) u110 110) u118 118)⟩,⟨Z2807,(R (R Z6728 u6 6) u70 70),Z2807,Z2807⟩⟩,⟨⟨(R Z533 u9 9),Z4080,Z7492,(R Z533 u9 9)⟩,⟨(R u32 Z1424 32),Z5062,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2153,(R (R Z6030 u6 6) u70 70),Z2153,Z2153⟩,⟨Z3146,Z6856,Z3146,Z3146⟩⟩,⟨⟨Z738,Z4294,Z7696,Z738⟩,⟨(R u32 Z1580 32),Z5218,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2304,Z6282,Z2304,Z2304⟩,⟨Z3397,(R (R Z6982 u6 6) u70 70),Z3397,Z3397⟩⟩,⟨⟨Z990,Z4538,Z990,Z990⟩,⟨Z1762,Z5457,Z1762,Z1762⟩,⟨(R u48 Z2462 48),Z6532,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3617,Z7097,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3672,Z7137,(R u65 Z64 65)⟩,⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z4614,(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨Z1846,Z5493,Z1846,Z1846⟩,⟨(R u113 Z2517 113),Z6592,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z347 u67 67),Z3881,Z7382,(R Z347 u67 67)⟩,⟨Z1307,Z4854,Z1307,Z1307⟩,⟨(R Z2024 u119 119),Z5813,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z2988,(R Z6774 u118 118),Z2988,Z2988⟩⟩,⟨⟨(R u74 Z605 74),Z4158,Z7538,(R u74 Z605 74)⟩,⟨(R u21 Z1484 21),Z5100,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R Z2212 u59 59),(R (R Z6065 u6 6) u70 70),(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨Z3225,(R (R Z6894 u6 6) u70 70),Z3225,Z3225⟩⟩,⟨⟨Z777,Z4374,Z7740,Z777⟩,⟨(R u32 Z1636 32),Z5265,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2341,Z6349,Z2341,Z2341⟩,⟨Z3455,(R (R Z7008 u6 6) u70 70),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z146,Z3719,Z7171,Z146⟩,⟨(R u21 Z1152 21),Z4678,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R (R Z1896 u33 33) u53 53),Z5557,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u116 Z2671 116),Z6644,(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨(R Z401 u70 70),Z3994,Z7416,(R Z401 u70 70)⟩,⟨Z1360,Z4920,Z1360,Z1360⟩,⟨(R u48 Z2050 48),Z5864,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u123 (R Z3050 u115 115) 123),Z6803,(R u123 (R Z3050 u115 115) 123),(R u123 (R Z3050 u115 115) 123)⟩⟩,⟨⟨(R Z643 u9 9),Z4204,(R Z7584 u119 119),(R Z643 u9 9)⟩,⟨(R u32 Z1520 32),Z5143,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2237,Z6108,Z2237,Z2237⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z6932 u6 6) u70 70),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z900,Z4438,(R Z7777 u118 118),Z900⟩,⟨(R u96 Z1653 96),Z5314,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2401,Z6400,Z2401,Z2401⟩,⟨Z3510,Z7053,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3816,(R Z7316 u119 119),(R Z188 u67 67)⟩,⟨Z1201,Z4734,Z1201,Z1201⟩,⟨Z1924,Z5658,Z1924,Z1924⟩,⟨(R (R Z2756 u50 50) u53 53),(R (R Z6713 u6 6) u70 70),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4050,Z7458,(R u74 (R Z508 u73 73) 74)⟩,⟨(R u123 Z1401 123),Z4996,(R u123 Z1401 123),(R u123 Z1401 123)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5994,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3121,Z6840,Z3121,Z3121⟩⟩,⟨⟨Z671,Z4246,Z7617,Z671⟩,⟨(R u96 Z1558 96),Z5192,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2275 112),(R Z6153 u119 119),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3339,(R (R (R Z6955 u6 6) u70 70) u119 119),Z3339,Z3339⟩⟩,⟨⟨(R u51 Z943 51),Z4498,(R Z7812 u119 119),(R u51 Z943 51)⟩,⟨(R Z1734 u33 33),Z5435,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u112 Z2433 112),Z6448,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3561,(R Z7078 u119 119),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z300,Z3863,Z7353,Z300⟩,⟨(R u96 Z1241 96),Z4763,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1988,Z5743,Z1988,Z1988⟩,⟨(R Z2865 u52 52),Z6735,(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z544,Z4094,Z7498,Z544⟩,⟨(R u32 Z1431 32),Z5066,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u74 Z2166 74),(R (R Z6040 u6 6) u70 70),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R Z3153 u121 121),(R Z6865 u119 119),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨Z747,Z4310,(R Z7701 u119 119),Z747⟩,⟨(R u96 Z1600 96),Z5224,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2312,Z6298,Z2312,Z2312⟩,⟨Z3427,(R (R (R Z6987 u6 6) u70 70) u118 118),Z3427,Z3427⟩⟩,⟨⟨Z1018,Z4554,Z1018,Z1018⟩,⟨(R u51 Z1773 51),Z5461,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u48 Z2467 48),Z6544,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3632,(R Z7102 u118 118),Z3632,Z3632⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38812 ok38812)
