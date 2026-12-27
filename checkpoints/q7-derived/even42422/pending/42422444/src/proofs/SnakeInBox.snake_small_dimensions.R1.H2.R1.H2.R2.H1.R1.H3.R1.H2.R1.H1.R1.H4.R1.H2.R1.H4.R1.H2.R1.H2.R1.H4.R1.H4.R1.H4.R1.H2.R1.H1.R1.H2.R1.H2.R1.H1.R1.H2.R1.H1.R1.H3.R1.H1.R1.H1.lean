import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s34009 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342663) (lf 9002893895968383074326) (lf 57349)) (node (lf 1368103) (lf 981884785264377910) (lf 1368103) (lf 1368103)) (node (lf 12027664488512367419398) (lf 819741999371829278) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 860199) (lf 137449758998578) (lf 860199) (lf 860199))) (node (node (lf 13624254603) (lf 3375485) (lf 135254024044626) (lf 13624254603)) (node (lf 7583703057) (lf 1144052856904466556) (lf 7583703057) (lf 7583703057)) (node (lf 100948774286038799349235726) (lf 9372026949020989390894) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9298276040563618382004) (lf 6124958618387998687240) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 114908697059469) (lf 954870333587488792) (lf 115455700910130) (lf 114908697059469)) (node (lf 8120639543) (lf 7526983234382605828120) (lf 8120639543) (lf 8120639543)) (node (lf 102762974726248130400518164) (lf 17247830049) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 139105067245757) (lf 81373390077966) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1253401) (lf 918841537642201128) (lf 1253401) (lf 1253401)) (node (lf 12819325103) (lf 7822194192156302082076) (lf 12819325103) (lf 12819325103)) (node (lf 137453652033738) (lf 141297177133076) (lf 137453652033738) (lf 137453652033738)) (node (lf 3490073) (lf 7748380189865518874644) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1409392645) (lf 3162451) (lf 82470620692502) (lf 1409392645)) (node (lf 97318121824393) (lf 1144016570873266234) (lf 97318121824393) (lf 97318121824393)) (node (lf 119310502125705) (lf 7822320294045380313118) (lf 119310502125705) (lf 119310502125705)) (node (lf 68726792233005) (lf 945864784204152902) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 112709673787525) (lf 734172510832263184) (lf 91266444836902) (lf 112709673787525)) (node (lf 1482805) (lf 7600761199080276983824) (lf 1482805) (lf 1482805)) (node (lf 122609439662223) (lf 9372062982216054931510) (lf 122609439662223) (lf 122609439662223)) (node (lf 136356019716278) (lf 9127215112) (lf 136356019716278) (lf 136356019716278))) (node (node (lf 29139004497941) (lf 819744752848519196) (lf 9002956971651933814852) (lf 29139004497941)) (node (lf 16711622809) (lf 7379472332187444281368) (lf 16711622809) (lf 16711622809)) (node (lf 48934106488855) (lf 141296371826696) (lf 48934106488855) (lf 48934106488855)) (node (lf 2105473) (lf 115458251046926) (lf 2105473) (lf 2105473))) (node (node (lf 7969822190145161576596) (lf 900827139401121836) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 96718788214909369626001440) (lf 8855274910680699322396) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523604055) (lf 141297311350806) (lf 8523604055) (lf 8523604055)) (node (lf 3522847) (lf 9076680871163843870740) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2617434119) (lf 3375457) (lf 13153894450) (lf 2617434119)) (node (lf 7315234829) (lf 954875284275494988) (lf 7315234829) (lf 7315234829)) (node (lf 113813212455051) (lf 7379508369780556333096) (lf 113813212455051) (lf 113813212455051)) (node (lf 62129722695761) (lf 1157560357721391178) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 43432789811215) (lf 954852740864573456) (lf 909818391173873702) (lf 43432789811215)) (node (lf 1499191) (lf 7379472327789397770256) (lf 1499191) (lf 1499191)) (node (lf 14027448521) (lf 9298239979323086733370) (lf 14027448521) (lf 14027448521)) (node (lf 1153058410315055288) (lf 9224119709167897591816) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 99516071190661) (lf 783715955963707422) (lf 1126010965705195594) (lf 99516071190661)) (node (lf 4094124085) (lf 7527109335172172431384) (lf 4094124085) (lf 4094124085)) (node (lf 5973385289) (lf 1157540562351046668) (lf 5973385289) (lf 5973385289)) (node (lf 3285391) (lf 7748542316153569624078) (lf 3285391) (lf 3285391))) (node (node (lf 103914386137229) (lf 927837191689322542) (lf 103914386137229) (lf 103914386137229)) (node (lf 9445588753034933305504) (lf 6346436652957855711262) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1056861) (lf 13288874054) (lf 1056861) (lf 1056861)) (node (lf 3506477) (lf 91269531746326) (lf 3506477) (lf 3506477)))) (node (node (node (lf 79791760605869319544422404) (lf 3178869) (lf 111063962566726) (lf 79791760605869319544422404)) (node (lf 11879702671) (lf 119857706909782) (lf 11879702671) (lf 11879702671)) (node (lf 59928551710733) (lf 810742496698466348) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727329169461) (lf 137449758998632) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 783713206245908618) (lf 774708756306296856) (lf 891820483057057842) (lf 783713206245908618)) (node (lf 101717107859607) (lf 6420169582758764707864) (lf 101717107859607) (lf 101717107859607)) (node (lf 1089990970819895490) (lf 9372026969911710318676) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 140204578660539) (lf 108861046964236) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 47830836371463) (lf 981891931754414110) (lf 47830836371463) (lf 47830836371463)) (node (lf 16980091061) (lf 7526983236581629083676) (lf 16980091061) (lf 16980091061)) (node (lf 6376087635) (lf 945844441963970574) (lf 6376087635) (lf 6376087635)) (node (lf 3375377) (lf 9076473705580984451092) (lf 3375377) (lf 3375377))) (node (node (lf 122608365592727) (lf 954870335466537012) (lf 122608365592727) (lf 122608365592727)) (node (lf 125908377215173) (lf 7822194193255813709854) (lf 125908377215173) (lf 125908377215173)) (node (lf 1153043564894748832) (lf 1157536166049300518) (lf 1153043564894748832) (lf 1153043564894748832)) (node (lf 3350935) (lf 747680008763654166) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335429) (lf 3162443) (lf 891795196571336726) (lf 1335429)) (node (lf 10846928735012546469894) (lf 1144014371850010678) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 13826056386) (lf 9371765731446508404766) (lf 13826056386) (lf 13826056386)) (node (lf 8121098345) (lf 1157533969039278148) (lf 8121098345) (lf 8121098345))) (node (node (lf 24740957921293) (lf 3473789) (lf 16509747304) (lf 24740957921293)) (node (lf 16174686383) (lf 6346364587667236257808) (lf 16174686383) (lf 16174686383)) (node (lf 14027448523) (lf 8043618184630142189620) (lf 14027448523) (lf 14027448523)) (node (lf 2023543) (lf 7748299118475156291592) (lf 2023543) (lf 2023543))) (node (node (lf 97316510998665) (lf 1080953530968047640) (lf 137447141605426) (lf 97316510998665)) (node (lf 3825541145) (lf 8043492068447412797464) (lf 3825541145) (lf 3825541145)) (node (lf 134704470319301) (lf 725160912994074632) (lf 134704470319301) (lf 134704470319301)) (node (lf 14093889002893577470046) (lf 6124994650483552600078) (lf 14093889002893577470046) (lf 14093889002893577470046))) (node (node (lf 84628054252200188107210760) (lf 92369916182568) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819292319) (lf 6862999529118679597084) (lf 12819292319) (lf 12819292319)) (node (lf 6241869853) (lf 1107974028952256532) (lf 6241869853) (lf 6241869853)) (node (lf 3277083) (lf 9076545763175022510100) (lf 3277083) (lf 3277083)))) (node (node (node (lf 10000343173) (lf 3293523) (lf 9076897045045469675542) (lf 10000343173)) (node (lf 96768366002312) (lf 954873083104755784) (lf 96768366002312) (lf 96768366002312)) (node (lf 7969930299079227113608) (lf 9298059819944828796958) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 17114734799) (lf 108860309078086) (lf 17114734799) (lf 17114734799))) (node (node (lf 95118293049477) (lf 756694357259911184) (lf 7453367402570055188518) (lf 95118293049477)) (node (lf 11363464596172608782356) (lf 9150287701274697891856) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 1712209) (lf 9150485882748046737466) (lf 1712209) (lf 1712209)) (node (lf 66528440393833) (lf 115457848393736) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 46731190509573) (lf 918823944650850332) (lf 1107993268392362052) (lf 46731190509573)) (node (lf 8254906427) (lf 774702704563159064) (lf 8254906427) (lf 8254906427)) (node (lf 65426781003799) (lf 725160913262510092) (lf 65426781003799) (lf 65426781003799)) (node (lf 1056881) (lf 135249460641806) (lf 1056881) (lf 1056881))) (node (node (lf 6107160605) (lf 94568939438124) (lf 6107160605) (lf 6107160605)) (node (lf 1564833) (lf 7527172387765978988572) (lf 1564833) (lf 1564833)) (node (lf 8523603999) (lf 1157560354231730198) (lf 8523603999) (lf 8523603999)) (node (lf 3424553) (lf 891794097328144404) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13745036271623) (lf 3490145) (lf 852018) (lf 13745036271623)) (node (lf 11812577420) (lf 1080976071694614604) (lf 11812577420) (lf 11812577420)) (node (lf 129207314800843) (lf 8043618178033072422952) (lf 129207314800843) (lf 129207314800843)) (node (lf 16174948529) (lf 115459526328402) (lf 16174948529) (lf 16174948529))) (node (node (lf 9961448981879765196806) (lf 981874338628845584) (lf 9224281855247157641254) (lf 9961448981879765196806)) (node (lf 31339772698647) (lf 9371720687753653223440) (lf 31339772698647) (lf 31339772698647)) (node (lf 16174948557) (lf 9372080998813587701818) (lf 16174948557) (lf 16174948557)) (node (lf 69827377979451) (lf 1107960283043086344) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 6641530511650192507012) (lf 819744752982736926) (lf 9076897078030818508882) (lf 6641530511650192507012)) (node (lf 4094074925) (lf 7822320290746845429784) (lf 4094074925) (lf 4094074925)) (node (lf 5973286937) (lf 1098966829160628236) (lf 5973286937) (lf 5973286937)) (node (lf 3350935) (lf 9224281842053018107918) (lf 3350935) (lf 3350935))) (node (node (lf 846764701413179532) (lf 981880387217866798) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1728707) (lf 7379454321087469649950) (lf 1728707) (lf 1728707)) (node (lf 729121) (lf 14094180434) (lf 729121) (lf 729121)) (node (lf 3522863) (lf 111060741341206) (lf 3522863) (lf 3522863)))) (node (node (node (lf 92919001325701) (lf 3408249) (lf 134153707094086) (lf 92919001325701)) (node (lf 12819226767) (lf 138549404860502) (lf 12819226767) (lf 12819226767)) (node (lf 114912724082885) (lf 8043618180232095678508) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104664576213) (lf 1108019659557224564) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 927837191354310794) (lf 810737553325326360) (lf 107759387836466) (lf 927837191354310794)) (node (lf 135802505322663) (lf 7526974227183351070744) (lf 135802505322663) (lf 135802505322663)) (node (lf 1089990970752647314) (lf 1144052852273938518) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 9372081034555501002938) (lf 9396125708) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 10256777031044749778950) (lf 1144003926154002462) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 1564735) (lf 8043492070646436053020) (lf 1564735) (lf 1564735)) (node (lf 6107586635) (lf 1125988427059118094) (lf 6107586635) (lf 6107586635)) (node (lf 3490065) (lf 108861583835156) (lf 3490065) (lf 3490065))) (node (node (lf 999903581619609742) (lf 1116991674574110772) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 7822338331541218279556) (lf 7379481342685233922078) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876131) (lf 91268123000870) (lf 1876131) (lf 1876131)) (node (lf 3473729) (lf 891795194289471510) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1597579) (lf 3293515) (lf 909809595080851478) (lf 1597579)) (node (lf 100067236438178) (lf 918836589504331834) (lf 100067236438178) (lf 100067236438178)) (node (lf 57729259986953) (lf 7822257243650597011486) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129453998121) (lf 141300398358596) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 42334217805837) (lf 3383707) (lf 16778215532) (lf 42334217805837)) (node (lf 11879653521) (lf 8043465042451602014224) (lf 11879653521) (lf 11879653521)) (node (lf 14027448463) (lf 8043618185729653817398) (lf 14027448463) (lf 14027448463)) (node (lf 66528440148023) (lf 6124994647185017716744) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 7674638256168252850312) (lf 1144003925751349272) (lf 1126035154961088562) (lf 7674638256168252850312)) (node (lf 12416639145) (lf 9371657641756916432920) (lf 12416639145) (lf 12416639145)) (node (lf 119311307415701) (lf 9127075848) (lf 119311307415701) (lf 119311307415701)) (node (lf 14093889002893308837950) (lf 7453160223793056235534) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 119307280507029) (lf 1134999476013858856) (lf 119307280507029) (lf 119307280507029)) (node (lf 17114325151) (lf 6863008536317934354460) (lf 17114325151) (lf 17114325151)) (node (lf 8389369933) (lf 10805755926) (lf 8389369933) (lf 8389369933)) (node (lf 3391773) (lf 81370840186900) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221666949) (lf 3539285) (lf 108862791794726) (lf 13221666949)) (node (lf 3959808045) (lf 981894680869027912) (lf 3959808045) (lf 3959808045)) (node (lf 972891882211803272) (lf 8043735266125826129950) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 17114685615) (lf 1157560357452955718) (lf 17114685615) (lf 17114685615))) (node (node (lf 6346382602072256233604) (lf 810737552788455440) (lf 9076680881059448520742) (lf 6346382602072256233604)) (node (lf 134702591025301) (lf 6862900443329807499280) (lf 134702591025301) (lf 134702591025301)) (node (lf 5436465169) (lf 9371873833230728282170) (lf 5436465169) (lf 5436465169)) (node (lf 113643749955257345633878072) (lf 135249057988616) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 86321931657363) (lf 89620667351068) (lf 9076743949046417866822) (lf 86321931657363)) (node (lf 1007675) (lf 6862972505321892069400) (lf 1007675) (lf 1007675)) (node (lf 103366625961301253300994070) (lf 10805673996) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2105585) (lf 9224119712466432475150) (lf 2105585) (lf 2105585))) (node (node (lf 155037179789340) (lf 1135001675037114412) (lf 155037179789340) (lf 155037179789340)) (node (lf 1548449) (lf 8043735265026314502172) (lf 1548449) (lf 1548449)) (node (lf 17114587343) (lf 11141128230) (lf 17114587343) (lf 17114587343)) (node (lf 3195179) (lf 909808495837659156) (lf 3195179) (lf 3195179)))) (node (node (node (lf 40133315338245) (lf 3285391) (lf 108864805060676) (lf 40133315338245)) (node (lf 1433647) (lf 113262784593998) (lf 1433647) (lf 1433647)) (node (lf 8634004080183119200394) (lf 9371864816135868874792) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16443662547) (lf 1157560358258262098) (lf 16443662547) (lf 16443662547))) (node (node (lf 96216999387275) (lf 1134996725959720976) (lf 9076743931454231822374) (lf 96216999387275)) (node (lf 30239992635415) (lf 7527172381168909221904) (lf 30239992635415) (lf 30239992635415)) (node (lf 16174948497) (lf 9371900864724097204300) (lf 16174948497) (lf 16174948497)) (node (lf 1702428837122097210) (lf 78074720927756) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 7822230220957683957892) (lf 900827138461597726) (lf 1108019656671527016) (lf 7822230220957683957892)) (node (lf 8389107757) (lf 9372026936926361485336) (lf 8389107757) (lf 8389107757)) (node (lf 14564368537) (lf 9529729038) (lf 14564368537) (lf 14564368537)) (node (lf 3514795) (lf 1125977980356362254) (lf 3514795) (lf 3514795))) (node (node (lf 6375596055) (lf 819754099167117364) (lf 6375596055) (lf 6375596055)) (node (lf 46734143692805) (lf 8043537107742221467678) (lf 46734143692805) (lf 46734143692805)) (node (lf 1827025) (lf 1319020) (lf 1827025) (lf 1827025)) (node (lf 3277107) (lf 134150485868566) (lf 3277107) (lf 3277107)))) (node (node (node (lf 110511187435657) (lf 3506553) (lf 13556842570) (lf 110511187435657)) (node (lf 3288719401) (lf 1080983770423492698) (lf 3288719401) (lf 3288719401)) (node (lf 936861435992506508) (lf 9371900847131911159852) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 139104933028021) (lf 76974940848136) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 44531361898505) (lf 878304192119652376) (lf 945864778902454322) (lf 44531361898505)) (node (lf 1107989974287311014) (lf 8855139800492854706200) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 51132995625029) (lf 9372063002007264231514) (lf 51132995625029) (lf 51132995625029)) (node (lf 2072701) (lf 747674507313201164) (lf 2072701) (lf 2072701))) (node (node (lf 100615582834835) (lf 878300894658461736) (lf 100615582834835) (lf 100615582834835)) (node (lf 8523341883) (lf 9371657643955939688476) (lf 8523341883) (lf 8523341883)) (node (lf 122610245066955) (lf 747686058761961492) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211543) (lf 9932996628) (lf 3211543) (lf 3211543))) (node (node (lf 270365) (lf 837769597188259894) (lf 270365) (lf 270365)) (node (lf 1630279) (lf 6862999530218191224862) (lf 1630279) (lf 1630279)) (node (lf 1990851) (lf 107762944606258) (lf 1990851) (lf 1990851)) (node (lf 3178821) (lf 82470620250134) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1089541) (lf 3490125) (lf 945838392368316438) (lf 1089541)) (node (lf 10920724719606218145800) (lf 981886984287633466) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 114912455614661) (lf 9150422816960100646942) (lf 114912455614661) (lf 114912455614661)) (node (lf 16846250187) (lf 1098986072023400516) (lf 16846250187) (lf 16846250187))) (node (node (lf 112709673787531) (lf 3506559) (lf 882796790993535014) (lf 112709673787531)) (node (lf 1378133375436881971) (lf 6420169578360718196752) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 14966972619) (lf 9371873831031705026614) (lf 14966972619) (lf 14966972619)) (node (lf 7986667575) (lf 7453160220494521352200) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161207443) (lf 878294296783290396) (lf 9224263857341322543172) (lf 14161207443)) (node (lf 12416622745) (lf 7379454317788934766616) (lf 12416622745) (lf 12416622745)) (node (lf 1098997070630109332) (lf 1157532865501102088) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 17114816703) (lf 9529868302) (lf 17114816703) (lf 17114816703))) (node (node (lf 101715094446217) (lf 810742501865848876) (lf 101715094446217) (lf 101715094446217)) (node (lf 1056831) (lf 7600896313666168111132) (lf 1056831) (lf 1056831)) (node (lf 6376087639) (lf 1157532866440626198) (lf 6376087639) (lf 6376087639)) (node (lf 3359007) (lf 1125981278890770452) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764803079) (lf 3490135) (lf 11140956198) (lf 4764803079)) (node (lf 19998916654) (lf 1144024267454660680) (lf 19998916654) (lf 19998916654)) (node (lf 181424653697099) (lf 9298140884738121613342) (lf 181424653697099) (lf 181424653697099)) (node (lf 131957100495022) (lf 111057922768929) (lf 131957100495022) (lf 131957100495022))) (node (node (lf 7527046286980775231620) (lf 900827137522073616) (lf 9002902911963730853926) (lf 7527046286980775231620)) (node (lf 1098981675520925844) (lf 8043492064049366286352) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 7583965257) (lf 8855419042361449857082) (lf 7583965257) (lf 7583965257)) (node (lf 136905641107641) (lf 7305658325498614562824) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 117108525670547) (lf 1144003926019784732) (lf 1107994367903989830) (lf 117108525670547)) (node (lf 137451705696443) (lf 8043591147639215128600) (lf 137451705696443) (lf 137451705696443)) (node (lf 5973401685) (lf 76974471397388) (lf 5973401685) (lf 5973401685)) (node (lf 3219847) (lf 1107963581577969678) (lf 3219847) (lf 3219847))) (node (node (lf 4093878293) (lf 837765199141748782) (lf 4093878293) (lf 4093878293)) (node (lf 2105529) (lf 9371927859933582409756) (lf 2105529) (lf 2105529)) (node (lf 778321) (lf 13153894433) (lf 778321) (lf 778321)) (node (lf 3326251) (lf 1098959680724336660) (lf 3326251) (lf 3326251)))) (node (node (node (lf 40134926016521) (lf 3457393) (lf 13154222148) (lf 40134926016521)) (node (lf 3154436111) (lf 116559171993684) (lf 3154436111) (lf 3154436111)) (node (lf 59928820162635) (lf 9372080988917983051816) (lf 59928820162635) (lf 59928820162635)) (node (lf 2007157) (lf 141303619682408) (lf 2007157) (lf 2007157))) (node (node (lf 113811198713999) (lf 734173610880778264) (lf 1107976775717945382) (lf 113811198713999)) (node (lf 65425170161687) (lf 9372080975723843518480) (lf 65425170161687) (lf 65425170161687)) (node (lf 185823505580115) (lf 9298276018015710412876) (lf 185823505580115) (lf 185823505580115)) (node (lf 140204713140411) (lf 82472767504396) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 30238650343447) (lf 954852741804097566) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685107357) (lf 6420178592157042720796) (lf 12685107357) (lf 12685107357)) (node (lf 1117012018828214424) (lf 88520215904270) (lf 1117012018828214424) (lf 1117012018828214424)) (node (lf 3244301) (lf 7231799298206673846292) (lf 3244301) (lf 3244301))) (node (node (lf 34636696838159) (lf 918833290969448500) (lf 34636696838159) (lf 34636696838159)) (node (lf 1459212463588810756) (lf 6862963501421172195358) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 2105561) (lf 16778535034) (lf 2105561) (lf 2105561)) (node (lf 3424565) (lf 7231871356900223533078) (lf 3424565) (lf 3424565)))) (node (node (node (lf 900803498022609028) (lf 3244411) (lf 137452510462026) (lf 900803498022609028)) (node (lf 3288702993) (lf 1144046257687216240) (lf 3288702993) (lf 3288702993)) (node (lf 1695823) (lf 9372062976718496792620) (lf 1695823) (lf 1695823)) (node (lf 139104664461493) (lf 630578721870413832) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 82209907429036952849072140) (lf 918841536568459288) (lf 1126008766681628722) (lf 82209907429036952849072140)) (node (lf 1515577) (lf 6641539518842936737816) (lf 1515577) (lf 1515577)) (node (lf 64327135158293) (lf 9372081032898448162936) (lf 64327135158293) (lf 64327135158293)) (node (lf 114852675792889672658419772) (lf 891789699281633292) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 86871620378770) (lf 878304193193394216) (lf 86871620378770) (lf 86871620378770)) (node (lf 4228243487) (lf 8043537106642709839900) (lf 4228243487) (lf 4228243487)) (node (lf 1126021967331868874) (lf 891801246838079508) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3375385) (lf 747678905359712276) (lf 3375385) (lf 3375385))) (node (node (lf 1319069) (lf 927841589735833654) (lf 1319069) (lf 1319069)) (node (lf 4899528711) (lf 8043591150937750011934) (lf 4899528711) (lf 4899528711)) (node (lf 16443547845) (lf 115454224252961) (lf 16443547845) (lf 16443547845)) (node (lf 3211591) (lf 7305793441184017317910) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 17314136068) (lf 3457353) (lf 9076680872263355498518) (lf 17314136068)) (node (lf 30239724216359) (lf 1080963977066709046) (lf 30239724216359) (lf 30239724216359)) (node (lf 113263121064130) (lf 8043600158137004769310) (lf 113263121064130) (lf 113263121064130)) (node (lf 974919) (lf 141304022384690) (lf 974919) (lf 974919))) (node (node (lf 13624270987) (lf 3391869) (lf 137453047332946) (lf 13624270987)) (node (lf 11879702701) (lf 5756068777307456864272) (lf 11879702701) (lf 11879702701)) (node (lf 12322848423588720623630) (lf 9371765743541136310324) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 9150688575524852891828) (lf 639585920856735752) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 97316511015049) (lf 89620398915608) (lf 1108000964973576242) (lf 97316511015049)) (node (lf 3825639465) (lf 7600770210677578252312) (lf 3825639465) (lf 3825639465)) (node (lf 119311307530437) (lf 17247862817) (lf 119311307530437) (lf 119311307530437)) (node (lf 140754468946108) (lf 6124985643284297842702) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 13745439023113) (lf 927833893154439208) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819325087) (lf 9371720694350722990108) (lf 12819325087) (lf 12819325087)) (node (lf 6241869909) (lf 1098959680723755028) (lf 6241869909) (lf 6241869909)) (node (lf 3522841) (lf 747678908983590932) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4630618117) (lf 3195219) (lf 1098960780235964438) (lf 4630618117)) (node (lf 101716168335497) (lf 918844286085726280) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912455598217) (lf 900806792664645662) (lf 114912455598217) (lf 114912455598217)) (node (lf 1639378441600868428) (lf 108862456528966) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 95118293082253) (lf 878287698908119056) (lf 1098969576328544294) (lf 95118293082253)) (node (lf 64325255864371) (lf 7822122127965194256400) (lf 64325255864371) (lf 64325255864371)) (node (lf 13893165199) (lf 9372080996614564446262) (lf 13893165199) (lf 13893165199)) (node (lf 139654621749430) (lf 107761266884616) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 46731190542357) (lf 837759151358033948) (lf 9076743947946906239044) (lf 46731190542357)) (node (lf 1531963) (lf 7527046284777389129752) (lf 1531963) (lf 1531963)) (node (lf 52232641470487) (lf 1098966828892192776) (lf 52232641470487) (lf 52232641470487)) (node (lf 1056895) (lf 9530310670) (lf 1056895) (lf 1056895))) (node (node (lf 7969822190145161576584) (lf 918828892922937388) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1564861) (lf 9150422815860589019164) (lf 1564861) (lf 1564861)) (node (lf 6376054815) (lf 88520753250326) (lf 6376054815) (lf 6376054815)) (node (lf 3260711) (lf 9224254823753788719124) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4764917767) (lf 3408225) (lf 13288128562) (lf 4764917767)) (node (lf 11068532865974057410572) (lf 112161125482572) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 129207314784459) (lf 7822230227550390878248) (lf 129207314784459) (lf 129207314784459)) (node (lf 13577380161132188794928) (lf 1157562556744679498) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 43433863553039) (lf 954870333050617872) (lf 909818391442309158) (lf 43433863553039)) (node (lf 31339772796967) (lf 7822194185559232315408) (lf 31339772796967) (lf 31339772796967)) (node (lf 16174948559) (lf 9372026955618059157562) (lf 16174948559) (lf 16174948559)) (node (lf 1153058410180837560) (lf 882780298319118344) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 117108257235077) (lf 878297595452440606) (lf 9224471026222716846154) (lf 117108257235077)) (node (lf 4094124077) (lf 7600896311467144855576) (lf 4094124077) (lf 4094124077)) (node (lf 8120901717) (lf 76974471839756) (lf 8120901717) (lf 8120901717)) (node (lf 3293443) (lf 909805197034340366) (lf 3293443) (lf 3293443))) (node (node (lf 87971467526284) (lf 954858789453594670) (lf 87971467526284) (lf 87971467526284)) (node (lf 1614019) (lf 6641584558137745408030) (lf 1614019) (lf 1614019)) (node (lf 761889) (lf 17248600134) (lf 761889) (lf 761889)) (node (lf 3359023) (lf 10066739222) (lf 3359023) (lf 3359023)))) (node (node (node (lf 84122371432581) (lf 3309941) (lf 115462009143366) (lf 84122371432581)) (node (lf 105015105872015) (lf 131952334995542) (lf 105015105872015) (lf 105015105872015)) (node (lf 44535388872717) (lf 8855256905078282829868) (lf 44535388872717) (lf 44535388872717)) (node (lf 1675405039931916340) (lf 141303619682412) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 927828394321764490) (lf 878296495538143256) (lf 909834881834975282) (lf 927828394321764490)) (node (lf 135802102669479) (lf 6641530511643681980440) (lf 135802102669479) (lf 135802102669479)) (node (lf 981901281160872082) (lf 9372081013107238862932) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 138004481663163) (lf 111060070252556) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 47832447049751) (lf 1080953531370700830) (lf 47832447049751) (lf 47832447049751)) (node (lf 12684992669) (lf 7600770212876601507868) (lf 12684992669) (lf 12684992669)) (node (lf 6376087627) (lf 88520216346638) (lf 6376087627) (lf 6376087627)) (node (lf 3408145) (lf 91269397528596) (lf 3408145) (lf 3408145))) (node (node (lf 855771900802154638) (lf 98966985949236) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 117111478853765) (lf 774706003098042398) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925349) (lf 945847192018108454) (lf 1925349) (lf 1925349)) (node (lf 3375425) (lf 9076545764274534137878) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1597573) (lf 3195211) (lf 9076689879462610255894) (lf 1597573)) (node (lf 100617059377319) (lf 1144021519950659638) (lf 100617059377319) (lf 100617059377319)) (node (lf 1646665) (lf 7379535385880762466334) (lf 1646665) (lf 1646665)) (node (lf 7584161865) (lf 909834887673495620) (lf 7584161865) (lf 7584161865))) (node (node (lf 42333143965709) (lf 3506557) (lf 16778215528) (lf 42333143965709)) (node (lf 11879686313) (lf 6420151563962208682000) (lf 11879686313) (lf 11879686313)) (node (lf 114912858300559) (lf 9371864822732938641460) (lf 114912858300559) (lf 114912858300559)) (node (lf 8523817079) (lf 9076464691784659927048) (lf 8523817079) (lf 8523817079))) (node (node (lf 114908697043081) (lf 1116982327987077144) (lf 135247849947186) (lf 114908697043081)) (node (lf 8120639529) (lf 8855148807692109463576) (lf 8120639529) (lf 8120639529)) (node (lf 117112149942421) (lf 1157506477221642248) (lf 117112149942421) (lf 117112149942421)) (node (lf 14093889002893577470014) (lf 675618012786769934) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 84628054252200188107194376) (lf 981877088682983464) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 17114325175) (lf 7822230220953321111580) (lf 17114325175) (lf 17114325175)) (node (lf 6241820749) (lf 1107966880851607572) (lf 6241820749) (lf 6241820749)) (node (lf 3293467) (lf 9224119715764967358484) (lf 3293467) (lf 3293467)))) (node (node (node (lf 13221568645) (lf 3342675) (lf 9224480004834669281302) (lf 13221568645)) (node (lf 101166412513416) (lf 954873085252239432) (lf 101166412513416) (lf 101166412513416)) (node (lf 936859236700815496) (lf 8043699237328807100446) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 17114734767) (lf 141300532609094) (lf 17114734767) (lf 17114734767))) (node (node (lf 112710479093893) (lf 878294295977984016) (lf 7748515307749944885286) (lf 112710479093893)) (node (lf 11363716799950966136882) (lf 9371648630159615164432) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 5436465229) (lf 8043699252721969889338) (lf 5436465229) (lf 5436465229)) (node (lf 66528306077785) (lf 9127657480) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 46732801187861) (lf 927831143905607708) (lf 7748542346939895201862) (lf 46732801187861)) (node (lf 483379) (lf 8043555118842196099096) (lf 483379) (lf 483379)) (node (lf 65427317907479) (lf 666609719321985036) (lf 65427317907479) (lf 65427317907479)) (node (lf 2105599) (lf 747675606824828942) (lf 2105599) (lf 2105599))) (node (node (lf 6107389981) (lf 981879287706239020) (lf 6107389981) (lf 6107389981)) (node (lf 2105535) (lf 7822320292945868685340) (lf 2105535) (lf 2105535)) (node (lf 14967070927) (lf 1125988427595989014) (lf 14967070927) (lf 14967070927)) (node (lf 3506473) (lf 9002902902068126203924) (lf 3506473) (lf 3506473)))) (node (node (node (lf 22541129293831) (lf 3514795) (lf 884786) (lf 22541129293831)) (node (lf 103365905588364) (lf 1117004868713644108) (lf 103365905588364) (lf 103365905588364)) (node (lf 120410416439435) (lf 9297996775047603634216) (lf 120410416439435) (lf 120410416439435)) (node (lf 140753663295664) (lf 141301337915474) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 9961593097067841052678) (lf 981891930814890000) (lf 945847188192903206) (lf 9961593097067841052678)) (node (lf 34638307680295) (lf 9371765723749927010320) (lf 34638307680295) (lf 34638307680295)) (node (lf 14027432081) (lf 9371864833728054919240) (lf 14027432081) (lf 14027432081)) (node (lf 68727731871803) (lf 891787499989942280) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 7822122132367603810436) (lf 837759151492251678) (lf 9224471030620763357266) (lf 7822122132367603810436)) (node (lf 4094074909) (lf 900803494129762328) (lf 4094074909) (lf 4094074909)) (node (lf 8120901657) (lf 1125988426924900364) (lf 8120901657) (lf 8120901657)) (node (lf 3416479) (lf 9002956941965119864846) (lf 3416479) (lf 3416479))) (node (node (lf 1302559) (lf 1116988376039227438) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 7527028273677414498334) (lf 1613893) (lf 1613893)) (node (lf 663585) (lf 1319016) (lf 663585) (lf 663585)) (node (lf 3162419) (lf 115458787917846) (lf 3162419) (lf 3162419)))) (node (node (node (lf 110511187370117) (lf 3424633) (lf 135253218738246) (lf 110511187370117)) (node (lf 855780697969049742) (lf 139648916504662) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 114912724082829) (lf 9371783753541599313964) (lf 114912724082829) (lf 114912724082829)) (node (lf 134706483601589) (lf 1126034058066739316) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1187857) (lf 878300893584719896) (lf 1107993268392067122) (lf 1187857)) (node (lf 135802505322647) (lf 7600761203478323494936) (lf 135802505322647) (lf 135802505322647)) (node (lf 1744981) (lf 9298239996915272777818) (lf 1744981) (lf 1744981)) (node (lf 9372081034554964132026) (lf 134149814779916) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10256777044238889312262) (lf 774711505823563816) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 4228341815) (lf 8855148809891132719132) (lf 4228341815) (lf 4228341815)) (node (lf 8255135827) (lf 1157562552718147598) (lf 8255135827) (lf 8255135827)) (node (lf 3522833) (lf 111060607123476) (lf 3522833) (lf 3522833))) (node (node (lf 8191210140627843072142) (lf 1135006073083625524) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8412634141899923931268) (lf 7527055295275178770462) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990891) (lf 141298385125414) (lf 1990891) (lf 1990891)) (node (lf 3506497) (lf 909809593067388950) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1335443) (lf 3342667) (lf 909809595349286934) (lf 1335443)) (node (lf 1384489) (lf 927843788759089210) (lf 1384489) (lf 1384489)) (node (lf 57729259970569) (lf 837756397881344030) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500509225) (lf 107762944933956) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 9887797121270329483268) (lf 3408255) (lf 135256305746036) (lf 9887797121270329483268)) (node (lf 16174686377) (lf 9297843639466133225488) (lf 16174686377) (lf 16174686377)) (node (lf 122609439695047) (lf 900819986804178998) (lf 122609439695047) (lf 122609439695047)) (node (lf 8523800663) (lf 675614714251886600) (lf 8523800663) (lf 8523800663))) (node (node (lf 7674638256168252833928) (lf 734173611149213724) (lf 7453376426261984362564) (lf 7674638256168252833928)) (node (lf 12416639129) (lf 6420223625954293252120) (lf 12416639129) (lf 12416639129)) (node (lf 134704470204565) (lf 10805641224) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114816759) (lf 9076473702282449567758) (lf 17114816759) (lf 17114816759))) (node (node (lf 101715094462601) (lf 1144006675268616232) (lf 101715094462601) (lf 101715094462601)) (node (lf 516153) (lf 8043600157037493141532) (lf 516153) (lf 516153)) (node (lf 6241755165) (lf 17248206870) (lf 6241755165) (lf 6241755165)) (node (lf 3440925) (lf 81371108622356) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1006706695) (lf 3359063) (lf 111061815083046) (lf 1006706695)) (node (lf 163831125229612) (lf 1080973872671359048) (lf 163831125229612) (lf 163831125229612)) (node (lf 1663051) (lf 981871586225864734) (lf 1663051) (lf 1663051)) (node (lf 17114456239) (lf 1126008769299300422) (lf 17114456239) (lf 17114456239))) (node (node (lf 7526974222789667537028) (lf 819744752043212816) (lf 7748524314949199642662) (lf 7526974222789667537028)) (node (lf 134702859460757) (lf 7379409277394614468624) (lf 134702859460757) (lf 134702859460757)) (node (lf 5436448841) (lf 8043735281518988918842) (lf 5436448841) (lf 5436448841)) (node (lf 136905775554777) (lf 137448081276936) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 99516071190675) (lf 981874339434151964) (lf 9224317901636362715206) (lf 99516071190675)) (node (lf 12752224443) (lf 8043564126041450856472) (lf 12752224443) (lf 12752224443)) (node (lf 103367511432038939215151126) (lf 17248124940) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3162371) (lf 882783596854001678) (lf 3162371) (lf 3162371))) (node (node (lf 155037179789342) (lf 1144008874291871788) (lf 155037179789342) (lf 155037179789342)) (node (lf 2105533) (lf 8855419025868775440412) (lf 2105533) (lf 2105533)) (node (lf 14966972575) (lf 409633) (lf 14966972575) (lf 14966972575)) (node (lf 3244331) (lf 9002920916466635718676) (lf 3244331) (lf 3244331)))) (node (node (node (lf 40133852209157) (lf 3375473) (lf 111063828348996) (lf 40133852209157)) (node (lf 3288719399) (lf 1080977171206242382) (lf 3288719399) (lf 3288719399)) (node (lf 8634058123378647646346) (lf 9298140890235679752232) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16846348531) (lf 1126015363751493665) (lf 16846348531) (lf 16846348531))) (node (node (lf 113809185431691) (lf 1144003925214478352) (lf 9224317884044176670758) (lf 113809185431691)) (node (lf 65424633258023) (lf 900799096083251216) (lf 65424633258023) (lf 65424633258023)) (node (lf 1728595) (lf 9371927886321861476428) (lf 1728595) (lf 1728595)) (node (lf 1702429936633724986) (lf 7305550241306580729868) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 7822230220957885309060) (lf 918823944785068062) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8389107741) (lf 9372080980121890029592) (lf 8389107741) (lf 8389107741)) (node (lf 16711885001) (lf 10805690382) (lf 16711885001) (lf 16711885001)) (node (lf 3547567) (lf 82473304375316) (lf 3547567) (lf 3547567))) (node (node (lf 4228112399) (lf 837768497676632116) (lf 4228112399) (lf 4228112399)) (node (lf 46734412128261) (lf 9150341752166807830558) (lf 46734412128261) (lf 46734412128261)) (node (lf 2105567) (lf 2105452) (lf 2105567) (lf 2105567)) (node (lf 3309875) (lf 135249997512726) (lf 3309875) (lf 3309875)))) (node (node (node (lf 110512261177481) (lf 3539321) (lf 13556875338) (lf 110512261177481)) (node (lf 3288719377) (lf 1144034163059310682) (lf 3288719377) (lf 3288719377)) (node (lf 114362968260748) (lf 1080958476085805100) (lf 114362968260748) (lf 114362968260748)) (node (lf 136905641205973) (lf 6124949611188743929864) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 44533509398537) (lf 900809545872900120) (lf 108858631045170) (lf 44533509398537)) (node (lf 1107989974287310998) (lf 6198817661073102192664) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 51132995624981) (lf 9372081016405773746266) (lf 51132995624981) (lf 51132995624981)) (node (lf 68727732084845) (lf 747674511205515276) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 100615985504407) (lf 819747502097350696) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228309039) (lf 6641584557038233780252) (lf 4228309039) (lf 4228309039)) (node (lf 138003676356819) (lf 747678910661312532) (lf 138003676356819) (lf 138003676356819)) (node (lf 3227927) (lf 134150351650836) (lf 3227927) (lf 3227927))) (node (node (lf 270361) (lf 900819991971561526) (lf 270361) (lf 270361)) (node (lf 47834058006599) (lf 7379508364282998194206) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990819) (lf 108856349179937) (lf 1990819) (lf 1990819)) (node (lf 3227973) (lf 1098960780235522070) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 872488965) (lf 3359055) (lf 9002956946363166375958) (lf 872488965)) (node (lf 10920940896786848227366) (lf 981891933633462330) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 119310502125765) (lf 9297996769550045495326) (lf 119310502125765) (lf 119310502125765)) (node (lf 68727060930637) (lf 1107993271278157892) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 95118293049483) (lf 3539327) (lf 891803990382493734) (lf 95118293049483)) (node (lf 168228903354419) (lf 6641530507245635469328) (lf 168228903354419) (lf 168228903354419)) (node (lf 122609439694991) (lf 9371900852629469298742) (lf 122609439694991) (lf 122609439694991)) (node (lf 140204444672183) (lf 9076473698983914684424) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 115458788458643) (lf 774708756574732316) (lf 7748542345840383574084) (lf 115458788458643)) (node (lf 16711622837) (lf 7600815246673852039192) (lf 16711622837) (lf 16711622837)) (node (lf 1098995421161226388) (lf 891801246032773128) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17114783967) (lf 107761669537806) (lf 17114783967) (lf 17114783967))) (node (node (lf 119307280490633) (lf 819749701120606252) (lf 119307280490633) (lf 119307280490633)) (node (lf 499745) (lf 7822257242551085383708) (lf 499745) (lf 499745)) (node (lf 6376087631) (lf 1157533965952270358) (lf 6376087631) (lf 6376087631)) (node (lf 3440927) (lf 7305793440084505690132) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1543626759) (lf 3539287) (lf 134151559610406) (lf 1543626759)) (node (lf 1417261) (lf 1144024269602144328) (lf 1417261) (lf 1417261)) (node (lf 181425459003467) (lf 9371927861033094037534) (lf 181425459003467) (lf 181425459003467)) (node (lf 139654084542638) (lf 111061479817290) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 7527046286980976582788) (lf 918823943845543952) (lf 9076689888258703278118) (lf 7527046286980976582788)) (node (lf 134152768102548) (lf 9297870661063897497616) (lf 134152768102548) (lf 134152768102548)) (node (lf 5436416017) (lf 9150566947541339553850) (lf 5436416017) (lf 5436416017)) (node (lf 1153058410315284696) (lf 7453232278088559411208) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 117110136283283) (lf 756694358199435294) (lf 9076897071433748742214) (lf 117110136283283)) (node (lf 16778756283) (lf 819738700836945944) (lf 16778756283) (lf 16778756283)) (node (lf 5973401673) (lf 891801246301208588) (lf 5973401673) (lf 5973401673)) (node (lf 3227907) (lf 7453367389375915655182) (lf 3227907) (lf 3227907))) (node (node (lf 6241361941) (lf 900815593925050414) (lf 6241361941) (lf 6241361941)) (node (lf 1450145) (lf 9372026939125384740892) (lf 1450145) (lf 1450145)) (node (lf 778273) (lf 13154656324) (lf 778273) (lf 778273)) (node (lf 3391789) (lf 1125981278891212820) (lf 3391789) (lf 3391789)))) (node (node (node (lf 40134926082057) (lf 3482023) (lf 134153572876356) (lf 40134926082057)) (node (lf 4228243471) (lf 1080980469741125716) (lf 4228243471) (lf 4228243471)) (node (lf 51132458688581) (lf 6862999537914772619308) (lf 51132458688581) (lf 51132458688581)) (node (lf 68727597867093) (lf 135247849914401) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 96217938911371) (lf 878288798956634136) (lf 1125991174495862822) (lf 96217938911371)) (node (lf 65424633159703) (lf 5829873772398985314328) (lf 65424633159703) (lf 65424633159703)) (node (lf 185823505596499) (lf 9372062994310682837068) (lf 185823505596499) (lf 185823505596499)) (node (lf 139105067229371) (lf 91268860657676) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 47830836387863) (lf 954870333990141982) (lf 47830836387863) (lf 47830836387863)) (node (lf 16980091067) (lf 6641539521041959993372) (lf 16980091067) (lf 16980091067)) (node (lf 1794139) (lf 891790796242821134) (lf 1794139) (lf 1794139)) (node (lf 3211535) (lf 7748308132271480815636) (lf 3211535) (lf 3211535))) (node (node (lf 52231030431767) (lf 918841538447507508) (lf 52231030431767) (lf 52231030431767)) (node (lf 1459212463857246212) (lf 7379472335485979164702) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 1777825) (lf 17249026170) (lf 1777825) (lf 1777825)) (node (lf 3359031) (lf 7305658333195195957270) (lf 3359031) (lf 3359031)))) (node (node (node (lf 900812294115631236) (lf 3277179) (lf 14093713490) (lf 900812294115631236)) (node (lf 7583703085) (lf 1144046259834699888) (lf 7583703085) (lf 7583703085)) (node (lf 44535523139599) (lf 9372080991117006307372) (lf 44535523139599) (lf 44535523139599)) (node (lf 139104664330421) (lf 9076428662987640897544) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 82209907429036952849072136) (lf 927831143637172248) (lf 111057654333490) (lf 82209907429036952849072136)) (node (lf 3825655861) (lf 6715326495137909162008) (lf 3825655861) (lf 3825655861)) (node (lf 64327672045637) (lf 88520216551438) (lf 64327672045637) (lf 64327672045637)) (node (lf 114852675792889672658288700) (lf 9076689873965052117004) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 100065759912082) (lf 900812295390167080) (lf 100065759912082) (lf 100065759912082)) (node (lf 8523341871) (lf 9371702679952213475356) (lf 8523341871) (lf 8523341871)) (node (lf 122060489244874) (lf 909815645347594260) (lf 122060489244874) (lf 122060489244874)) (node (lf 3408153) (lf 7231871355800711905300) (lf 3408153) (lf 3408153))) (node (node (lf 1319065) (lf 954863187500105782) (lf 1319065) (lf 1319065)) (node (lf 5839118407) (lf 6863008537417445982238) (lf 5839118407) (lf 5839118407)) (node (lf 16376438980) (lf 17247862834) (lf 16376438980) (lf 16376438980)) (node (lf 3227975) (lf 7453367393773962166294) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 1138821) (lf 3490121) (lf 9224254824853300346902) (lf 1138821)) (node (lf 3154452519) (lf 1116992774085738550) (lf 3154452519) (lf 3154452519)) (node (lf 113263121064130) (lf 8855256897381701435422) (lf 113263121064130) (lf 113263121064130)) (node (lf 974887) (lf 891820483057057825) (lf 974887) (lf 974887))) (node (node (lf 111060205011083) (lf 3416479) (lf 884840) (lf 111060205011083)) (node (lf 11879702697) (lf 5829855753602429288464) (lf 11879702697) (lf 11879702697)) (node (lf 12322848423588720590862) (lf 7379535397975390371892) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 9298262528114529304756) (lf 81372987424776) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 114908697059465) (lf 981874339165716504) (lf 7248609330) (lf 114908697059465)) (node (lf 3825639449) (lf 7822131139562495524888) (lf 3825639449) (lf 3825639449)) (node (lf 134704738771155) (lf 141303619682337) (lf 134704738771155) (lf 134704738771155)) (node (lf 140754468896956) (lf 7231790287708884205582) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 84626873552489231146975240) (lf 954855490918711336) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 17114325179) (lf 6862972507520915324956) (lf 17114325179) (lf 17114325179)) (node (lf 6241869901) (lf 1098966829697499156) (lf 6241869901) (lf 6241869901)) (node (lf 3195163) (lf 747678909252026388) (lf 3195163) (lf 3195163)))) (node (node (node (lf 4630683653) (lf 3227987) (lf 1107967979624923158) (lf 4630683653)) (node (lf 828759099802173576) (lf 918844288233209928) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 119310502109321) (lf 8043681222930297585694) (lf 119310502109321) (lf 119310502109321)) (node (lf 1639371844329504812) (lf 141300532576326) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 112710479126669) (lf 734173610343907344) (lf 1107976775717503014) (lf 112710479126669)) (node (lf 33538661834773) (lf 702640712478588944) (lf 33538661834773) (lf 33538661834773)) (node (lf 14966972559) (lf 7600959380553625829434) (lf 14966972559) (lf 14966972559)) (node (lf 139654554599606) (lf 108860778528776) (lf 139654554599606) (lf 139654554599606))) (node (node (lf 46732801155093) (lf 878304192388087836) (lf 9224317900536851087428) (lf 46732801155093)) (node (lf 499771) (lf 7600833261072361553944) (lf 499771) (lf 499771)) (node (lf 65426781003847) (lf 1125988426656464904) (lf 65426781003847) (lf 65426781003847)) (node (lf 1056893) (lf 9530343438) (lf 1056893) (lf 1056893))) (node (node (lf 7969822190145161560200) (lf 927836092177694764) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1564857) (lf 9297996768450533867548) (lf 1564857) (lf 1564857)) (node (lf 8523604047) (lf 141297311383574) (lf 8523604047) (lf 8523604047)) (node (lf 3309863) (lf 7453376399873705295892) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4765048839) (lf 3440993) (lf 13556596786) (lf 4765048839)) (node (lf 103365905588364) (lf 981896879892283468) (lf 103365905588364) (lf 103365905588364)) (node (lf 120410282221707) (lf 819747496929968168) (lf 120410282221707) (lf 120410282221707)) (node (lf 13577380161131920359472) (lf 115459526295634) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 43433863536647) (lf 89619862044688) (lf 9002920926362240368678) (lf 43433863536647)) (node (lf 31339772796951) (lf 8043555114444149587984) (lf 31339772796951) (lf 31339772796951)) (node (lf 14027448465) (lf 9298276008120105762874) (lf 14027448465) (lf 14027448465)) (node (lf 2056315) (lf 891787497708077064) (lf 2056315) (lf 2056315))) (node (node (lf 117110136316053) (lf 810737553727979550) (lf 9224480033421971603530) (lf 117110136316053)) (node (lf 4094124061) (lf 837753099346460696) (lf 4094124061) (lf 4094124061)) (node (lf 5973385241) (lf 141296640262156) (lf 5973385241) (lf 5973385241)) (node (lf 3318163) (lf 909805197302775822) (lf 3318163) (lf 3318163))) (node (node (lf 103364831715476) (lf 95668451065902) (lf 103364831715476) (lf 103364831715476)) (node (lf 1630403) (lf 6715371534432717832222) (lf 1630403) (lf 1630403)) (node (lf 729169) (lf 13557309514) (lf 729169) (lf 729169)) (node (lf 3457327) (lf 107762206408726) (lf 3457327) (lf 3457327)))) (node (node (node (lf 92918464454789) (lf 3252619) (lf 13288407110) (lf 92918464454789)) (node (lf 12819226791) (lf 131954482479190) (lf 12819226791) (lf 12819226791)) (node (lf 59928551661581) (lf 9371765739143089799212) (lf 59928551661581) (lf 59928551661581)) (node (lf 1675407238955171892) (lf 141303753916524) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 927837190414786698) (lf 783715955561054232) (lf 945863679390810162) (lf 927837190414786698)) (node (lf 135802102669463) (lf 6862891440528599253016) (lf 135802102669463) (lf 135802102669463)) (node (lf 1089987672217763986) (lf 1144046255204073558) (lf 1089987672217763986) (lf 1089987672217763986)) (node (lf 9372081034555501134042) (lf 115458116829196) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 47832446984199) (lf 1116982328389730334) (lf 47832446984199) (lf 47832446984199)) (node (lf 16980091053) (lf 7822131141761518780444) (lf 16980091053) (lf 16980091053)) (node (lf 8255168603) (lf 141296774479886) (lf 8255168603) (lf 8255168603)) (node (lf 3440913) (lf 9932521492) (lf 3440913) (lf 3440913))) (node (node (lf 999887088878010510) (lf 981883685752750132) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 125908377247941) (lf 8043555122140730982430) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990885) (lf 91266444738593) (lf 1990885) (lf 1990885)) (node (lf 3408193) (lf 9224119716864478986262) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204363) (lf 3244363) (lf 9224263832052555104278) (lf 1204363)) (node (lf 95668787273890) (lf 900822190994817082) (lf 95668787273890) (lf 95668787273890)) (node (lf 57729259987013) (lf 7527109338470707314718) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642313) (lf 945863679390810145) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 42334217707533) (lf 3539325) (lf 16375513196) (lf 42334217707533)) (node (lf 11879686289) (lf 6862873421732043227152) (lf 11879686289) (lf 11879686289)) (node (lf 14027448519) (lf 9372026952319524274228) (lf 14027448519) (lf 14027448519)) (node (lf 69827109511255) (lf 9224038644374604775432) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 114910844559497) (lf 1134996726496591896) (lf 137447141638194) (lf 114910844559497)) (node (lf 8120639513) (lf 9150296712871999160344) (lf 8120639513) (lf 8120639513)) (node (lf 134704470319253) (lf 725162012505718792) (lf 134704470319253) (lf 134704470319253)) (node (lf 115457138711704186634616894) (lf 7231799294908138962958) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 84122774184073) (lf 1080956280485314600) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819226783) (lf 8043591149838238384156) (lf 12819226783) (lf 12819226783)) (node (lf 8389369941) (lf 1125988427461771284) (lf 8389369941) (lf 8389369941)) (node (lf 3326235) (lf 882786895388885012) (lf 3326235) (lf 3326235)))) (node (node (node (lf 10000375941) (lf 3391829) (lf 11140481062) (lf 10000375941)) (node (lf 828759099802173576) (lf 109962102227016) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 972888033719779464) (lf 8043708244528061857822) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16174932143) (lf 1098987171535028294) (lf 16174932143) (lf 16174932143))) (node (node (lf 112711552835717) (lf 774708755769425936) (lf 882796793409601574) (lf 112711552835717)) (node (lf 93091568025198314593337364) (lf 6346391609265000529936) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5436465225) (lf 9371864826031473524794) (lf 5436465225) (lf 5436465225)) (node (lf 113643749955258445950812216) (lf 9127690248) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 46732801122309) (lf 954852741669879836) (lf 9224281872839343685702) (lf 46732801122309)) (node (lf 8254873651) (lf 8855211858086892765208) (lf 8254873651) (lf 8254873651)) (node (lf 65426780905495) (lf 725162012774154252) (lf 65426780905495) (lf 65426780905495)) (node (lf 2105597) (lf 7453232281387094294542) (lf 2105597) (lf 2105597))) (node (node (lf 6107389983) (lf 1080958479508570156) (lf 6107389983) (lf 6107389983)) (node (lf 1548473) (lf 8043699236229295472668) (lf 1548473) (lf 1548473)) (node (lf 17114587355) (lf 11140382753) (lf 17114587355) (lf 17114587355)) (node (lf 3522857) (lf 9076689878363098628116) (lf 3522857) (lf 3522857)))) (node (node (node (lf 13745036271621) (lf 3539297) (lf 16509747250) (lf 13745036271621)) (node (lf 12617883788) (lf 1135019267223158860) (lf 12617883788) (lf 12617883788)) (node (lf 8634058124478226456770) (lf 9371783751342576058408) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16577896691) (lf 1098993765584617505) (lf 16577896691) (lf 16577896691))) (node (node (lf 9961593105864873598982) (lf 1080953530431176720) (lf 945847188461338662) (lf 9961593105864873598982)) (node (lf 34638307680279) (lf 7379535378184181071888) (lf 34638307680279) (lf 34638307680279)) (node (lf 16174948553) (lf 9372026963314640552008) (lf 16174948553) (lf 16174948553)) (node (lf 69827243499579) (lf 1107960283043528712) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 7822230220957885309074) (lf 878304192522305566) (lf 9224480037820018114642) (lf 7822230220957885309074)) (node (lf 8389107765) (lf 9371864807339775852568) (lf 8389107765) (lf 8389107765)) (node (lf 14564368585) (lf 725160913396727822) (lf 14564368585) (lf 14564368585)) (node (lf 3449251) (lf 9224317870850037137422) (lf 3449251) (lf 3449251))) (node (node (lf 2080563215) (lf 1135002774548742190) (lf 2080563215) (lf 2080563215)) (node (lf 46734412161093) (lf 7822176178857304195102) (lf 46734412161093) (lf 46734412161093)) (node (lf 106390194915959185433296928) (lf 2105448) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3195187) (lf 10067181590) (lf 3195187) (lf 3195187)))) (node (node (node (lf 110512261111941) (lf 3449251) (lf 137452242026566) (lf 110512261111941)) (node (lf 1450033) (lf 139651063988310) (lf 1450033) (lf 1450033)) (node (lf 112713566560397) (lf 7527172396562072010796) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104933028069) (lf 1157562559697469558) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9346855575561) (lf 819744752580083736) (lf 1126007667169984562) (lf 9346855575561)) (node (lf 135801968320663) (lf 702645110525100056) (lf 135801968320663) (lf 135801968320663)) (node (lf 48933972369477) (lf 9372026973210245202010) (lf 48933972369477) (lf 48933972369477)) (node (lf 9298289549712696230074) (lf 135249326424076) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10256777044239291965446) (lf 783718705078321192) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4228341807) (lf 9150296715071022415900) (lf 4228341807) (lf 4228341807)) (node (lf 8255135819) (lf 10805739540) (lf 8255135819) (lf 8255135819)) (node (lf 3277077) (lf 115458653700116) (lf 3277077) (lf 3277077))) (node (node (lf 1318945) (lf 1144013272338382900) (lf 1318945) (lf 1318945)) (node (lf 8412670170696942895236) (lf 8043564129339985739806) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925315) (lf 1157560355305472038) (lf 1925315) (lf 1925315)) (node (lf 3522881) (lf 945838390623223830) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1597587) (lf 3391821) (lf 9076707893861119770646) (lf 1597587)) (node (lf 57727112241161) (lf 954865386523361338) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754527527676485877768) (lf 8043618172535514284062) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 2056427) (lf 141300398391364) (lf 2056427) (lf 2056427))) (node (node (lf 86321394720907) (lf 3441023) (lf 137455329034356) (lf 86321394720907)) (node (lf 16174686353) (lf 5829873768000938803216) (lf 16174686353) (lf 16174686353)) (node (lf 13893198023) (lf 9371846809433940754486) (lf 13893198023) (lf 13893198023)) (node (lf 8523800631) (lf 7231799291609604079624) (lf 8523800631) (lf 8523800631))) (node (node (lf 10134659219) (lf 878288799225069596) (lf 7748524331441874059332) (lf 10134659219)) (node (lf 16711622839) (lf 6641584554839210524696) (lf 16711622839) (lf 16711622839)) (node (lf 1098997070630109380) (lf 88519813251080) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 140204578889951) (lf 9224047654872394416142) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 119307280507017) (lf 1144021519011135528) (lf 119307280507017) (lf 119307280507017)) (node (lf 516145) (lf 9371765730346996776988) (lf 516145) (lf 516145)) (node (lf 8389369885) (lf 1157516373765963798) (lf 8389369885) (lf 8389369885)) (node (lf 3473693) (lf 1098959680723894292) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1543577607) (lf 3424599) (lf 115459861659686) (lf 1543577607)) (node (lf 19998818348) (lf 1117002669690388552) (lf 19998818348) (lf 19998818348)) (node (lf 50033081294923) (lf 8855419026968287068190) (lf 50033081294923) (lf 50033081294923)) (node (lf 139654084772046) (lf 1157540566511796298) (lf 139654084772046) (lf 139654084772046))) (node (node (lf 7527046280383705464964) (lf 837759150552727568) (lf 891803992664358950) (lf 7527046280383705464964)) (node (lf 103366442524820) (lf 7526983229984559317008) (lf 103366442524820) (lf 103366442524820)) (node (lf 7583965261) (lf 981886979388653626) (lf 7583965261) (lf 7583965261)) (node (lf 136905775554745) (lf 747672308289945608) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 117108257235091) (lf 981891931620196380) (lf 108858899759174) (lf 117108257235091)) (node (lf 137451705696443) (lf 7379508360984463310872) (lf 137451705696443) (lf 137451705696443)) (node (lf 103367511432038939215052822) (lf 747686058225090572) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3187075) (lf 78072305303566) (lf 3187075) (lf 3187075))) (node (node (lf 1286173) (lf 810743601377476654) (lf 1286173) (lf 1286173)) (node (lf 1515697) (lf 9150566931048665137180) (lf 1515697) (lf 1515697)) (node (lf 17114587295) (lf 1318962) (lf 17114587295) (lf 17114587295)) (node (lf 3260715) (lf 9224281845351552991252) (lf 3260715) (lf 3260715)))) (node (node (node (lf 22541666230281) (lf 3408241) (lf 115461874925636) (lf 22541666230281)) (node (lf 3288719375) (lf 1117005968225271886) (lf 3288719375) (lf 3288719375)) (node (lf 8634058124478159274122) (lf 9371927866530652176424) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577880275) (lf 1157562557281550418) (lf 16577880275) (lf 16577880275))) (node (node (lf 96217938927759) (lf 734172511369134104) (lf 91266713714726) (lf 96217938927759)) (node (lf 65424633258007) (lf 9371864802941729341456) (lf 65424633258007) (lf 65424633258007)) (node (lf 50033618231379) (lf 9150666036628746534988) (lf 50033618231379) (lf 50033618231379)) (node (lf 140204713140459) (lf 81373255860236) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 1237015) (lf 918841536971112478) (lf 1237015) (lf 1237015)) (node (lf 12685107381) (lf 6198817663272125448220) (lf 12685107381) (lf 12685107381)) (node (lf 14564270233) (lf 9530515470) (lf 14564270233) (lf 14564270233)) (node (lf 3383707) (lf 6124994653782087483412) (lf 3383707) (lf 3383707))) (node (node (lf 6375596047) (lf 900818892459933748) (lf 6375596047) (lf 6375596047)) (node (lf 1459212463857270853) (lf 9297915704756752678942) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1826977) (lf 16375881844) (lf 1826977) (lf 1826977)) (node (lf 3326259) (lf 137449020801046) (lf 3326259) (lf 3326259)))) (node (node (node (lf 110512261243017) (lf 3187075) (lf 134153975529546) (lf 110512261243017)) (node (lf 7583703087) (lf 1117024659922944112) (lf 7583703087) (lf 7583703087)) (node (lf 112713499443340) (lf 9371927868729675431980) (lf 112713499443340) (lf 112713499443340)) (node (lf 136905641074869) (lf 7453115184498247565320) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 82208726765350394861289480) (lf 900827138058944536) (lf 108858899480626) (lf 82208726765350394861289480)) (node (lf 1107986675685179542) (lf 6346391613663047041048) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 64327135158341) (lf 9372063014101892137072) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727732084797) (lf 9076545758776975998988) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 100615985488019) (lf 878301994170105896) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228309023) (lf 6862945485923151052828) (lf 4228309023) (lf 4228309023)) (node (lf 138003676356811) (lf 882786895388745748) (lf 138003676356811) (lf 138003676356811)) (node (lf 3277079) (lf 135249863294996) (lf 3277079) (lf 3277079))) (node (node (lf 270353) (lf 900827140072210486) (lf 270353) (lf 270353)) (node (lf 5302198343) (lf 7822230222052832739358) (lf 5302198343) (lf 5302198343)) (node (lf 1597603) (lf 108862456250418) (lf 1597603) (lf 1597603)) (node (lf 3293509) (lf 1107967979624480790) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1409359877) (lf 3457359) (lf 9076743922658138800150) (lf 1409359877)) (node (lf 89464347826477860678582280) (lf 1080966176089964602) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 110514274869385) (lf 9371783745845017919518) (lf 110514274869385) (lf 110514274869385)) (node (lf 68727060930605) (lf 909835981346619425) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 112710479093899) (lf 734170311808974864) (lf 909818389160411174) (lf 112710479093899)) (node (lf 168229171789875) (lf 6862891436130552741904) (lf 168229171789875) (lf 168229171789875)) (node (lf 13893197967) (lf 1144014369366655030) (lf 13893197967) (lf 13893197967)) (node (lf 139654621749490) (lf 9224047651573859532808) (lf 139654621749490) (lf 139654621749490))) (node (node (lf 1220629) (lf 783715955829489692) (lf 9076707919149887209540) (lf 1220629)) (node (lf 12416524441) (lf 756688306053644312) (lf 12416524441) (lf 12416524441)) (node (lf 1098997070629994644) (lf 1157533965012746248) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 17114783935) (lf 108861181181966) (lf 17114783935) (lf 17114783935))) (node (node (lf 6789122479188201341064) (lf 837764099630121004) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 466977) (lf 837755298369716252) (lf 466977) (lf 466977)) (node (lf 6376087583) (lf 1157536164975558678) (lf 6376087583) (lf 6376087583)) (node (lf 3473695) (lf 7453367392674450538516) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2617368583) (lf 3359067) (lf 135251071254566) (lf 2617368583)) (node (lf 3288702989) (lf 927853684363739212) (lf 3288702989) (lf 3288702989)) (node (lf 181425459019851) (lf 9372026940224896368670) (lf 181425459019851) (lf 181425459019851)) (node (lf 139653681889454) (lf 141300801044554) (lf 139653681889454) (lf 139653681889454))) (node (node (lf 1171471) (lf 918841536031588368) (lf 9224263840848648126502) (lf 1171471)) (node (lf 134153036538004) (lf 6641602564839673528336) (lf 134153036538004) (lf 134153036538004)) (node (lf 7583965201) (lf 9298140900131284402234) (lf 7583965201) (lf 7583965201)) (node (lf 1153058410315284664) (lf 747672311913824264) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 99516339658901) (lf 774708756708950046) (lf 9224480031222948347974) (lf 99516339658901)) (node (lf 16778772667) (lf 9371765728147973521432) (lf 16778772667) (lf 16778772667)) (node (lf 8120901719) (lf 909815644810723340) (lf 8120901719) (lf 8120901719)) (node (lf 3252619) (lf 9224254820455253835790) (lf 3252619) (lf 3252619))) (node (node (lf 6241361933) (lf 900827139535339566) (lf 6241361933) (lf 6241361933)) (node (lf 2105521) (lf 9372062967922403770396) (lf 2105521) (lf 2105521)) (node (lf 761945) (lf 17248583748) (lf 761945) (lf 761945)) (node (lf 3440941) (lf 9076897043945958047764) (lf 3440941) (lf 3440941)))) (node (node (node (lf 79790579942186610048679940) (lf 3506545) (lf 135253084520516) (lf 79790579942186610048679940)) (node (lf 11142112670088899641358) (lf 1117009266760155220) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 59928551710789) (lf 7379508371979579588652) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727597867061) (lf 135250735710312) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 113810124955787) (lf 756694357796782104) (lf 1125991174495895590) (lf 113810124955787)) (node (lf 93696104730989123407855638) (lf 6198808653873847435288) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 120410819158163) (lf 9372081008709192351820) (lf 120410819158163) (lf 120410819158163)) (node (lf 139105067032763) (lf 9395650572) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 47832447000599) (lf 89620801568798) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685058221) (lf 6862900449926877265948) (lf 12685058221) (lf 12685058221)) (node (lf 6241869907) (lf 891801246435426318) (lf 6241869907) (lf 6241869907)) (node (lf 3244303) (lf 675621314945531924) (lf 3244303) (lf 3244303))) (node (node (lf 86441664369572614550765582) (lf 927840490224205876) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 117111747322053) (lf 7527046288075924013086) (lf 117111747322053) (lf 117111747322053)) (node (lf 2105553) (lf 891803990382395425) (lf 2105553) (lf 2105553)) (node (lf 3506487) (lf 7748380190965030502422) (lf 3506487) (lf 3506487)))) (node (node (node (lf 900812294652502148) (lf 3309947) (lf 14093746258) (lf 900812294652502148)) (node (lf 3288670225) (lf 1144050655733727352) (lf 3288670225) (lf 3288670225)) (node (lf 43435743043599) (lf 7379508373079091216430) (lf 43435743043599) (lf 43435743043599)) (node (lf 9298276040563618513108) (lf 5534662808028219293704) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 82209907429036952849055752) (lf 927848735823216664) (lf 111057922768946) (lf 82209907429036952849055752)) (node (lf 3825655849) (lf 6862900447727854010392) (lf 3825655849) (lf 3825655849)) (node (lf 64327135043605) (lf 88520619204628) (lf 64327135043605) (lf 64327135043605)) (node (lf 114852675792889672121417788) (lf 945832894810177548) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 100066162573463) (lf 900827139132686376) (lf 100066162573463) (lf 100066162573463)) (node (lf 8523341855) (lf 7379472334386467536924) (lf 8523341855) (lf 8523341855)) (node (lf 137453853434066) (lf 945837291111456788) (lf 137453853434066) (lf 137453853434066)) (node (lf 3424537) (lf 7305658332095684329492) (lf 3424537) (lf 3424537))) (node (node (lf 1319057) (lf 100066497577014) (lf 1319057) (lf 1319057)) (node (lf 47834057990151) (lf 7379517371482252951582) (lf 47834057990151) (lf 47834057990151)) (node (lf 974953) (lf 135247849472033) (lf 974953) (lf 974953)) (node (lf 3260743) (lf 7748515298953851863062) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 1204357) (lf 3539273) (lf 7453376400973216923670) (lf 1204357)) (node (lf 3691372583) (lf 1135007172595253302) (lf 3691372583) (lf 3691372583)) (node (lf 13423403202) (lf 9150404802561591132190) (lf 13423403202) (lf 13423403202)) (node (lf 581671) (lf 891820489163980868) (lf 581671) (lf 581671))) (node (node (lf 1155085) (lf 3441021) (lf 16375513192) (lf 1155085)) (node (lf 11879702673) (lf 6198790635077291409424) (lf 11879702673) (lf 11879702673)) (node (lf 114912858300615) (lf 7822257255745224917044) (lf 114912858300615) (lf 114912858300615)) (node (lf 9298276040562678857908) (lf 666607514997129224) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 114910844559503) (lf 981891931351760920) (lf 135247849914418) (lf 114910844559503)) (node (lf 8120639541) (lf 711652309779857432) (lf 8120639541) (lf 8120639541)) (node (lf 119311307530389) (lf 725157614459142152) (lf 119311307530389) (lf 119311307530389)) (node (lf 2089087) (lf 82472901722126) (lf 2089087) (lf 2089087))) (node (node (lf 84628054252200188107210772) (lf 954870334661230632) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12819292335) (lf 7379481341585722294300) (lf 12819292335) (lf 12819292335)) (node (lf 8389369947) (lf 1157559254585868308) (lf 8389369947) (lf 8389369947)) (node (lf 3244315) (lf 9002758786880050085908) (lf 3244315) (lf 3244315)))) (node (node (node (lf 9463472261) (lf 3277139) (lf 1125982378402840598) (lf 9463472261)) (node (lf 101166882300070) (lf 927851485340483656) (lf 101166882300070) (lf 101166882300070)) (node (lf 972891882211819716) (lf 9150485867354883948574) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1639378441399271468) (lf 108858899480609) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 112711552868493) (lf 878288798419763216) (lf 1125991174495420454) (lf 112711552868493)) (node (lf 64324987412501) (lf 8043483056850111528976) (lf 64324987412501) (lf 64324987412501)) (node (lf 8191291231262545068174) (lf 7822320309438543102010) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2039929) (lf 111059801817096) (lf 2039929) (lf 2039929))) (node (node (lf 29139004465157) (lf 900809546141335580) (lf 1098986069003403332) (lf 29139004465157)) (node (lf 8254890043) (lf 7822194189957278826520) (lf 8254890043) (lf 8254890043)) (node (lf 47834326425623) (lf 725157614727577612) (lf 47834326425623) (lf 47834326425623)) (node (lf 1056889) (lf 134149948997646) (lf 1056889) (lf 1056889))) (node (node (lf 3959676957) (lf 954857689941966892) (lf 3959676957) (lf 3959676957)) (node (lf 1564849) (lf 9371783744745506291740) (lf 1564849) (lf 1564849)) (node (lf 6375989279) (lf 1157559254720086038) (lf 6375989279) (lf 6375989279)) (node (lf 3408169) (lf 891794097059708948) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1122313) (lf 3473761) (lf 14093533234) (lf 1122313)) (node (lf 12617908397) (lf 981896882039767116) (lf 12617908397) (lf 12617908397)) (node (lf 129206375243915) (lf 9371765736944066543656) (lf 129206375243915) (lf 129206375243915)) (node (lf 111225898279994892218925104) (lf 141301337882706) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 43433863667727) (lf 107212048089104) (lf 9076707902657212792870) (lf 43433863667727)) (node (lf 65424767508531) (lf 9297933711458680799248) (lf 65424767508531) (lf 65424767508531)) (node (lf 14027432137) (lf 9372062984415078187066) (lf 14027432137) (lf 14027432137)) (node (lf 69827377979483) (lf 74773770420232) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 117110136348821) (lf 878300893987373086) (lf 1108000964973756498) (lf 117110136348821)) (node (lf 8389107771) (lf 8043618169236979400728) (lf 8389107771) (lf 8389107771)) (node (lf 8120901705) (lf 141296640294924) (lf 8120901705) (lf 8120901705)) (node (lf 3326211) (lf 9076707889463073259534) (lf 3326211) (lf 3326211))) (node (node (lf 103364831715468) (lf 107214061355054) (lf 103364831715468) (lf 103364831715468)) (node (lf 1663171) (lf 6862945487022662680606) (lf 1663171) (lf 1663171)) (node (lf 1056857) (lf 14093533217) (lf 1056857) (lf 1056857)) (node (lf 3506479) (lf 108861718052886) (lf 3506479) (lf 3506479)))) (node (node (node (lf 110510650499205) (lf 3375481) (lf 13288439878) (lf 110510650499205)) (node (lf 11745419407) (lf 136350381572182) (lf 11745419407) (lf 11745419407)) (node (lf 100344827939109294114897932) (lf 7527109346167288709164) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104933028083) (lf 137449758998636) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 927837191354318991) (lf 878297595049787416) (lf 107759119401010) (lf 927837191354318991)) (node (lf 105015642742935) (lf 7379400274593406222360) (lf 105015642742935) (lf 105015642742935)) (node (lf 8929206032956583854226) (lf 1135043453861691478) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 9372081034555501134010) (lf 9396092940) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 10256632915856673923078) (lf 1134996726899245086) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 16980091037) (lf 711654508803112988) (lf 16980091037) (lf 16980091037)) (node (lf 67626072694859) (lf 141296774512654) (lf 67626072694859) (lf 67626072694859)) (node (lf 3457297) (lf 107762072190996) (lf 3457297) (lf 3457297))) (node (node (lf 999903581619609750) (lf 1080962877555081268) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 125908377182341) (lf 9371720695450234617886) (lf 125908377182341) (lf 125908377182341)) (node (lf 1876163) (lf 91270270484518) (lf 1876163) (lf 1876163)) (node (lf 3440961) (lf 882787994900512790) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1335435) (lf 3260747) (lf 7748542320551616135190) (lf 1335435)) (node (lf 100066833784994) (lf 900827140340645946) (lf 100066833784994) (lf 100066833784994)) (node (lf 40136939708425) (lf 7600896314765679738910) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642281) (lf 107762944901188) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 24740957888517) (lf 3359103) (lf 16509747308) (lf 24740957888517)) (node (lf 16174686381) (lf 7379382255796850196496) (lf 16174686381) (lf 16174686381)) (node (lf 114912858267791) (lf 9372080995515052818484) (lf 114912858267791) (lf 114912858267791)) (node (lf 69827109511223) (lf 82472499068936) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 7674638256168252850316) (lf 1135014318682636312) (lf 1108019656671526962) (lf 7674638256168252850316)) (node (lf 12416639157) (lf 9297870665461944008728) (lf 12416639157) (lf 12416639157)) (node (lf 134704738771141) (lf 1157507576733286408) (lf 134704738771141) (lf 134704738771141)) (node (lf 14093889002893577273406) (lf 7305586271203111387150) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 101715094462613) (lf 1116985077504344104) (lf 101715094462613) (lf 101715094462613)) (node (lf 17114325167) (lf 9371756723147742019612) (lf 17114325167) (lf 17114325167)) (node (lf 6241820701) (lf 10066599958) (lf 6241820701) (lf 6241820701)) (node (lf 3375389) (lf 945837291111596052) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221601413) (lf 3424597) (lf 107763280150566) (lf 13221601413)) (node (lf 101166882300040) (lf 109964249710664) (lf 101166882300040) (lf 101166882300040)) (node (lf 972891882211819656) (lf 954849988193189918) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 17114685647) (lf 1107994370789785670) (lf 17114685647) (lf 17114685647))) (node (node (lf 112711552966797) (lf 783715955024183312) (lf 9002893904764476096550) (lf 112711552966797)) (node (lf 11363716799950966136852) (lf 6641539514444890226704) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 7583965263) (lf 8043708259921224646714) (lf 7583965263) (lf 7583965263)) (node (lf 113643749955258445145505848) (lf 134149546344456) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10182981059645284720644) (lf 954870333855924252) (lf 945864780378947654) (lf 10182981059645284720644)) (node (lf 8254873651) (lf 9371720692151699734552) (lf 8254873651) (lf 8254873651)) (node (lf 103367511432038939215151174) (lf 9395511308) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2105593) (lf 747675610717143054) (lf 2105593) (lf 2105593))) (node (node (lf 155035032076316) (lf 1116987276527599660) (lf 155035032076316) (lf 155035032076316)) (node (lf 1548465) (lf 9371864809538799108124) (lf 1548465) (lf 1548465)) (node (lf 14967070879) (lf 11141390374) (lf 14967070879) (lf 14967070879)) (node (lf 3162411) (lf 909808495569223700) (lf 3162411) (lf 3162411)))) (node (node (node (lf 22541129293829) (lf 3178861) (lf 16778215474) (lf 22541129293829)) (node (lf 103365905588364) (lf 113260637110350) (lf 103365905588364) (lf 103365905588364)) (node (lf 8043708269824413548682) (lf 9371846801737359360040) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16846332147) (lf 1108000967859552338) (lf 16846332147) (lf 16846332147))) (node (node (lf 87420906365067) (lf 1116982327450206224) (lf 9002956955159259398182) (lf 87420906365067)) (node (lf 65425170161715) (lf 8043618164838932889616) (lf 65425170161715) (lf 65425170161715)) (node (lf 14027399313) (lf 9372081006510169096264) (lf 14027399313) (lf 14027399313)) (node (lf 1702429936701104186) (lf 1125974681821446152) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 7822230218758660702340) (lf 900809546275553310) (lf 135247849947240) (lf 7822230218758660702340)) (node (lf 4094009373) (lf 8043708241229526974488) (lf 4094009373) (lf 4094009373)) (node (lf 16711885013) (lf 1157507577135939598) (lf 16711885013) (lf 16711885013)) (node (lf 3482023) (lf 1107963581578412046) (lf 3482023) (lf 3482023))) (node (node (lf 4228112407) (lf 1144009973803499566) (lf 4228112407) (lf 4228112407)) (node (lf 42336097181701) (lf 756691604588527646) (lf 42336097181701) (lf 42336097181701)) (node (lf 1827033) (lf 884769) (lf 1827033) (lf 1827033)) (node (lf 3227955) (lf 10067214358) (lf 3227955) (lf 3227955)))) (node (node (node (lf 92919001391241) (lf 3473785) (lf 115462277578826) (lf 92919001391241)) (node (lf 3288719405) (lf 1080983768276009050) (lf 3288719405) (lf 3288719405)) (node (lf 114362968260804) (lf 9371864818334892130348) (lf 114362968260804) (lf 114362968260804)) (node (lf 139104933028053) (lf 5460866824533992112136) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 26939175854089) (lf 837759151089598488) (lf 909835981346619442) (lf 26939175854089)) (node (lf 855785096552431766) (lf 8043483061248158040088) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 48933972369429) (lf 9298276025712291807322) (lf 48933972369429) (lf 48933972369429)) (node (lf 9372076526007534436538) (lf 137448349712396) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 87421443301523) (lf 810740302842593320) (lf 87421443301523) (lf 87421443301523)) (node (lf 4228341791) (lf 9297870667660967264284) (lf 4228341791) (lf 4228341791)) (node (lf 104576584825608357357961290) (lf 17248190484) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3162391) (lf 9932963860) (lf 3162391) (lf 3162391))) (node (node (lf 270367) (lf 1144021519816441908) (lf 270367) (lf 270367)) (node (lf 8412670172895966150788) (lf 9297942726354516951070) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925283) (lf 1125991177113255974) (lf 1925283) (lf 1925283)) (node (lf 3547567) (lf 82470351814678) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 873787397950750852) (lf 3457357) (lf 9224281846451064619030) (lf 873787397950750852)) (node (lf 57727649128457) (lf 102265520832570) (lf 57727649128457) (lf 57727649128457)) (node (lf 99135754527527676485861384) (lf 8855274911780210950174) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1925323) (lf 1098986069003108385) (lf 1925323) (lf 1925323))) (node (node (lf 95117487743115) (lf 3473791) (lf 137455463252086) (lf 95117487743115)) (node (lf 32439284441139) (lf 6198808649475800924176) (lf 32439284441139) (lf 32439284441139)) (node (lf 113813078204559) (lf 9371864823832450269238) (lf 113813078204559) (lf 113813078204559)) (node (lf 69826975031351) (lf 7305586267904576503816) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14161191059) (lf 756694358065217564) (lf 9076689904751377694788) (lf 14161191059)) (node (lf 12416622761) (lf 6715371531134182948888) (lf 12416622761) (lf 12416622761)) (node (lf 972894631594852500) (lf 882794046778015752) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 17114816735) (lf 91268994875406) (lf 17114816735) (lf 17114816735))) (node (node (lf 119309428007063) (lf 783720904101576748) (lf 119309428007063) (lf 119309428007063)) (node (lf 516129) (lf 7379535384781250838556) (lf 516129) (lf 516129)) (node (lf 1826911) (lf 882787998994300950) (lf 1826911) (lf 1826911)) (node (lf 3490077) (lf 1107966880112853012) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2617319431) (lf 3473751) (lf 11140923430) (lf 2617319431)) (node (lf 19998916652) (lf 1135017068199903304) (lf 19998916652) (lf 19998916652)) (node (lf 1486237360290627659) (lf 9150566932148176764958) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 139654084772014) (lf 141300801011786) (lf 139654084772014) (lf 139654084772014))) (node (node (lf 7527046286980976582794) (lf 900809545336029200) (lf 891803992932794406) (lf 7527046286980976582794)) (node (lf 134153036562613) (lf 7822131135164449013776) (lf 134153036562613) (lf 134153036562613)) (node (lf 5436448785) (lf 1116994970223034426) (lf 5436448785) (lf 5436448785)) (node (lf 136905775325369) (lf 7231871349203642138632) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 99516339626131) (lf 1134996726765027356) (lf 1098987168515031110) (lf 99516339626131)) (node (lf 137451705696443) (lf 810731501582188568) (lf 137451705696443) (lf 137451705696443)) (node (lf 1777753) (lf 88520081686540) (lf 1777753) (lf 1777753)) (node (lf 3195139) (lf 78072573739022) (lf 3195139) (lf 3195139))) (node (node (lf 1946329101) (lf 819750800632234030) (lf 1946329101) (lf 1946329101)) (node (lf 1515681) (lf 9298140883638609985564) (lf 1515681) (lf 1515681)) (node (lf 778333) (lf 1056818) (lf 778333) (lf 778333)) (node (lf 3309867) (lf 81371109064724) (lf 3309867) (lf 3309867)))) (node (node (node (lf 40133852274697) (lf 3441009) (lf 13154189380) (lf 40133852274697)) (node (lf 4228243495) (lf 1144027565989544014) (lf 4228243495) (lf 4228243495)) (node (lf 1679437) (lf 9372026945722454507560) (lf 1679437) (lf 1679437)) (node (lf 16846315731) (lf 17247862888) (lf 16846315731) (lf 16846315731))) (node (node (lf 113810124972175) (lf 878287699444989976) (lf 1098969576328986662) (lf 113810124972175)) (node (lf 34638307581975) (lf 9372026932528314974224) (lf 34638307581975) (lf 34638307581975)) (node (lf 185823237144659) (lf 9372026965513663807564) (lf 185823237144659) (lf 185823237144659)) (node (lf 140204713140443) (lf 7231790286609372577804) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 17044108140551) (lf 927831144039825438) (lf 17044108140551) (lf 17044108140551)) (node (lf 12685107373) (lf 6346391615862070296604) (lf 12685107373) (lf 12685107373)) (node (lf 16711884953) (lf 1157516373229092878) (lf 16711884953) (lf 16711884953)) (node (lf 3211529) (lf 675621311321653268) (lf 3211529) (lf 3211529))) (node (node (lf 6375858207) (lf 900827139937992756) (lf 6375858207) (lf 6375858207)) (node (lf 1459208065542299652) (lf 6420241643651337650206) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 1777873) (lf 16509747233) (lf 1777873) (lf 1777873)) (node (lf 3391797) (lf 747680004871340054) (lf 3391797) (lf 3391797)))) (node (node (node (lf 756688309946753156) (lf 3219847) (lf 135253487173706) (lf 756688309946753156)) (node (lf 3288703017) (lf 1135039058432458864) (lf 3288703017) (lf 3288703017)) (node (lf 114362968211596) (lf 9372026947921477763116) (lf 114362968211596) (lf 114362968211596)) (node (lf 139104664461525) (lf 630578721601978376) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 82209907356971112272592904) (lf 918823944382414872) (lf 1107994367903711282) (lf 82209907356971112272592904)) (node (lf 1107989974220062870) (lf 6420178589958019465240) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 46734814781461) (lf 9372081028500401651824) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727732019261) (lf 76973062111244) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 819742003801809042) (lf 837761900606865448) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 8523341879) (lf 7379454319987958022172) (lf 8523341879) (lf 8523341879)) (node (lf 138003407855819) (lf 882794047583322132) (lf 138003407855819) (lf 138003407855819)) (node (lf 3293463) (lf 137448886583316) (lf 3293463) (lf 3293463))) (node (node (lf 1319071) (lf 918834390481076278) (lf 1319071) (lf 1319071)) (node (lf 5839069255) (lf 810734800117071902) (lf 5839069255) (lf 5839069255)) (node (lf 1089999767986520226) (lf 111055640870945) (lf 1089999767986520226) (lf 1089999767986520226)) (node (lf 3342661) (lf 1125982378402398230) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 4630585349) (lf 3539279) (lf 9224317875248083648534) (lf 4630585349)) (node (lf 10920940896786848227336) (lf 1116994973108994106) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 114912455614601) (lf 7527172388865490616350) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129722466349) (lf 945864778902454305) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 112711552835723) (lf 878285499884830736) (lf 945847186716246054) (lf 112711552835723)) (node (lf 168229171806259) (lf 7379400270195359711248) (lf 168229171806259) (lf 168229171806259)) (node (lf 14966972615) (lf 9372026953419035902006) (lf 14966972615) (lf 14966972615)) (node (lf 1144050661371822262) (lf 91268592222216) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 15944596496389) (lf 810737553593761820) (lf 9224281871739832057924) (lf 15944596496389)) (node (lf 16711622825) (lf 6862963498122637312024) (lf 16711622825) (lf 16711622825)) (node (lf 48934106587159) (lf 88519813693448) (lf 48934106587159) (lf 48934106587159)) (node (lf 9445881521099733975230) (lf 111060204470286) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 7969714099905612644488) (lf 900814494413422636) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 401441) (lf 8043618171436002656284) (lf 401441) (lf 401441)) (node (lf 6376054863) (lf 945838390623084566) (lf 6376054863) (lf 6376054863)) (node (lf 3490079) (lf 7748515297854340235284) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4764852231) (lf 3318163) (lf 137450094542886) (lf 4764852231)) (node (lf 7315267629) (lf 954875282128011340) (lf 7315267629) (lf 7315267629)) (node (lf 120410416455883) (lf 9372080983420424912926) (lf 120410416455883) (lf 120410416455883)) (node (lf 1974385) (lf 1098989370558283850) (lf 1974385) (lf 1974385))) (node (node (lf 25840603766799) (lf 927831143100301328) (lf 7748542329347709157414) (lf 25840603766799)) (node (lf 1098981675520925844) (lf 6862963493724590800912) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 14027448525) (lf 9371927876426256826426) (lf 14027448525) (lf 14027448525)) (node (lf 9445854497302812229816) (lf 9076545756577952743432) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 117108525703317) (lf 878296495940796446) (lf 9076743951245441122378) (lf 117108525703317)) (node (lf 1548349) (lf 7379535382582227583000) (lf 1548349) (lf 1548349)) (node (lf 5973401625) (lf 945844441829752844) (lf 5973401625) (lf 5973401625)) (node (lf 3260675) (lf 9076689875064563744782) (lf 3260675) (lf 3260675))) (node (node (lf 85837127663781805736230924) (lf 918829992434565166) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 2105505) (lf 9372080982320913285148) (lf 2105505) (lf 2105505)) (node (lf 761937) (lf 13288128545) (lf 761937) (lf 761937)) (node (lf 3457325) (lf 9224470996535902896148) (lf 3457325) (lf 3457325)))) (node (node (node (lf 79791760533807327459983364) (lf 3539313) (lf 137452107808836) (lf 79791760533807327459983364)) (node (lf 11879702695) (lf 1144030864524427348) (lf 11879702695) (lf 11879702695)) (node (lf 42336231399437) (lf 7822230229749414133804) (lf 42336231399437) (lf 42336231399437)) (node (lf 66528305913909) (lf 141303753916520) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 113811198828687) (lf 878294296514854936) (lf 9076897053841562697766) (lf 113811198828687)) (node (lf 93696104730989123407757334) (lf 6346382606463792283672) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 133605361344659) (lf 9372081009808703979598) (lf 133605361344659) (lf 133605361344659)) (node (lf 140204578791643) (lf 107761535320076) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 30238650327047) (lf 981874339568369694) (lf 30238650327047) (lf 30238650327047)) (node (lf 12685058205) (lf 7379409283991684235292) (lf 12685058205) (lf 12685058205)) (node (lf 8255152219) (lf 909805195020738574) (lf 8255152219) (lf 8255152219)) (node (lf 3293455) (lf 9002686729286012026900) (lf 3293455) (lf 3293455))) (node (node (lf 122606218043535) (lf 954862087988478004) (lf 122606218043535) (lf 122606218043535)) (node (lf 125907840344261) (lf 7600833264370896437278) (lf 125907840344261) (lf 125907840344261)) (node (lf 1712289) (lf 909818389160312865) (lf 1712289) (lf 1712289)) (node (lf 3522871) (lf 747680008495218710) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9597722763) (lf 3342715) (lf 134154512400466) (lf 9597722763)) (node (lf 7583703081) (lf 1144052854756982908) (lf 7583703081) (lf 7583703081)) (node (lf 12322848423588720623686) (lf 8043618181331607306286) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 9298276040563618513076) (lf 78074452492296) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 79724190736521) (lf 954852741401444376) (lf 1107996566926999602) (lf 79724190736521)) (node (lf 3825655833) (lf 7379409281792660979736) (lf 3825655833) (lf 3825655833)) (node (lf 102762089264516544363790356) (lf 141301337702433) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 114852675792886373586534460) (lf 1107962482066817036) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 100066162565266) (lf 918826693899681832) (lf 100066162565266) (lf 100066162565266)) (node (lf 12819325111) (lf 7527046286976412385308) (lf 12819325111) (lf 12819325111)) (node (lf 137453853434058) (lf 945844442366623764) (lf 137453853434058) (lf 137453853434058)) (node (lf 3473689) (lf 7453232284685629177876) (lf 3473689) (lf 3473689))) (node (node (lf 1368227) (lf 107214598225974) (lf 1368227) (lf 1368227)) (node (lf 5839052807) (lf 7822239229252087496734) (lf 5839052807) (lf 5839052807)) (node (lf 860231) (lf 141303753916466) (lf 860231) (lf 860231)) (node (lf 3293511) (lf 882787997316579350) (lf 3293511) (lf 3293511)))))))
set_option maxRecDepth 524288 in
private def p34009 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf020d1c1a3068a472c8e2c1fb033a468c09981350aaa155c5f98c21184e0c1c2c7865f237f06fc1578793237b21b43ec4b4f8ca617da599c1fb238e0672598c0bd03ee2cc40f1466b839a0554026804f01de07d405e801d003619ac36dc2f9074a0eb48e0833323760d148dc8af3062e0c4457c919f15f519ae5a781b5039a0554028804d009e03bc0fa80eb017a007400f801b008e00648de83a9237e2cc457f866b07463d9415a832b15f21b6c57e475b813e005a36dc34b07460da419d837f0db62bec58782fb0eb52cc659881ab166546fe2f885e5036a06748d185d70aa215540a883ed238a02ec8df80b0a38b0d74327905ea37b06d40aa91c1238a2bfc3358f651eee194c1798f7505aa2bea335c14b029219ac2a6835d237a02ea1aec35d056d47162f885e5036a07ec0ce91a3238e175c2a88555017602c41f691bf810211ba5a7c1b5039a0554026804f01de07d405e801d003600645a783a5075a470419991bb23722bcc18b831102922be457d82971ec946e61a282f906320c741898bc3178a467e14b836b233e0aa25a7c235036a07340aa8051009a013c07580bd003a007c0238019169e3d947b38f6323860cac0ff91bf017647148e091b915fe2bf41ee83df06aa0d6c5828af90d0a2c3c3308f72a37f02f48e781a2969f06d40e6815500a2013402780eb017a007c0238019239a02ec058801101022d3c1d191bf0296052415b85130a1a41048299055065615a45988afd0b7a0e0406191aea37f0ea41d381552346173c2aa81e5045e2f225a7c1b5238246fc8e081b5234615442aa8151169e06ac8db83551815473605e91cd239f0e8c1d38246a39b47048e391cb95e64726145822ea38f07ec8d185d90aa215540a88bc906ba0a2c1e041a3a38246dc1ab81a2a38b0e9c0aa91c3039a2cc45798afd06fe0e04108822ca38707ec0ce4b4f828a468c27285cf0aaa15ec6124b33875202f40f2838d0b9e16bc2d991a31666030c5a751c183ee078a8dfc14b15fe15348dec4c716870f742184b31875202f40f28383071a173c2d991a31686030c59851b7866646dc0f181a395fa068c60551bb978e0c7457e51b9866646dc0f1819d15f946de0fb81fb15f946d60fb81fb15e546ce1bf8332a3630f1400b51af97d2068c57b46238786188a8c6d18d0ee146b63c491ab90a21ed28d4c5fd20ed469e83b91a58bfa41c23a0c1b30f121d043da8238a2cf459c11b41a383f615540d151a383f6068a8d0c7710e721ec411c50e98032005a6dbc4d91a8710ec69cc80d104921e60d986d10f16213e41f887c90670d4c3ad480b90ca1d72388c7230b421c4228fc5230a3e17323dfc6150bed1eee38986a488070f1420147a38e26185431a478f8e461694388476f8e461c423adc7250b2a0e840df87e50e8b22143c8473d8e5219141d0885910b61fa2311c50b09cd16f60d987890e82203c21e4409904a0c964328878846b0734026804f000209643d182d10b7a08d419282330f621ce43ad8771019a05a423c83fb0811171e44888328b83224440d4409a0860b5e1e28408846b16f40e685c703561704027804d04b21e8c16b82c905a203bc07881f5003a006c69c83a10fc61f943aa874b10361e440df85b70b2608d22e0c04f009a09643d182d705920b4407781f5003a006c31185c08e6b1ebc23fc875109d08d612c8001046a1ec43db87390e8a1d6c3b88811019a05a421d83fb08fd188e0da80eb003e00642c985950c461cd4822823522ce10ea39ac081016611b487445c78b7a013c02681cd04b21e8c16b82c905b603bc07881f5003a006c00082330f621ed439c88510eb61dc43c480cd02d206cc1fd859f0b1206fc3c787910eaa1d2c40d88330fca11fc1d085690b8e14ba311c2350f5e1cd442786268b7b013c02681cd04b21e8c16b82c905a203bc0fa801d00360d3c2de85c1837e1e443a587e51b6e0e822dec1cd009a000402782590f460b6c16482d70e7a05a41a7801b03ea03bc07885b70b7a17042c4858f0b2616541d087e30fca1fa43aa874b0e9e20cc3dd88590486180430386450a5e188c26c884f10ea208239ec34f003a006c0fa80ef047609640da80f101d60064000876f0ee21dcc39a87390e7a213c3d8880b0eba03343008607047206ac8d081bf0f221e543a5874f0fca1efc1d082430e4a1ca431184570176350a8d0c5b70b82164c1d0843b0fda11fc3a9881ea33f1f5c3ec874b0e9a1f943c983a10b8206fa3d1c0010412059c3d1877590a21dd23ffc83f0ffd45be8b7843ca33b465c11c473b8e76000a8cdc259047146668b68786a2ef01fc8bb47498e921ee28cbc7b70e87000c3a28742a32b10f48b38238a31f1cbc395918f2327194c34e518f8c0a463a8c8c8770eb5463e3008e5e8ff31fe48c6c87710452036432880ca3170f1c017846d07dd46263f88820a30f06dc0d851858cba196c8c1c29d22f61362414c83f105146064288826a2ff045400b517d89b60a7c8bdc829107e1f4a8bcc8770f9945de0178016a2eb0b4c14f517390a21f428b8c43b22df000c406916d90ca1cea8b5c07f01c945a68b083d6a2cf1edc8b2c83f1021458e22e843aa2c320243f8c8750fe1457e397872b0d39457603f80ff01c9456e03f8016a2b321dc3fc47b390ca1eca8abc1ff04d5455625c827f0c2219128a9c20b044d) (ReplayFast.packedGroup 6 0x178421f854d07dd2c3639891d68c971cc43254b0b8ca61efa582cd6f1ada0f02581c72f0aa61b0a580c7e507412bee00085270801147e260851f0bc12bce27184e50cae15fa1f6c3c307d91e1661383a08ee307fc11247398c9a1a7a0f2c1f703c9147e20d84a685b30b447c442a9865a0a7a121c7531099078e10582ee83470ddc699419da2f21dc2078c74d10d503be2e68791110a210a028c5830b322c02027c1f501e203bc027804d00a207340d1819d017a05541d291c103c62bcc18f8b0d003a0c5c57c831115f61c9c12191bb075a0cca121c36b0551078e1db83ad05f2055400e801f008e000418c831d06260c845aa8bc9178a2f0c5e98555033e04fc5e6865f0a86090c1a48341178206bc0f1878517961ce42c587710a3e05a2121c727055e1f5c3a587e510d20e8416c86ac83c707e405781c6833b011c00f801d03ea03c4077804f009a01440e681a3033a078c8e68242960314e426a85cd09fe236e4218849910a20b240cc751109217323e0c56d0b79090e0e6804d008e007c00e81f501e203bc0278051034606740f18adb03f22c0c1af824303891ef61a888188487073402680470036007c00e81f501e203bc0278051034606740f18adb16060d7c0fc8af311b2236c05e8019026e051c58291c915ea090c1e0829316161ef43e08b011622071a3e0c58b0c3e1f02588c09d002d2c3e2e784a68f7b011c026805102aa013c5798adb06be472457a8343236d090e396872f0e622c3c5868b0b0b1a0d4432d85430c3a1404121882f10da1ef2581c047003e00740fa80f101de013c0268051039a068c0ce81e315e62b6c58191d3160f07e40e24b03839a0134023801f003a07d407880ef009e01440d1819d03c62bcc8e98b029033164431087c18486119c3e0884b10312c0e0fa80ef009a07340d18047003e0074078804f00a206740f18af916362b6c0fc8aff15e60554075801907820a2c149828515ea2c2c8d780c316062c1c0e381f918412c1e39483490002165c2d88b11160e0dec69981670ee21ce43c28eeb846206ba699c2fb0d2e30a61d0876f184f1f8c447c891111d30862608af90bc214dc2a9854d160e2c340a78b05060e003408b865f0a3e02d42c18b09183f10fc2bd4b1b803a0004390872b0e5a1cbc5888b0f161a0d3432e8307055e1f5c3a587e507420dc41bb81af02ce1e14589c8770ee1078e023801f003a07d407880ef009e013402881cd034606740aa80bd03ee078c0f28389071a16cc60f8b1301862c6a60fc3a7008e2f1e1128b3183fe0842295d0830ad241e2154c34105f60a5c1d0852b055108d644287d6833b055405e81fb033a468c29b85cf0bb215442aa855703ca2f246118c21184e2d7c393813d17e6197c18382350a3e162c2c68c1f18520d9c1e081c706d202bc5ed8349055e0e84295c7d7110a1f9228fc7270a0220b43a5884310d2173429586ac846b0a2c1428bdb235e0d2415787d70e961f9412d83a0834707340aa804d009e03bc0fa80bd003a006c0d186c5046a0be41d283ad2382147c579831706222be457d919f067246ea28fc3ad074a0c748dc8339178d08d60d181cd02aa0144026804f01e207d405e801d003e006c0238019166208d4579851f1a663b526dec5530d8134ce02391cb0036011c69991cf06aa2bf41978edc9a6706d400d80190292054c08b84eb1dba3b94197856b17ab1364599c1b30f0f2094335c8650f0d147e023804d02aa2cc40e680510032006c00f801d03ea03c402781a3046a19ac0fa81cd02aa2cc411a83a30d8a0cec28f466b808e013459881b5166619ac1aa851e966701340288aff009e2bcc36280eb003a007c02380191666474c6b68d6f07820a2c1498af516163dc438191da966705240a9800d016202cc14583dd1b7a36ec82083c1065e0d5c57e466b8d8a0ce428fc33115f908d60aa81fb234647142aa866b07461b1419d83311815068e11a81b5039a0554028804d009e03c40fa80bd003a007c00d80470032068c28f83a5075a0ed41dc91c116662f545798aff062e2be41a591d91da92f56009831d0626083c76d4b33836a2f54579831716652f561dc83b7075a06d40aa8319063a0c845e48bd3178615540cf81511dbe144c775865d0e0a2f5228fc1a3039a0554028804d009e03c40fa801d003e006c0238019166234cc1d3851f23a208bc57951df89a6046a8eec5430a01476e30e8b0ea3b3054c76f83dd0a262c042c981bf0f2a1d3c40b84670e0a2c3c30d8b0b23af1334325451f8032011c00d801f003a07d4078804f009a01440d18155166234cc1d181cd0a3e3b540da8b3302963b7c8eac513056d147e0aa91a30a6e15442aa855718463084613858f0e4e47545ed834f0a3d47561d383a3049d34ce0e68155017a34cc8e88af3239e474e1d7822ea3a307ec8e24d33836a05543358b33239e0d546998afca39f46dc699c32b1db92cce0a48ed48db734cc69883c08cd706d40aa91a3166614dc2a885550aae2f6c6118c21184e0d3c2c787270a3f06fc3c887930e961d34421882f0a3e13fa0d1c1cd02aa0144026804f01de07d405e801d0036011c00c866b0db6068a8cfc34b233d068e07581b5001a02c40fa80bd1662068c1d491c5239b2bcc8e5c3a7045d47160ce91a3238a04cc2aa834b17e5376e6ec8ddb0781471e0fd91a30bb2)) (q (ReplayFast.packedGroup 6 0x33928f7c5dd0f2233440438476a3db0c34356818b10e247ae4258780a3d3020c00b4e0986ea0e82668c353037d31be08b84e4905b31bc4168e0908223842627c7310e56313c3068cd0989f1cc43958c4f1999479e2e680f90e9e211a8f2c7991081475e3be886d10891d3e3a787668f3322443cc51bf8e5a1cac67185dd0bb238541e68427199d399601883ee9c97062c44281be9bf736946fd83b907560bcc73282d501591f663ec82ac9c571cbc39583b907560bc468ec64d0d3934660c6811502f5336e66d8aca9a0707fc1134cdb967a2ebc6e94c6f905a104c6374c9f9c56392c2928e64975f1cc4396872b175e327c67b4cd78ace472a645cdfb1cca0ee41d58c8a99a72cf463d4cd18c26315a604cc590c1a3022627c60f189d332e397872d027e04f43434cad8e5a1cac3978cf90e6233dc2ee85d90862333c30680571a41328e3488ce49943051c33e4c9f8c3e31ea5d7c7310e562eba637c40f1c493146398872f0e5633d45a88c57199a184c604c05b1a412ebe30d862118ed04de397872d027204dc3434b4d87720ecc8ea82b495ab1d4c3b54acb967a1cac3978cdb0e5a33743988cd7077e0ef41dc83b318de187472b860d0c1e332c628822f008e01cc0368ad515962ebc0e387310e56335c56a84bd0e5a3374637861d1a060d4413d8721010e02d45a680fd01021d8c604874b11061be264dc72f0e5a176433f86870ca2145a64cc5dd077e0ef405d80b900fe044264bc1f1237d322e6458dea992b0b2c39e4c8b85e20b4c0564c83877231961d982b6969b1cbc3958cdb0e5a33741dc83b30cb2197432d8c8b19a20afc08e8147028a2ebc5a681f10b2a0d4c0df854b061a062c442c791110a1dea623c74f10b13026362872b0e5a33742e983b307560ce42bf8cad0d96334a5c7c659057d2cf61de83b3048d2b2e0da823b0c3a022405d8d46941708bc107482d9a3a34642068d20902b1ac420b886f1007216c40146878d0e1794340475b824a048c5c74211804e005a0edc7530f5902b63958731193e1cbc65080ad192a05063068dcc815b1cac3978ca10e62327c3968ca3141617742ec8141008e02b464b861b03b6326c32d8e6308621cbc39683b9076617e434383ef00620ad20edc1db07c60f2c3958731193e1cb465180ad192e186c68184b50b220504023872f1942282439083bd0772395c3078c47045a08443ad8087105a119c64188150e96210c42a85cd167a2b2c1408642967b1cac2ee83bf077a044406c80d519311d6e39580ad192e050402385dd077e0ef4089875b159520b63958731193e1cb465180ad192e186c1df800d00fe30a46b38c09039a05fc6d241db8282011c2ec85dd086102b60a080470bba17645a1872b0e62327c3978ca103b6311c307830b0282011c3968ca31412282c39085dd0bb20efc1dc8c9b0cb6150c2c686b110d21d2c41691e50c3a31948eb8acb00aa2cf40d291a3023a045428083cb08de11dc04080ad002d4796395872f19421cc464f81db188e183c72b51cf803e0f5a64ec081002d320e0a080470e561cbc6508a09141617641df83b90a962cf40d28135002d076e0a08047077a0ee411741418e561cbc6508731193e0ef41dc81410c1e311c0ed822e8eb71cac3988c9f0e5a328c30d83bf0766351c04591ce83b71cac3988c9f0e5e32840a0860f188e01cc5658075167a47b48f583bf0766076c3ad8b9518ca02248e74b95877a0ecc127475b8e5a1cac6518731193e0ef41d98d470c3a093c63241db8e561cc464f84bd0e5e32842a581f3077e0ecc04380fd0eca1d9c3a6874f0efa1fa4423818b031204740ed81c51729076e0aa872d0e56328c39085d3077e0eac2ca83530b9a0e840ed81e718110506395872f19421cc464f872d1946177472b861d0c36319464b814123de47a423b8087014e02bc5658b9503ea0a042ca835323ca1d8c3a58791037e479c29e8c9c82831cac3988c9f0e5a328c30d8c970c3a31943978ca11412282c2ec83bf077a0ee41d9830d060e47b459e8c83034a468c0a0824f022a1d6a8f7cd210e561cbc6508c9b0a861cb4651865b0e421ac4435874d0eca1cc464f8e570c36325c30e8c65077a0ecc8f5824f23cb021c0538acb03ea47928f6c30b061a311c03a8b3ca3d709fc1408c4700e62b2a8f4c72b0e62327c3968ca307ba325c30d8e56a3cf1cac3978ca10e62327c3968ca30e4217742ec83bf0766047428e81c50cb22e5435891db036e21ac30e861b0e9a319464b876508ee029c565828123cb12f407e51e38d8a0ce28f0c281097a191a8edc3530b2a1ac437f886923b3221444151d78bba0efc1de80a702251fd641f87f48fb31f644368886a3a71d4c3c14c999932169c60451d1877e0ecc0e351cf838e2e52375c6150dd547361d983ab231e0cda8e5c32d22f9472626d88278006209c428873ea38b17742ec802f004e10c28ddc3312373073460a51b78ace13628d7c32d0539467e39585b10bc145e61c181e8a2af0dcc17d83a09f131c9c29e85990b9934ce07887e681df03bc0df4c298756174c0f44c27841609aa46dc5cd11b614025e9c5cd17a61c32610c5cd0ede2f4e4478840979b0a14105822c979707e41ac837f07812f261a48c2883c70e1c0f14bc395e615ea5e0c3b5074a455a58dc64f0bed2c462a685188a3f0f0c26085ab0a3e) (ReplayFast.packedGroup 6 0x282a442cacb175e221256bc72d0e562efc39085d30dfe1be42c386c50afe2ee2564c16f0e5e1cac663860f189929ee0d581a718751ce639c8c8a94f30cc411b4a0b8e621cac31a48858e560ef41d98d4704962214555809115912216045808d17051f5e20e80788f232ebc6a3477d823a0afa3adc029002d085e0608d6682df05bc1de83b907660eac36d8dd30e561cc40b783b3077a093c1208c7682df1cb4395873119ee1cbc67a808702de2d440f9854b061a085c646875b110a0efc1d981c50eb61cb4395873119ee1cbc67a8217191a19745058a7914f6333400b8115026e369a3adc72d0e561cc467b872f19ea085c646865d0eb630f40b78b51061a152c043872107720eac0aa8159015a0bcc34486ad10d21d2c3c887d70efa2eea3ebc1f30b2a0484668477d8e561cbc3988cf502de2d44186854b0e421cb467b8217191a19740aa875b187a056405683b907560bcc34486ad10d21d2c44187d7069a282c53c8a7b077e0ecc0e2811d055a333400b813919c2163437d86c5065e47ca10bc21718ca1cac3988c5707720ecc64182b50efa328a10bcc6515ae1cac3988c57042e29e42ee85d907720ecc2188047041e320c32c8c510569330e0f98e4a98a31cac397873119ea05bc5a8854b03e61c841dc83ab023a1df48f6868905e52b5e505816f00fa31423bec11d14161cac398875b187a1cbc67a816f16a20c342a581f314f21cb467b8a7b0e420ecc1d58155022a061c00b877d0e9a0ccc3f38cc3068e0dbc1d0827d04ee2b5c04b8c7698cb0ee46328d0f023a1cac398875b187a1cbc67a816f16a2152c0f98721077a0ee41d586591a66364c0ac80ad05e61a248f68d4f808e08ba651c72b0e621d6c61e816f16a21cbc39683b9075617e45a6867d0c9a0bcc0568159194534ce66d811d14161cac397873119ea05bc5a8830d0a9607cc53c872d19ee29ec0aa8115030e005c3bd809d0e962eec0a585950a2647ba687c3b907660ad239cc72f0e561ce2651c72b0e5e1cc467a8ca31b513416397872d0a12194433e4ced874206243f38c8190da1df2505c3bd0772009c117802702de353a3adcc8102de1cc43958a7914f60ef41dc83ab0eb6282c1798175002e009c8e2822f18a1282e3ad82170ba60efc1d582ed03cd1d6e0568c81042e1cac3988a7914f61d6c00b8027141522165dd859502423344442818699cb1f9c1d04a0b877a0ee4505475b8e561cbc3988cf519461d6a640c3bf00fe30a23adc5d3077e0eac3ad81e68fb70efc1d981c48eb7055410b82010e561cbc3988cf502de2d44186854b0e5a33dc39083bf07660eac08a875b038a19645dd86ad0b2a0d4c43388690eaa1d2c3ed888305be1bec1b591f4842f1cc43958a7914f61cbc67a8d571a0a320400b8217187a05d40568ce50d461a446f68dff231e4734736832f1985085e396872b0e6233dc1d98d051aae29ec53c8c81002e0efc08a81c517760d4c0b78b510eb619640aa872f19ea0c342a581f30e420ef41dc83ab19da1d2c3bd87e510d2062435886ad008e1a2411682f118ae02b410b8e0899db1cb4395873119ee0ecc6828d5714f629e46408017077e04540e28bbb06a616540b78b510eb6196408c87210ba6220c37d81a90d8a15f46764c818e621cac1df83bd075601fc687826b1852320461e80bf15ae026404b8acb175e34cc6f5475b8e5a1cac3988cf70e5e33d42ec83bf07720ecc08a8119057214640e28c8d19c21d6c32e8d869a0b05bc682872b0e622d44398872b0ba60efc1dc83ab03ce0bbc61e81590159355e0b783bd0772009c1128d4fa38a3142687c72d0e561cc467b85d307660eac03f80811aae463c19c857f1ad6330c3658cec9a0b34146ca8d331a9e1cac3988a7b077a0ee425184050c6a185c6cc841d1b4208b4687821518ad36666ce8da50bba3664237845d159534ce398872b077a0eac05e825904d63202682cd950c0e366a665cd33074121ae0f9818b01fa1f7e3be886d0ec907660f9886b10e21d343a887650fce1e0407c83a103b2061a0b7cccb238e0554398872b0e5a33dc3978cf50e4205bc6828171023230f45dd8ce5015a1a8c29e869106020dd47288dff0352069c8c28cc30d5a473443982df0ea61f7a8e3ce630e621cac53c8a7b077e0ecc1d5801700fe33346148bbb238e30f28fbc26b0c6d47d636291f38672330a8f8c8910fb5471e0d383331985398e2ec83bf077200b401381a499970ef41dc83b30756332c8e34d05877e0ecc09881c4999b027466d4ccb804e021c398872b14f229ec6658017077e0ee42ec81a1023a1cb4395873119ee1cbc67a87210ba60eac08b8135026604c40f38ce1191a1a1c5dd8c3d0b1a196c1a68d0519a21e5c0d4875119da222c2be86c50df5332e1df83b90bb2068408e872d0e561cc467b872f19ea174c1d5807f03d630f46668bbb027e332c04e809b19c22b2c63b865b0c42398a666c1ef010e1cb4395873119ee1cbc67a8721076616541a98cd10f221d2c3f291f318ee333462b830b04ee0e841ba836f015a46cc6614ccd8e561cbc3988cf500ea01bc66691f115ad47ce396872b0e6233dc2ca81ef010e33443c8874b0ec60d4c023872f19ea1c8404b809f15ae2b2c25b80fd01ee09f462b8075199a151c0ea80eea3e31cc4395872d19ee165425d87210a8e07c442185cd0b46))) (q (q (ReplayFast.packedGroup 6 0x183c62c807315b201d45a9806d0bba176421380510e4235bc3a88c8323a2054a3a8c0870e5a1cac1df83b307ba3374045874d838e2efa390c0510e5a1cac1df83b9076604740e48641857e2efc0908c8e8b8b1cac3968cdd02de187c8df45bf8246163c66144fb808e0144396872b0e5e33e40b783bf0bba17641de85c50b7e12f425a8ad919ba043c0398071014e02940438c5916a631ec5df830b069e330c09186408883110422d816f0e5a1cac39083bf0bba17642e983bd084e13ec32284bd095e12d456c8cdf19ba043c23684a689f7110422d80470e5a1cac3978cf910b2217c42d87ef0f5a13ec5a9807518b21d2e185821e89f71dfc4378d011c4a1cb4395872f19f21c84186854b0d5e06242968ce888b705bc396872b04fe0a0462c807315b1110602380510e5a1cac3978cf902de1c8466784b90a8e1a0422d8b53031a39646c08441082e2014425885d0c8a45541408c5900de2b62220c0510e5a1cac2ec83cb09fa110222dc72d0e561cbc67c8721061a333c2a380470d0205540f9818902de12e43c187ef109a0efc2e983ab08b6173427d873983d230fa27dc1d51ac9116e0b7872d0e56333c25c80470e5e33e42a3815503e60c340c487830fde201c20b83cb0e421e0442588710d6206040288a7f15020efc2ee85d9077a13ec671851d0052045403c8017021e02640408cdd08b638da340c72d0e56174c1d583bf03d630fc6b281cd1b41190608e84418a3a338a202c85d0283212c3b4413b850212f407c405180a20efc1d981c50e561cb409d8c8f00a2343a09dc72d0e562efc09d80510cb21cbc67c816f0e420efc2ec83b905420c1c64d83cb02822d4c0d28047088210146674441897218342a38814880b04ec0288c9b077e0ee42ec81a500561cb439786870e562efc1ee807119ba2b640458b3d01761e420a0c72f0e5a01443958cf902de04843048d8082771cb43958cd30bf201441df83b30282071409d41418e5a1cac3978cf90bba17641de83b9045e10c46278dcc827704ec04f823b0bf217740a0846f010202c4396872b0e5e33e40b781330e5a1cac3978cf902de01cc0eccc590c1e37320a0c23b0e5a1cac3978cf902de337464c80bb0c3e395c306860f199e01cc62c413b8bf20144396872b077e0ecc5ca8885039231ec66e879101222efa04fc72d0e561cbc67c816f077a0ee48e28e63004e333c5a9822f1811021609181c5177d0146396872b0e5e33e453f8a8102de17742ec8cdb013e021402885e30bca17e4202846f084e00b40408ccf002e183408b81151c4a04de7238da10a4e33a2028c72d0e56027c02880850e5e33e40b785dd0bb2109c099c141199d014604f8085023a1cb4395816f0e5e1c842e983cb1102144c671867d0c9e19342be8cf319d2135464f8cff1c8e1904028409f972a336c08e86590e5a1cac3978cf914fe2a040b783bf0ba60eac043802d013e029c0578ad9177e0a0425e813708da005c08a81e7187e02b4326813b19c61a042a1813316a60c34656804710d504ee08a80ad0d1205bc25e8281023a1cb4395872f19f21c8409d8135191e2d4c183834b0a96076435641378e561cb466d80af177e027c016872d0e5629fc54083bf0ba60eac00b8117022a15ec0f38cf3035230fa042ccdb010a021c09b8081013a02642208dcd0e5a1cac3978cf919b605bc2ee83bd0772183c3068c59199e08bc20e846e888319640b7872f0e561c841de83b908822ef45c18aab04f60d4430e81f5097a2b5c441874b0ec6215407e91e1008e183c1178b7a8883336c08e865902de1cbc39587210bba07c42ca8353037e206c3c9861d0e9a11bc63c882f0796144c8ee8c70826f1ce41e28659010a00b408e80870e5a1cac39085d3077e0eac00b8137022e04540f38a7b18f62e0c1a981f10b2a06fc3cb875111161bec362857d088129ee1d585d3077e079c0b7872d0e5629ec30e8c3f015a19348af40ad8e5a1cac3978cf907720eac1798ce9015a1a440b18da8969b1cbc34e4a7b8e5e1cac68e8dfa90371654668881b0dfd1ce60b7872d0e5607fc53f89b31c56187439c47918f222b2a442c5dd08ed22062fc8d049037222c3f2c84b0f2d1e8632685f68eab107403e4561a3b21f92202c5dd080a17da042c08507660eac19944818bf217da223c7a114f6111a202c5f908ed02160428a0b0901021620283b3077e071c04283c50e5e1cb439585dd0ba60ef432786e70bc617bc30c867d0af611cc12584dd110a101c00b8067022512061d983bd048a05bc396872b199231ac30e8dd2880b1014396872b0c9e1ba2202c3b3077e071c3958b51141632fc2408c290809120650583b3077e071c5a88085017a1cac3968cc906a6165465f865907e205bc39085d3077e0eac0d48c1d03ce2dc45a68e550df615a42b088811c861d5424b881b196212bc2404b4d878a1cbc39685dd0ada15ac71a8497089e11542f185eb0cfe19f45a6847696e30f1408c865109d1282e1988a0a96a31cb43958bbf17722e9c3658a0b8656380a042c3bd0766092c04247a196e22ee40d68ba68ea71d4c3d04447997e10160d48c1c810b02141d983bf038e1012220c72b17ce06a463a440581060f142ee83bf077a11cc5658885175e044c0698e3d1a8e101422f841d1c2902161d983bf038e17741de810f172a02144428441088e) (ReplayFast.packedGroup 6 0x3da356c7270d591be639286f881fb07d407e40f983ea03e20c5c1f30315061e0f98186830b07cc0c2418983e6062237dc7250df51bfe39286fe8dfb1c9437e46438e52190a3e4c7ef0f91201642588388fc3212c402479f90961e7a3a3c7e10e8d1f563f087d48f1b1f843c6478b907e1e2a3bbc83f0eed205e42d881c902b216c40b47c590b61f12408c86d1069201e448883c8f1321443c4476d90a21db23acc8650eb11d5e43b87568fdb21d443045cd909a17323f5c8470b991fa642285cc8fcf210c2e647e3908217321d0c7eb07411cce3f483a080071ccc00147478e8e000a39bc73700051f6e1e1917681f707d407d41dd83de0772216c4b9085915860fc85608fa31cbc6de444183fa110210bc02f042d02161e3808482670d34099413b83ea04ea3e1c3c31cc91ee61e48c6e8f5b07dc8bc435d862e0d72089c1fd022504460fe811087d70f0c1f5410f83fa043a0e1c1f90385071e0fc81c688a30f1c22841eb83ee07aa0f3c1f703cd0fa61e183e887df0f0c1f744e587921392271c3c909c513861e484e08f531ca48aa4407878a101a273c3c909cd13a61e484e8889b0f1c2264455878e11520d2c1fb0349067e0fd819e834307ec0d0420d83fe0832227c3c7089d114e1e384528e0b1cb438246c38e5e1b0a107c1ff041d1b0639786c08d7f1cbc35f46bd8e5e1af235dc72f0d7507a60fb81e88e3f1cac38f47038e5a1c0a3cbc3a10fce1e4e43687a88eff0a7c3bf823684870e842e682430fd91e463f183a08f070e843f787ec8f030a7c11c877fa3561f423bec4a305ad1dae03f80ff01691da607f80e08ecf22443e1476385820a7a3afc11905e51d76369884f10211cfe39f80028ea320fc3af474d903a216c41b473990a221ea390c72f0e5605bc678860f18a91ba6398872d02de33ac3648cb88dc738dc340c56d087919de369840909b519a63dc86d30fc221fa323c6cd0d960142322c0c101862fb2320c1cd00760334001916d0eb917660f881230612062a2e2c6690cee17da216c72904fe184432341998332053a215c42b0bae10b22b0c0270052070a27dc4c70bc1116e39486448883133c08741c983f207220a9c3530df905360a980070299105e2e691e503b90efe1a6872504de18848ab856102650afe29f815b030d07660fa808b0b2606fa09bc1f1069e02240df41338e4a163433086fe815b000c8cc81ae813f19441e481170a1a139a04ec30d0a9617348eb8186810b02042274051810a014404f809d00fe1cb43958a7f15020efc2e983b30756005c08a81170666079c6648c3f141602b432986e70dd218642bd40518e5a1cac3ed8051177d02162ee808508ee04ca028c08500a21cb439585d907720ecc28e8ce31ade04ac3b141338e5a1cac1df83bd076633741258c7b0f2202443a64085813a02f4396872b0e5e33e40b783bf0bba17641d98133057e338c2a181370c1a183c6678c59085e01cc03a804708b62b645a981f5097a03ec186876710b61dfc0c5811d010904de0ec81330e5a1cac53f8a811c4a105c6c08031026e005a20bc72b0e5a0afc671872f19f2014472c865f191e0ee41d9877c857f0afc6e643e38062005a09bc115022e04da15fc1d90266027405e80510e5a1cac3978cf914fe2a040b785dd0bb218343078ccf18b210bc1ee83e300e6011c22d807519ba005c56c8b53096a07d4186854b01f61dac3b387ef10b621343bf818b023a146426e8ce919e616147c441d98266027405e872d0e561cbc67c816f077e17742ec83b300fe071c5df81f11b9a18343078ccf18b210bc039804708b601d456c8b53097a0c342a580fb0ece216c3bf87210315071623983e8826704cc20e872d0e561cbc67c816f077a0ee411781d8813b04cc04e80510e5a1cac3978cf902de17641de83b90766071415f8dcd191e183c62c822f083a01d46b7851d16a6049467141c582661cb4395872f19f205bc6e6860f18b20ef41dc822f013a1074395872d00e62b6408e845b09f6011c3978cf900ea2d4c2a5830d038a21aa099c16f0e5a1cac397813319f10716043872d0e5617748e88477177e022c66e40a98caa457a04ec5dd038a1764217809d0e561cb42ee83bd077e07140888ad90e5e33e40b78ccf0c1a359469080ed1a890276396872b077e174c1d58739013a17741de83bf038a0444396872b0bb202a40168417042e10a44168cce882f1cb4395809d177e177439885d3094e06a40d38cf3199215fc3718634842f11b404080b281531cb4395809d177e021c2ee83bd077e07140888ad90e5e33e40b785d9077206945a980a90796085c2178cce842f152c25e828103ea183402b80fd082e02ae3b587ef100d02a6395872d077e0ee42ec81a516a601442ee84290a3a333c67180570246342a04ec0510e5a1cac53f8a810bb2085c0558c3f013a005c017802d015102ae1df8c28815302ac054851d0b8a31ea10bc4410fb605bc396872b0e5e33e4667860d022a1a0204ec72b0e5a17741de83bf038a044456c816f0ba6020404d809d094e31ec66e8cdf0c3e085a220c5dd038a176421741c58e5a1cac3978cf902de0efc1d98047088218343078ccf18b2116c03a807316a62b64186854b097a1d44435811d038a0474028872d0e560ee41d986408ec70afc6474751810e05bc395872d0e5e33e4220860d199e)) (q (ReplayFast.packedGroup 6 0x2c5e5e28c4502b62c5a323c6471b8638da564c7f507b1191e71b87310e56191c31b85eb0e5e17f434e8e408c8f2b2471b872f0e56174c1d983ab0bfa39040548b4d1c8615e419a864704161a8a5a6c3b90ca633ba1deccbd034e2eda1dccde507722d341de4ac9959238da1dece410bfa38da1dcc5e30e561cc431a84790bca18dc1288cc1077a0ee41d983ab1c56376a311c1170c4538ae2f187310e5618dc128863508f238962b6833123291dae013876a815702ac20a4e158ad213625a6c72b0bca2d32704d167087537962f18da91c1217948af8de51c4938262ff8dcc9c0715ac8e54dff810603a23a8c75101992fee6098bfb02ba2bf26fdc08108da11426f6c05710d537ae12380b09b8717fc6e14de9848e02d26f0c65719df0f1430a8cef03fe17da677c7310e56185431a87310e560ef41d584a30c2a47da662c3bd07720ecc1d58dda99831cb439586e50dce156c191919498a7089c03d4c4ba2ca10ea564c6011bc11c86374860919dd191e6258ac90c8e1c82625c7310e5e1cb462986470d8e3304662860f1895314e39686e919de183c62986c9189133be397872d19de1b2465d4de58bfa17fc7184dd38e621cac1de83ab04d6127431a4dbd83fe2d3a6d4c7310e56125431a46698cd208e26d3c17503cd36968ec87e69b430f2c05d443788f210da44bcc47112d367640b88969b37070c0e3835f029d36662e78551178536561ac81c69b27037c6c04d8783ce07a408a91e89b030e340f44d6f80ea0c740d24d6b870e359e18982f09acb0a1c0894d5784a221ea663c7b3198d351e22e83db087613ac2ad84e69a8b465c11b4d4184a20b043c04d3987060cca53fc03514fd34ce32583af0e0934860f380e89a3b350469f83c09a1f13243254d0b89ea3e1a679ccf30fe6203443a84389a0b15440d04d018986100a5a9c03716a533fe3c2870e94f7104c53d4cf9901a10ea67bc639052a039264bc605192d20e60128003107133d62ad84d899e70f54675c40b080d33a622b83ee8ec71d8c5984ce386561e02670c01f1d3d33761ed84eb09cd331e00f80350e7508fe11f8cc698e300e46384cc78c0617f48324cb188ba0f6a22cc73b18ee203422c484d853e0f9e8b9873e817702ec00f801d1ecd02ee75180251d0902de05d8005016d08fe2fe8cb1047e195c0ff83c90c2a17dc6e68dcb07ce415c2fd884d19c2141466e8c99891a0b5a426c45d0bfa046408b8fcd20923dbc16a832b004a1dfc14f8781109a09043e9917304a22034773874318ea10e401d8eab08f2457479143e78bfa372c6e68cc707ca0f9c1f08c98998f17f46708119022e3f348248f6f05aa0cac14f87d322e6459463a8cc71d55338632b84e499bf12346264cdd8ae6211266dc6ef0dca0d6c3824cd3804e01f2668c32b053d333e1b08704999b0b5414f423f847e33262fe907a998f10742018479087200ac22b83e885ef107420342f585ee0e9417a4cc3804a3d9265fc0b305060d8c1234cb18c0a327a656c50907d9328e00183da993f17f481b4c9b8bf214241f74c998806127c1f484030a0612342f0445988b210e22b9c5730bc1325e30185fd2169323e2fe90ac991b17e41f54c8b8a12320e272800707dd211632b84e8847f211411f4c7b8fe20f5a63cc2411db931de00183d698eb00d400e873e98e300cc78e4c6f887a34e426c4c6b8c2a1202632c56910d9316669c843c8ea31d443db4c57904e135a62ac3ef09d61362628c2d7080e11e42058c4fa2d210e2626c419080530fe589816c987b11e40e580e898771214614c8170fd530762ad84da981300a403e40038fe2000a5f3c2f1177f0c4c0bc423f8c0a08fa5dec0210e852eee07f807a97731aa43314baf80661d1a5d3c7750e7d2e56019874297071d0c3e9829a96f71d1c409843896a700743a34b5186220bca59ec64f0c2a1bbc37687190e020f02579c2a705352b662ab814e95af0d9c0e44aab8e2e18d2434c86923b21bea540c7ed0f9529fe00e874294f711748e74a0b9d1e007c7e248918a4a14a47e348858986220e149864a9073117427b883890f70b045984877887a21d623c82d690db10f469c883290cb1174430c56910b7350c41948458bfa2114824485988f2203421e4851806a1d0a427c267041921363f9873b07ae00ec2058f230946100a422c845109715a4419832b104a45f43d9884785821d6611c8251166111662058479080503b627b8458812700cc076801b0e761d6404948458bfa180c34c904920ca210e16b8479106d12061e1864f0901210640c8898907f09743e28732907300941ed462784821184313423f8bfa08fc8504459804a135c163d18907b508fe2fe860321aa20e46f48de5065615a4419917d104a0b3c163866b0f6620340d981b1046e08e421e843b069e08fc2d380c708b21e0c40f8484907b118421c48398bfa180c85a869905ae11e485088378ad20cac21e8835853e1f5440948338ad2136a3e1c5130bf21f0a077c1f101dd07161e181c4813b07cc04e482f8696325a416c72523b5078e18881e2903b0f2457945bf8a8a16fa40dc1f1106517662a285d8833300a40cc475580561d5215fc1f3057d054e39281528fdf07c466846b18e4e1ac2357c7270d5d06fe0f881be8e1b1c8c386470f8e461c3a384c7230e111c2e391870a81eb07d407a40f783ea) (q (ReplayFast.packedGroup 6 0x7dc0fc81fb15ca06a457e4399872a0e4c1cc85650abe07dc0f681f90bbe0eec2a5881910e2217432586ad0de6190c60b81a917410c9e36285d507521b1c38f868907621c0c0fe81f703da177c1dd81fb0c9648341938c15159e32f45a38cbb19721c941a9830d0a960a0425e8b0915aa474c3c181d3039e0ca609d81b7030d0c9e0fe81f703da0c9c19486c9034e30dc61c8ab923f230d2906c1fd03da07e40fd8b9f176e2ed45538aef17660c9c19491f98e4a0c342a58281097a1e0c584c87310be1ab437986429083069c2ca8c388d9307dc0fc81fb1612069c57746c787621b1438181fd03ee07e42ef83bb088e1b243638acf10820a04905484183f22e7c1d886c50e0632f42ca835303ee30542d4837d0e4607b42ef83bb10821e0c44d876f0d1247e4905c64b197147e60f681fb168e07f456785db076e12f4121854b0d8232ea420c1f7182a16a41be81fb168e07f456787230bb60edc0f6830d060a32ec6449209197212f436091f90d1232cc3b78cb50a722102904c5df0776192a903c0fb0e631d3c39946c983ee07e436686c90e611b1e0fb81f90d8e1cae3958c1aa40b0ec41dd8246a40704d40d0515788da00bc6fd845322ae147c1f55201804a04ac1ed4deb87760ec40fc81fd1bd547fe1268f52a0b747fc7b984f720b547fe27a84f91ecd47f60e68f249cc732647314b5f83e207d40f78a9500e22d7a8fdc5510349334e0878cd3022147e618d86750d8547de14681128a1f143c19e51f585da38c28f9c001039a059a3a8c75104712cce8df856b166547be33581b2a3db114c25f8454a3cb00ac1f451e18482118470451dd902610f28edc5b50e3d475e236844ea3a3106c1f651cd89ee13628e3c61708a9456e013915a8813136420486d09a1b001c0594c7d83fa07dc0714c41893a039a5bbc1fd03ee2d2e24b80e2966b00b40594ad38c9618e2559c40f00952a3e0fb81fb023205e2025c007009607f40fb8ab303f62a3c0bc8ad302b6364258cc18715ff3204672404ba38e00b402583b1076e0eec1d48b0486730ec41d4833887730d4c37d404ba38e47345bb8019000e00b40138dbb03f607dc57f81f915ce2e1c59a812b1696310458c83b902c2012c6864c41876e0eec1174b35876e0ec40fd8b3497e708546e54b8783f607dc0bc4b35856a2cd25bbd1c7004e00b40038005076e07f40fb81f9077607ec689818300aa36440bb8bf316be2ddc112820b01c2475c5c34bf383f607dc68981831b2205dc02a83b703fa0eec09091d118822fcc112820b01c231f48ebc0bf1aa547461db83b105692b2656487d28533048414c51cf88f2038a8e6c02f238f0ea41dd83b707621b6a68dc413081a346a8e2c317061e083a8dfc56b09b509360e68f00849309241d7824c96f700fc23e8b7aa3570a0425e845a8fbf0c342a581890fbe03ea8ccc5df0bb6109a8c7c0bf06f207725e6c3111799462618686aca30b0f4426b51798b6a07aa8bbc56b09b145b62a68406a2d3135c8b3d18907b1457e03f826301c20e2459851578106125c2284d01961a34043255155a3b21e9a873c619169d435630b90b5893a1142173c2e716613e2629384d69cdb133c0884e658626083a731c431080d397e1c885b503d1396632e8ff29caf10341eb4e558b5a1b8438f4e518dd61bbc32787049c970e2c38f4e478c6a390e31e8e418512192a71ec31305dd31be2b38c6e9c6f369437d46cf8de61b3a71ac78d102538c61338b309c5743cc20790e680c3060c030486d8ace21b2708c5ab09d137962bb88448f2f1e5c10c4de18b6616d431e4d71836e35c26e9c3db231213626e6c0310295370e389869c910b18dc31e8885041936a62bb845299e3117421c4cef870616bc0f34ce780fe03fc013876b016633661b18b0699ab18d406c8636998b0c543614bd38c3a2f4a660c1190caa1392655c31f0d85086e0ed87830596086a621c36b05f62c02615c17303412f96183865d0d592f4e13d864296fb155c19081a495832df4045809115812df65be808d153d2f2e2aa817a975b155c0d04b738aae1b0a58acb151886048c5b94b4d8c2a1c0a59ec0b901660a3408845e18076464443a80cc80a3014459e457380a215ca27dc05109f5147e028851e878301445e5433d80a2178219dc05107810af619d83a306790aee15e83ad05752b2e01381950dd10ee600183d880a30ee42f580511b522d32440c55b08f21152398c3bd18711cae0d48ba4877301441e383b90e621cac30b86370bee07fc6e947638faa0a72397c991131a18744b5472d8b520df45e945d386fa1c3a1d9cbad1856069c65543ab96ae2f940d58bd880a32d341dc85d300a20eac6f0857a87571cb439583b307560ccc37547218bde17cc19986e680a3014466246e981fe01e2371c2510ec5191e12887808bbb0c342a586af0af3116c0b7cc4710dd0146323856d0d8a174c2bf816f00a21b141d983ab06721c820b7c0510e5e1cac0b7860919e102a619287b3046e18843684051969a21d437186470d8a174c40788130e721d2402885791c8e159c1988e570d8a0ecc1d586d1046e187419a86e880a3204c3a480a91cbe014472b86470e621cbc39685dd08de384422e8acb0d16336466a86c90c3a08da028c0a91cbe395c397872d1102396437980510d161a4c6734c45866208e25a6cdc31b99) (ReplayFast.packedGroup 6 0x18c43198b99018203f40268ba3026e2e445ce81590a7e105a026c54b009903f60fc892512460ec42c38583174a2e6c2e28704809b07f40fc8a9d097a0a0439485db03da177c40c87e30b9a21742e08ad508b6121407d860d07e2011c2178b96809307f40fc809303522a7458480f303ee0e541be81d3039e0de41ba8447170a2e44315813717422e8c25e87df00920154026874316ea1e9410582091bde1c4c2b240938126177c1dd80fd241506f62d485d2837721a435840fd83f6024c5a380fd1976152c186832703f22e7c0fe8acf03ee30540f683b107760a0425e81bd03760d3c1238c68837b07ec5a381fd159e07dc60a81d3039e0de41ba87df18fe32440238055179a31220ddc1d5097a0a0412183a1037606f40a091eb027607340c341d58502075c0ea81d1074205048f5832881fb0c9c04981fb168e07e40fe8acf03ee305407985db072603f418482ff060a31246488c89241204dc65c8447097a16a465581fb168e07e45cf81f7182a07b432c86750ce232cc1de858f0a8a38da193c0930bbe0eec394920a81fb024c1cc839301fa07ec5a381f9173e07f456781f7182a03cc2ed83b703da0e8458091eb23b20db462480550bb232cc19386c286db024c1cc839301fa07f456780f324120db425e8cb8873307dc60a81f906fa0dd4223813719210e4e0fc8093173e07dc60a83b106960d4c644867b07790db60fd8b4703f22e7c0fb8c150bb607b41d08b0123d6476465583271966163c2a28123048607440c343278cb219bc1de85950df503f60fe8acf0502482465c409383ee1b2419381a7012614fc619409383ee0c9c0d381fd15720d1436480f3076e07b40fc83b101262f4402a827d06120e4c223836d186a1ca425e839906d6300c09b8c370c1e0ecc43580fd023a04843b28bf901e22e3c35843b383ee07e41d883bb010e022412783aa87330c2413e80550742157c0a083b286db07f40fb8ab903da18a43158c2d01ce2fb4258864506da33ec90343938d920c240fe81f7034e2ae413e8055068a07b439183710abe1e0c1d081b71136050407e85b90e1d024e0fb8327034e07f455c86c901e607b40fc83b10732024c1c982ff061a0c146018c3717f2482461a84bd026e111c33c86891866168438688991032210433dc6710e0919e62ed83b70d8104de2ed83b70d361b02049c327034e07dc07981f901260db41b5837117da300c223820b0c5630d409b8565876e0ea4178413783ee1c4c34d8c370c123982049c327034e07f40fb8ab901260a0409b4093864e069c0fb809317f21b240fe8ab903da0e641a28ce519020e840a084ff241230d43f28783106222341d885650e0a196433d8c310b1e0762049c1ed064e069c1cc834519ca320436481210126062a0ecc123031607642808049009a31da2b2c327034e03cc0fb81f907620eec4208c3902a6187412383aa89ff015c25d818b076706dc07e439983ee1ca409bd2091869024e0fb8327034e177c1dd80930e52192c61a4093864e07dc0d386c903fa2ae4024804d0e8e20ac02b8c25008e048415083450bb607b40fc85df0f0633941d0883119021f940c381d90766024c5a18c30812707640fe81f703f2177c0fd84eb0b1e053409b81bf010e024c23b84731a9a0f2c0418b4b09fe35e429384da864f1b241db81fd03ee07b40fc83b1077607ec5b48aa706de0c9c5db8705073219c43378b8d029a2ec41a08305024a151467e855f16f248245d9828119ca32046a7818a8abf015413e8aff03150e661d881f9064e2edc38187050c9e07dc5b4836f126a24cc36485df07762ed43258bb307321b542af8341171a19e42fb455f83f207f455382810a960c34393865903da1e0c43986090d610e660fc8327176e0ec438187050c9e1854377432783ee07e45b4836f0d920d1c1938bb5061a07e40fe8aa703da177c1dd864b17660a0425e873d03f20eec2ef864b0c122eca193c3470e4a07dc0fc8b6906de07f455386c901e6176c1db81ed0bbe0eec19384470c961b043618bb30d121964140870b1126226c8ec87830df60c142c68b8d0cea2ec2193c6f10bb617541db83a9064e1c7c35f86150c9e1bb2193c1f703f22da436480f303f61a6c5c9817d02b21c4c6d542dd8f2247c416e40f38baa0ea436286c70e3e0c9c34d80f3066207dc0fd83b10d8a1c0c0fe81ed03f2177c1dd8c15159e32f45cf8b47196a3244392859506a614fc2d182ff06ea192c65c8281097a090a079c6c50baa0ea438f868907621c0c0fb81ed03f6157c2b5856507322c24395872501e606a46078bfb182614fc37bc7e9102214ca079c72503ee07ec0be81fd03da07e45ae8a9d17222e740ac82ff06ea14fc2998da31076171c37b91d30f221f8c0798188873307dc0fc8870864f1b1c1d886c50e0607dc0fc8327073221c60d681ab0d962dba1ccc6c50baa0ea438f868903fa07e45d1839910e2303c0d48a9d097a12c45d08629173121c6584854b061a0ec436287030e561c942b2855f03fa07b40fc85df07762064438864b0d5a1bd412191f903522a741408ba0a3f307f40fb8ab10502305a1ccc3b10d8a1c0c3958b090baa0ea438f868923f20e625d1c1f703f230640d48ba28e5707dc0fc872aa3f307f40fc8c0f03520de454e8b85097a18ac5d04c0f83fa07dc55884bd0962305c3148c0e9613))))) (q (q (q (ReplayFast.packedGroup 6 0x353c2e885cf19ce17141ef84268b8b03fc00385c490e315a44384e61800e003407f8e6101c216cc0f383a3074e091c6764e61997e12fc2374e558bfe3f32721c5ff1edd38de30385ff206d37be2938c648b8b1ba42e2807a9ba717fc7554cbf81fe001c0068cbf0ed5335600685e319a9370e72086349b53003407f8d4f0b5e038a66ac5af0b5a03a40718e4119a9353e0068d4e9b47178c3898e430f45361e23685fa9adf178c6fd85fa9a9f03fc8ae80e31a9b0e340f34cf989ee00342f1845508a2156c22b8dd28fe733e43f94cfda38606842aa807a99f71b54389866d0dcd33b658380b099b316ac2bf485990b20b5a65ecceb07b132ee0a581f9067932e622e8458996b0adc1af814a9957117463b4c9183f207f40584c8b80861d0a644c355056d31fe37986d098d3045c15d469f8bca1a7a624d17b09ad310e19587d50e8e059414f4c398656010c1f3829c986702040ec84510ab611e43fcc4db0ff21002616c35b236530ae1ad8332984f11ac19e4b518c662cc45a8820c984b02042358451098a30760598cd901692fee1bf8bfa982717946094c178842101a609d16d09c93046195829c95932b2414e4c0fa3660ccc5fdc38116612fde2f1826516620e2c31e4bed8bae14725f2c7130dc92f361c6863c976f16bc0f24bb18b22206259bcbb117ee056459b4bb586563c2a5d9c31303412ec60b1815d15f12eb6059836301692e960fd81f902912e8e7918ba18bfa3ca25cfc28702212e762f285e30e0a46cc3734a81950219925a1c56916851a7e389869e973315a421d483988ba20e41ff80ec9727159478e4b9185da1caa5c7c025171b20ac3fb84d707ee0f625c2c41f08052de63a3882b10652dde2a786ba96eb15a421e4b7381021224235845096df11e460e8454842317a42f3821096db2c0416b4b699e5a18047a14b659e2e18047914b5d8ad245c25adc6011e692d2e16086a496870cac8c14b09853e1b4c16087070d492c0631986a495ab15f40244ab9865e15ac8c14a9d851209aa492c55b1115223624a82d69117115c2294871904e136210dc2fd0435068e39181a286bb15141ae434783e60d1a396c1ef0e5921a61e38d8687270bf41c9436d83ea0db2420c08122ad20c61a08c4280a30124028409d8e4e02722afc4bf0abd03ce14080f28eb704543ad46e9804e1ba23f7c5f919150ee62ca83b884571544901422984560ed411447e38a9646223e3c11909d11eee04091d68f4b0c4c61547658c3236a2395c6530f751b563298dc282a716540a946c98b2a1fba363c08316ed19e61c891da8ce30e448bc46458aa632aa321c32116e518261908bac8bb30e1472a45d38aaa35ba2e6c01f08260f622e2c31d0341161e262810e8acb17fc791455f8bae13041f583e90bf2146227fc3a7076a0bba079c4bd01f21014079444784be2cc220bc2ed16610ef6141826a8767153c36143ab83e60c145804399850a0e1c61343958422043a1c9c37b0a7e057434b820303120b7c8f8877886db0d0c13c878286bb048c0c5850110921dea1a3c54b061a33b2194c4bd01e50c9e16989f0841307dc0fd800702f10766040845283af1c4c37741d3893a471a09bc1fd03ee003c07140f38502190a049c4290095013612880e08093176c1db81fd03ee07b40fc83b103f603cc0498049035a06ac56d8a9524122dac39484bd009a074c223813706e21c0c3878b6f1126223c2c3834723b21f8c37d854b0cb21b0c5b641d3809a07e40498049035a07f40fb81ab152a48245b584bd0e52245448981ed0762074c0eb91ab10ba20642c3858316de2d9438187050daa17120ebc093009206b40d581d3009a07e40fe81f7152a48245b584bd0e5203cc2ed83b703da0ec40eb86890e261c0c7338b6f0b0e0d1c30e87e70fd20eac8ec80f10df619643618b6d0c1e2f945aa835d16b5075e0fc81f70bb60edc360860916d907568ec86fc83a707e40fb81fb15b614fc5b3404d8092024c0d681ab03ee07e42cc8b66809307f40fb85df0776012455881d3009903f63048c16809b177c1dd864b03ee012407e8093161201345d1854b03f22d742c481ed03aa206442e8c1723f2182422d41d5812607dc02481d8809b03f40fb8049012607540eb804d03b3166460940fd83ee01242ef83bb0e5203f20ebc1f70092024c584853f182507560fb81fd1562177c1dd81d3897a03f2026c09303ee07e40248b5d0b1207b42ef83bb10321f9c2e6888b0e8a212456a91d3009a03f63258c16809b024c0fb81f900922d742c481fd15622c2407985db076e0a0402686590d8501360fb81fd156207e45ae83b10772306c382866f0ce230445f88305069613fc0ec404983fa07e404981a9153a48245d084bd03ee013422387230092167458480f30bb60edc0f683b10e1e226409b87030e56161c40c854b174603f436141378762185472840fd8cb2224c8ec889903da07e42c386fb10320d342a28b890cea2e6a026c1f9012606a42ef83bb009a192c5d0404d809207e404981a9161203cc2ed83b703ee07ec02680fd174604dc5c8817d02b236ac38986c081fb07f40fc81a9153a2e1405f84bd05021ca42ce8b0903da152c07e88190f8e217412e860108b503f60fc83b10b0e2e9407e8702809b0124026809281fb1b5407e404d83fa07e40d48a9d097a1ca42ce8b0903da) (ReplayFast.packedGroup 6 0xf7c2fc85ff210d2e762fc85e3000e1c4c36a872b0c862e7418a83a30d860bbc212888503c601f2925d05502323f12924c5e50bc6336a922c4570ed53ebe06583df0bf23ebc91f85ff2489491e3d18da30c922c32922d087230a490e27c82a716853ebe06585271f5e48fa1efc3df1b0d49062ff9084a47f17fc838523da47a046408a8f9ea47b3ff408b8f58a47748ec08c81151f0148ee7ee81171ea948e62ff8fdea46f20cc1fd843ca41717fc9054c3d84a230f291ac47901d148ce2938832a3f305b40d6829e87bf17fc1ef4b8f804a2e3a1efc3df21093ebe4258e3687bf17fc1ef4839a0de04647e443df9f5e0f7c0659071107241ec08c8fcc9f5f0f7c06591f91f5e11746a1922ca3f30cac0659071245211742b4886123c210ec1fb83fb1012203c41b87f10f1245cc1ea81b1053a13c4432c2fb105d0f7e2ff8865004a010c3a3881318ba090408e8155019641c422e8cf118ee2dec23c8ee707e247e41ef8f2290cb17fc43247678ece0972918c32d0471219691485270bfe032c43290709cc339841ef522f82c606ca808c55b09c13ebe7d78115202148b69168117022a3f2a916cf5302323db2915c5ff24533dbc08b907aa44f3dc408b907ca44b3dc408a8fcea44741f408c8fcea43f3dac08a8fc89a8715a46a18e1589ea385290dc0231dc50fd67b5811720dd032e8b483f5022e032c90f921b1c8600848ed522198fa3b7a90fc3f50232010c72a521da0b217e48464b1180462c4290dc0cb0bfe1d0c77387b7243242121fac3f51b8548661959217848208da876c1cd21d9485683f85f920a9484e2aa8426a40316cc0f343f589a60fd48b451df9f8a17e47e851698bfe412263ec0211ecd31862ff8fee98bf13dc5c7c3f9171d2c460128ed487eb477c58880210bfe46142ff9085048238dc195877f046e0b043d887b71c62456441483f51e452c468b491df019617fc842824104922c4408e918518bb322c1958c7c962317fc82b8f6f0bf20aec84382a709f2317c5888c5d07ee31828b4d1df004617fc8b49201022a3f342f1800d0a4e010c8e487370ab6115423c80430bfe38dc24e92111e4545a661283f987fe0fe48b4520189ee3dba8efc0cb23b717fc773517d84ce22128b5c077088201f27dcc4f709ea3ee28abc28f0c9533d63898884984b178c0068ca30e8e115c4158cf508a52dbe0aa811a87eb00fc2f1852724220fd45b74b9383b6217a59ec4651cad032e2f18b930bf211b48ab916b017a032c08b8c251679032e0658dc2a2e306cc3c587d2a2d70fc48ed4c11854e3042564c4fd159136a61608e30911700346d48454900f178c00681b3035e156c44592008adf201c2b7514784a211e432051278bfe3e0a876c52d02d942d60128f6295930a9c56450ad8bca1acc34e4b9381960fc42f1800d215a2e4c85a849d08ae11542ff907b20ae046408b8fcd1b52010c05d91f918ed435e3019146a15b032c85681171b8542b62ff8e371ede415c824832b004a03b43db87d320471b8c11c4dc38bfe41ea63ec7b7046d1d8e195876281db00fc3a140cb8bfe032c2f18c7d01da17e423681d90ab6421c27c904906560a9c8c140ed81da361e2ff90569adf0cac8764c7d8bfe04547b740cb819604748ef40cb8bfe032a61fcb3106220832065c0cb07e242d45c98c3f0cb2361a61fc60708da03b42699127215a127463e8267109e45ac14891d6986730fc3e6486b865e2cca065cc330cb2181c6b78d8708f23f342f181d90ab600fc043852709b6208c8ac9191162610040e6917d1b860334065816d02d2428402784bb04e60b142a4886a986730cc275803f0c0e45c481185271f12208c6b790d708f248460e68dc2986745c4811803f01da001c29385e3224e361c619517181da17e482b47f9865a31fa076c3f122e2178c07681d90ff200942ad91cd1056483601f87468ff31fe4906520f9eca04547e1520d8bfe46167b781151f991fe600685e301da114423c81d90ab60fc48b88527007e46143fc520b9f7204548115209865608da8bec527007e47226a0c20f1a820832440d17d1ee51fee44091c881db115c1f891710ff60fdc076918587ee0fd4206803f1c6e3dbc08a8fcd039a370c41191850e6d370e8c88b1324112dbe0068b6f08011fee2ff860307e245c401f8e3721121fec7b7802509ee2e3e3a38b8e8ff711ac26985e3001a04547e681cd0a4e1fec23c84550ffb368c6e147fb807e10043fd87fd10161dd4904c0cd1aae05b2903c5e31c8d480e90190209f233fbc08a8f909f0b3e1408a8fe0a40704547db4f939f2604547f85171a16a11ac5c9800d0bc6127422a855b22e147e620791f1881a3aaa8b8c6030bfe38dc824908923ea38c46d18fcd0582422c66ac527239531f607f846b000e00342f1849d08aa31f48ae8cd51c82099c1308c2722e215f431a8acb032a1b5c2a6855300ee1a1c18b8226a3b7361c85a51d7841a2cc4188822ea3a7412410a902ca16b42d45c9517d822a3f426e1c5e3087e15f42d68dc3110945e60af917c98670fa42058c32967b001c006845122f213140888b3d075e2c1a8e1c04323914626176820ea2f3001c0068c1ca16b00342f190b4a2e310fc6d44c259bf611b40ec85ab000e30928abc0071e1700346f54e678faa21fa612c4dd184a0cf421291e49a9f010c2938b7887bf)) (q (ReplayFast.packedGroup 6 0x309442c913699f30a9c8344c2581fa4a0c08c928509ee00946128cf897731fb45dc4c25819621642f28c25093a3c7401e90310bfa41ac580c2ed1602105a942c0cb10b2418a941c0fd023221640659281804a418c83084f70a4715a422e852281fb216407e80cb1f8d49e693f90fca4bb0b5c8af80df082d216642c80fd241e03f442c925305ae11e4446927f208948be01e925ca2c317943504c7b911a3f2242ccc7b245e45842b48e1510b220928b0d16101fa48b2912c32b0ad20b5c23c88371aae465263dd161245e03f4912845d245a33ec63d8b9909e2008c407878922e60b5c23c926f8ad20cac41b88658362219414e5161a4de03f48b09222a4df48bc16b847924fd45860129161245f2234917519ba32e466a917c0fd243e03f441c8e610e921f543d8903323fb0cac811515f85da101c10785d302f9404601e87469cc3009427b8cbc99a30b445c147b18c0241c223ac0231dc909363008fa681fb11d407e824d0c0248a22f0c259039a466c2f087b099730cac3f9c2d1109911d6126847505a2009402087430fa6334223ac24d083f180482443d98c0241ea126c0cb0fe6045c23a824d1ed10f5600f915e849b11d407e922708ea1fcc08b8f6506563d8c1ec843302aa17941e5845d19723a148fe80231daa101c16b840b08f210e440487f1083e0f5412684eb202232fa23ac0cb245e419c91780cb0fe6410c1ec9031004a32c478e832b0866045c0aa83cb08ba41948af8ea51cc211d47708249036e09045bf8c6706b20722917d22f207248bc012926f196249c63be8f24a4df412c917c02523fb0f648b0c45d18a1457e209803518ed0f661ec80cb22be3c5c81892572065457e8b08155019622348af8f1ca2c3032c830877d1e3d0f661ec87f29963073401d88078e7e1dd43a187d30f6e0cac11c80ad04a22cc4160829902cd0f6601d85e5100e32c401292590e761fdc3359161208a073419581b30ab6101c270840b09d60f628b0c88d100d32c608b888d1ed5201e01d8117019641847b490430656073401292590e861cec3fb87d30cd6201c14e47f381fa1fcc658903501fa45848b8c77d1e4132e600f80351971458601d80fd02aa41ec0e69047065602f421985e322c2094412f82390ea234043db84790c6a1e2c2fe81b3210215b4389852aa2c310cc2f18b31041a22141888e5f07160bcc38990830b020af42b68c1499631fcc07e8cb099e3073419587509963223483747f381fa032c83145c599e24584658441f8fe6339c2e2841f08dd457e2f1800d04ce1274442845517ee03a42d681e6a26b128416b512f8c0244ba85bc03b0e8538d67b186011edd38a630090649c4f0cac65fc43b1c6a06ca62cd171053d1fce00680ff197e457c070920122b9148e3f983da81fb31649378523003e008c93880fd001a3ba48258ead0ad20cac5ea8cf3039647f422b80ff197e038262cd26f0a4649c407e83d30ad210ec430880f0f120b5c23c904b0ad248ba61dcc591c29148e93880fd24f2148c93e877d0e8e010479b8c3b1e5d310e3a3881310ed148e93880fd019643d42b4852310e21364020882b216e30ee621884a8a4749c406580fd0ad243d47138e2924f213b427891350c0242dc42585231886204c21e843b095630ea93fc56918b2473293cd27924e200ec3a3927d902615a443b527b893e0b5a93cc0fd019649c401d873b0cd643d42b49277839a0cac0d9527181fa49c48395275854206d426a814d030205a2939c1fb076207e41db82b7029949c6446926f81fa44de0659066a17342e43009136a4d7180487d49259056328c49291cc99f7117467940fd819603f4821926b01fa33ec3be8f1899f703f422e8b99101e1e242b481cd03660f2c2fd8331209e0c8c2f285e3047e33ec826526d8c0240b2935c0fd24d62234822526b81fa49a606590428f2b1f143ca40fd81fa11742b48b99101e1e248b9918110660cac933522f865648bc41b52678366058c14f52658f1206ca63dcb99080e20242058c7aa4c709ac31c5261870e09aa92fc7f51052306660c83daa4bb1d1c65ec7f71979496e24e8f1ca3df48448324c19924a136207ed25b01fa1fec19580cb20c2134c2f185fd20ee1df478f803b039a21a44428e5f0e262dce2c09079057a15ac60a486984a21ff643a87508abb073401d832b0e861cec05687b70fa619ac904829f053a06cc120855c8ff7180481940fda4b62234065921101960cac2698155023621a478e803b039a1fec0118ee10bc62dcc065811b10d23c7400685fd20d603f422a87fd08a103f62f1847909321d440f28251110a2cc431487130d360af407e8c188ff7073401d832b184a1cdc39d87fb09aa47ba908c60120611fee01d85e3001a1fec90848698bc6004c003800d04ce12744428bf701d216d4434525ba4b641c22aec2c50aba20ba92dc0cb111a419292cc03b0e8d495e24b82d69f2317fc7c84ce78bae11bc67352559bc2079a8b1c56922c5494e82381191f8549467f3811921c9493e2fe9122a49b15ec377524189f213628eec295052601ea7d7c02509fa328a065c0cb22d1350e22e8d42973b11f490691dc8ff30e0c0f343df8bfe43ea065d2411f5e032c6e181191ca9032e0658faf07be493491f81550c0617fc914908906560a9c14e87d30f9e29fc1928eab173a422c2b687f8a49b) (ReplayFast.packedGroup 6 0xa7c10390308fe313ac33b46f18c0a3eb233bd1730e720a7437886d087b715ac6648007001a009427b91cd104a20843f88ef907b507462b58331237e2ccc33b88251056073c0e8866b0f661d1c3b781b1046e008c449834f0e8a06fa5c7c4f7171d404e1fc87469df3115c3d9866b0662461c0d88237015206d411d80b91df13efe2b5912c9993134c6644f438bfa3d0a7d9c2910221332621b81351f66332421985691f7d40462fe90489f7f04d421b910502aa04d421b80fd002a004c2fe910b0efa2c2c93d8f37221a0af42c081e523753eee1288c449f73133c2184fb78bfa43ea664c13519913ece44690fc999310dc7c982d708f2125493c4c3b9992420209ac1351876332209acc3b026a42027d8d027022a3eea7c2c31105e130ee61d8605187604d4797c6012111385603e80790522089a432c015002621920afc15f10d536de3be8f489877223409a8c3b193f327c81e4cb9a2ee32ce4148880924b13dc012800d007a404449242c789ee0094228845508ae156c16391cc98a300d40c1816a96d30cbc8bb917b22e92d1e2fe90c690a3007c4284ac9839a06ca3f2c7d522bd17863a18880826b04d421b907c854715a46db4135911a004c07e80150fca17dc32982bd0656193415181550236160456484f5026a2d1c3be90330bc22da25a3c88120f220a48bb4ac9a0ea49ec19581550ad21df40f28c15039a3c9a09ac4f50ad238545ea8cb3105604d43ea8b4702b20a7a3f2c2a3111a18542c08615057a10dc61d9073065615a4564927b02aa1df43f28f2e987710dc912907295930b4414f87d524f91fce02087f29573010465c48818fa61edc8fe47e583ca46e23eec66b22e6499a364d225207117ae2b38c4285bf0cb442642a38bd6009491686c905ae17ac564801301fa00542fb86530c9a008c01282a3022a0b7c24a83cb0a361604197856b0c023ee461d46c98bd6008c012801301fa005456485f70ca6193415184098c023f3216fc01301fa00542fb8653250d0a8e344888109ea4a1c197856b157245dc5ea82a3104a20ac33587d503620a7c1ba82df0fba1f943648408959317ac01284371592314408a86011f6d314621b860120412b2621b8ac905ae216423c849521852b262f58025086e404c7c247638ace0cb48ca45eb886e41f4862840708160b5c23c80fd002a004c2f585f70ca6193424a81150796146c2c087630ad62b2427b91cd15722094153880d0d0241d2564c56b065e2b247d984f518770af46594ac9987622023b1cac924fe450c15387631cc12b267da8c3b1f7d17ae30b8ac9218a314416b8115086e17ac23c862f09461a941608fb124fe450463d8f449f6320dc7d850c59592046c3008437023a480a63dc03d065a466a61dc4f522ce385256ac3a907620cdc56a4ac998a203f400a801318f6499408a82d7080e11e420590cd0bee193461d90d324762b248674c3b88f2125461d4f8b8ad2432261dcc3b09ee49fc86490c51eff0a9c55c4c3b9f163dfc7c3856b1875433621b90cd086e185c861cf8524fe430a932cc7b086e3f8263dc8591f96216463d8859203348947e45013886e185c80c8437244a404a63dc43318f5332e66586ac90b3045442c522f85da046a1f3c32f199a00ec1f350938ad60cc48df816103653f967f281151f15408e2b5832f1f2f00ec0e692650e7d3e0e7b181151f8133ee7cb81151fe933ce0118742886f223421b4c499eea04547e94b1b865a3aca434cf83022a3f7a41cc6a50c5e0b5a404c5291892333221bc83901fa0054009886919f6483c90f845d1a86458c2038cf311022024407840b09e21fc43c4917307ae008c21b832f250e219630a8b1a886f15a4432843699f720e401284f70a4648bc41c9033208a398419587490faa408a434c0fd107233ec434845d02aa48bc2698015002615a46a19163080e33cc404880f081613c43f8878922e646041eb8833004614a416b84790efa424c24f858103ca49bc912904f1e320af48dd526fa4de40b27fbd03d0c9a40ea434c155245e20e426980fd002a004c82290330efa3c7c195803b039a41c42fe9077161621a415e90790b022cc42b582e92382305267dc83909ee33ec01282d709463c7c92c8e6091371dbc3a9c1dd0ea6226a7cccff7022a3e62943cfd5022a3dda917c88d245e4a1c3009184886f0a7c3e99165086e0b5a943c41f107203f400a801305a21ec46a19163101e18043029173053e0cbc84590938c2a2c2c2fb864f212548be446883909ee009429182d7094648bc78f52858ada10ea92ec12b053920e641c925d20f54a0e28b8682a4bb497441c9228a4bb223492e811910723f3292ec025107241c422e845900761df4791515f8366057c14f51378d3a0e2c1774839a26e20e407e8015002648b482385fd111a42041fa877d161611747909083039a15b41978cbea26f223408c8117107203f400a80131eca3dac2fe8f750efa2c2c8ff82d71eee11e42b6832f0b79018601a80609b5336a414f4859a2be105c92e82d70b66360241cc88d10722162658c5fd2099216642c90449073223441c4c258c2e17da564c32f159120e642c883910b200946124c51802603f400a8b0a984b1804819877d19623c7a42cc45d10b11bc637882a10d0921660128c5081fb309406580fd022a21647b44c25984a21640659064984b))) (q (q (ReplayFast.packedGroup 6 0x2c1a730c295021d37be1c38289067536de2a986ba9557127c555412f830600740974cfb8daa33143954cd18ca214242724be58c2a2f92664c32f0ced32f633e8361056932e6228857a98fb0d9c5834c4988be10ea60cc6b90aae05ec0bc8bbb87120bc25bcd1ed233e11525b9c55706421b025a3c9d513ba0fcc4f14b3d88da0faa492c1ff002d1ffe27a87fe834716840d1484d80462cf21aec58f06b91cb6391872c908f07fc3d04843878e439a030c01d00c11fc60118c7c8faf00ac3eb47ef8ca21fba1e9c0271775057e0af85ff089a057c29383d3109641c2226c15f0bfe11340ff83c7039e1fc400c8023193a3b9a3f8c44d0656057c64587b70a4e010c8e4873716261f4c42391f8889b057c2ff83d382be181c81b415f8fe211341e99225065607fc1e2815f003e00040aa81cf1d4e486c838915b1e3e07342fe907724f6079442186150e262214128825f0ea2340423c87a29087134c5b947f1911a11323eec5fd1dd90f4e0af844d0fba22343fd87f107a607343be8f168fe3113430087dda06e0b44421888d20e1148e73986011ced11368f7844d02be007c01190611dc23a9442583d3039607340b18f1d106e03fc03f91ce87a70cac2b48cbf07a62f52226c15f004600640e7844d23dd135e29482d50fe111360ff83c70a4508ce12c878082cb3ae43008eca82bf08cc26b8165244a469c0b2815f0efa0cac30a8713110a094411c87b70e8600ec78f415f82be49648118cbd1cc211347da415f857a134c2c081550fba3d240af881ba4f607923eec165057a134c2c08155226a098c0f38db702bf15ac197815f182a05840b1884c82cb059440d87dd15722d1a40dc9250076408c39f917310360cac14f82c10e550d5e1ab8332924b24943be8f2c924b18043eecab92181135e0b2823320c10596195856902ca2de439d87dd0e7d05962b484d7036619ac3e78825053e059441944d782c245e2119c233124a135c92b8ba2924b08cc320d0650abb17f48354233911a08ca26bd2591cc232f427a832b0aba24947b8444d86562492119c617189232e4195823309ee13d478e89250aba3ea2119c73f22e60cac14f82c10e761ecc3a3882b1832328c26c84d708ae156c0b181d9089a02b423c8b3104a2190411980911da532e601d8f1c9893185c60c826302aa020c133849d24aa03a2619c601227130664468ab92061249601d873f22e61dd427581cd12492e3e144826b070e1a920afc56b1c06057c8e44b4f88fa37ba57dc60320ed24967cb80ad24ea0a72434c2510582338a432c569228920860e6894890372ae48644809808233423ffc82b0fee3062291cc9d1dc10ba614e8e670da10b360ff83c723d10b1e2069106839f073c3ff82c71992193401284f70a462e3c87741cf839e2e3c16682c705d2073e66482c7039e1864009801501fa2d3c15142e981fa004c00a81cf0c320ba23ffc7ff171e0b1c1668f928fff332416390f485d32d3c3018cfa858f19345c782c70c9a3324269928120cd0b1e3268b8f19920b1c81881cf0c32193427b802505d22202163ccc9039e1864326800d058e249492d464d839e18543268603059a073c07e801500262d3c624464d99920b341fccfc7022a3da2166c1cf0c2a0b3432684f507f2073c07e80150026180c2ff85f70c9e45423f8cc33199919361fc85ff0c9a41223cac603209919361fc8f89105222041fc864d059a180c378c607214919361fc8f890bfe20ac3ea81cf01fa0054009832b199a0a7c1688b4f21b10fe6009801501fa073c5a783f919920a8a1fcc1cf199203f41fc84f510ca41a21fcccc9059a41ac195880885d3003492f42cd839e03f400a8013169d098e1748263166107460f781f302cd073e16681d1039e0fe45c78f9887f30b340e881cf07f200942ff8fb089e3149484b43f989e20b340e881cf11021d0c1fc84f7250d13c616681d1039e181c62f8fe483a3073c82784f103a20b3429381cf001a220442587ff10523e2426d83d10ab62bec23c91c720f113c616681cf0c0e0ffe2ff90da83a30b340e785ff22120b3402181cf0bfe17840e88ab921b50b360e78cc920d9074630390a6839f073c16681d107fe009490743ff8ad61bc47c881d1866215ac26981550a4e010c08d91bf023a2094335832503621b442ca860303a10b360e784f1059a0ffc27b8cb887ff32e42b586030c9a03f400a801307fe22041e991650876312490f86170f41193665c84f524150b3616681ce87ff0ffc44044f1839e15ac16684f10c9a0094378c4f7239a404c415464d8bfe21a21ffc8290e860ffc8df44f18c0e073a166c32f0ad6134c0aa85270086046c26d91cb2392047441282c5059a008c33587b3064a06c411c8a790da209bc40d43db80461d1a0e7ccc9039e410a151d0f70bfa43ca0e7ccc906620f6c32682010de222040e78fc7022a0a8c7d685fd1f4d073e2b5882909b213c48df878b036606c484981cd039e058c67987810efe09bc1a7825d0f2a06fa378c56b1992220441484d909ea41a2326ccc906620f6c4108ef9022a3df437882a38ad6332407e8015002619347d485f70c2e3e948b1845d101e1fc41514ef999920cc47e3856b199200348188ab905a2008c00f8781053e094412c87d30f1606cc7708ea51e3a072c3b44821999242e427a9177104a20ac3d987d50472) (ReplayFast.packedGroup 6 0x756098875e81a704c4069835f038d034e1e081310136170c1cf839d073607cc0fa804705161dcc10081ff11c60d641b380d3085a158444f8a89151a1ef45438a930422036c7d3821915221e9c36581d48ac3034c47183590ac110b606988e306b21dcc14583c1013607cc0fa820b0f7a033c032868681a7238c1b38359075e0a2c3b981ff04020f04098809b071207cc0fa80d30732239a069c09b078204c42e1839f073a0e6c0f981f5008e45ac002800b1f4e10b45448a8d15222a1c54982110d96034a3b9c3c102621dcc478828b078204c41ac88870ac30a2c1e0809b03e6035406785610d0d23c614583c10262026c1c481f303ea238c1d7835924c2239e3de844f821e17440f4442d821e11042c384cb089e100c3af842c91c70f040988772910f07cc0fa875f1511202e14280768ee707240148f8a8d0f18ec3438773002d1ef65458a8904622a32145c3c10262026c1c481ed06c61ef414581311c991ef61da82448df708740edc1db10e50f0604d838902e604c40f381c3027a071c1ac836706c604fc08e85af07821d7c0fa8abd158a2b0c55f86fb158d1d7e1088dce878305cc189838900de4704170c0d51c1904c604d838905c20c4c0b98395026203fc8e0439583fe0bba098c09b05c205cc1c481e701360b840988173071207d42e785af176604fc8e084e322b6230c46388cb09aa371a098c173071204c46c187a485c3009c04d838903e607d417080ff00fe227c03b889d002e05d40f385b303c64572170c02701360e240f981ed0782028c04a8109014a3e94170833b06ce47040f481750b5e16cc31d80850f7a0e5449288e124c21d7a3dec1f311f2241c471890f11fa188421a8e3885c3026c1e08fa5012a028c0848027071207cc8e0817505c2498431d8687072a1dce470875f84622392343c8e30462239a31dc8ef11e2005a1e0c02701360e240f981ed03ea398403b8a8906220e645458231151a0f0472f81e90526137e2d9863a885b07cc5958b2516522c8c590843507e638720e2c39f073a18442168b93043d04ce146824481a708648aa86fc8137034c04d81f303ea07bc099802701fe2a1407084df062605c409881e319f904ce069809b1fca0c4c2b081c3038e04c40c6813f09be04140388133038a0b341d182ee89bf07d40f788a5114e005a099c1ef00c601c41f48db90266137c1e6895312aa005a26fc95b12b2005a099c94f12a2005a069c09b03e607d40f7807f01a604cc54280d115ee08c46ca8afc8267026c03f81c3013604cc068831300fe01bc0c68e0d0746071a099c0d3013601fc0fa81ef038e0d9c1af8abb038604cc108c2411a5d04ce0f781f5155e0e741cd811d027e2adc3308133110e46f415740d3813601fc0fa81ef01a62ab41b181c681a7026c03f810301a60d8c12240d38136034c08181f303de2bd41898071078208420e2c1c308e204fc0e2421183de2f645ed8bdf06562f8c20183f31be5026e0f782c11fca026c558806300e208440c6813f09be02543438bdb17c21d7c1f48bdd079a36e23afc4cb1f5a0ebc087468783e207d40f78d511b1e00ec3b981d089bf3f945588211027e063403881ef0582137c1e1895b12a235446c78db907a22e9a26fc1ef1fca2ac4031821102620634189892509fe0f046d9832b0c6108467f28ab100e201bc031809b0386021c04a8109014a084426f83a3160d18c64a5894d002d137e12883130782172c1cf81ed03de0b0419d836709be08c44a5894d181a302c3188c1a89bf0c4c0f7893d127e005c0b88e0c84232ac40e180a5021202547f2807100c6026c18981ef160e0e8c1b3835f042224f449f8bd7002e09ac0b8840704562f841f4868709be35d2108cb071fca2ac403181c3014a042404a808700e2172c1cf81ef05820e8c1b3821112862fac5f4894117de18c600b87bd02e235446c783cf174d0846189826b03fe18c42a881a102e2084400b83eb0792145a318c40703de0fa434384df1aea30bc4ad892502e248bc6e388911bad137e0ff831307921d7c49284df02e2381430482f30bee18c434e46878d0e18240b88211124a17c4342475f89c6138432a875e8ee71dcc405866b1dd60322558c1f503de3ed47d28ab081373f941b19013038e009c04d81f503de229c4528b070262005a37dc6610b860e741cd86cb0df6221c8de832b0559404e1b180a3038d3f960f781f31f4a2bf47dac32b1b653ec61ac83329f5b02940e3439581fe04241ca4fa7871216bc0f385611f4d398603b8311051539361b1802903910e561c491c103d205d42e88394974f00ec5d34e17879a3df2706c20d05dd360e2e781e69afb13447304d759aea38346be84fd1c9935d66c18d7509f2385a6c1c4f509ee360a702c0cb01fa38127d4c35f1ccd3e9e0ba80169f330e247c2428b86c60cec1458f989f4b0d648d94f99851a01da5d3cba703a13e4e0f981f103ea07bc56d806315293e460408c9106793dfe27c8f7e85cf09941734f8b838e05227c4c5ad067905160a281a09f033d042b68f4c9efb3df42b4856b223d3df6892856d223514ae295856d0ad641ba796cf2d21a615b485f4f2d8ad63e2a21fc43f0afd3be679381cd1fa1342e68590ab215e13e47bd4d0b9df2342c7c04ef989fa13dc8674ed381c239de90080e4905b19744164e7386820c0c3c84e67827a)) (q (ReplayFast.packedGroup 6 0x10a204ec09d1b6910b65d291d5029510a62148ab284030ec41d4857704010276547809c882b07f40fc8ac117522b440448c6c8783481405b439f8bfe180c72e439d83f207ec2858dcc85370edc1d883bb07520cbc6ed409d813a0f045c380130196082636588430739027614d83c103ee07ec104817d05822e1c08a80cb013a10540e7839f0c0639a21cfc4150bb614642ea839f053e2bcc1918d770092307c1f7439f87620ea43e988290dd60e7a20ac6031c9d02761d883a904020f040fd81f702fa2e1c08a82c104120a6c0aa83b1076e0ae42ed85190d7e0fc40fe81f703f2177c1d481fb066610542138079085a0cac6058ca7194a2e5c5668ca9167e32142d384b10b1e04ac04e44158baa15ec2ad81fd03f2085c19583b707620eec1d4829f0fa61e2c414839f1a3a461c6bf439f89b613642928e6909f2362214dc39f053617e436581f703f610540bc45bb9a0e10446b1439f85360e7c0ff870e85371b2c14d8b86873f0edc0fb83a903f60bc40be429b8bb604541e080cb000e193c1f883b703fa07dc2ef81fb084e01e42dd86c102fa4a0c16082a105361f4c3fa85c9039e08747228e491cae213422b839f1a7d17263018e1a8b77032c20ac01308290f061db83bb0b762e1c00986cb0ee60f042e486cd044e001c2ed81fd03f601dc73143c187822e1c2dd81cf0d96004c366875e8ee72e1c1e081cf002616ec3878e068ebf386c2fe8e0e8e1f1b3436545bb8b7604545c345bb9ada0f042dd82a71ba91bae2ad82008b770ec41db82b90bb614640fe81f9077607ec2dd84f709f2386471687d71a461bac5718a9b00aa08bc58a46eb8baa07f40fb81f903f6048c0db8af91a9206a410b857b167116ee0fb81f917162fd40d481a723050f0671083c10b9216ea366c4810c320e72365c5d515a90f061e08de2882b210c20a46879c7e35ec7d78e0a8b972c2c14545c983ee07ec42c81788b87170c649815b17f9170e0ae8159184510b6216821f1c0d16ee72785fd1c89158671785fd1c45137e3ab8736889f115c704442d843e383c2088d16882b04641ce43c18c0239121cfc1fd03f20034686439d8baa15ec102428b8baa15fc145439b8ca62f921cbc2151b5d0ce66638a7885c334dc696832b1f2d0a361dd83b104890a2e19c8048845736346928a7f1b55087e68d8d1f081e388a10ec01f004a3422108c1fd03ee099c070420587620ea4100c333009107568b2887683a307148e8833c838b144419e41a18a9e2b620c2c6c102eb153c27241718aa213920a2c551028904c60f7815905fe2bfc0c240dd871205ec0f240db82f6079a068c6a10e3d02ae18c813d0341026e36c871e81331b6433c40978a2e323428c406b8a8e016430980ab01f5019e0338fbf2255019e2b4856d2265018e033831301320e240b982ef00ce02640b98389012e0c4c031806f05c1018e033809902e60c4c0fa81f1073a0e7c2e4809b04020e24179868900c60e5404b80d100d6005c11582c11546036c67e8e0d022e094406f81e715420b5c55285af154e135470f8d9f1bf20ff40e8832b2341036e033809902e60e2404b806b041639da035c20100ce02640b98389012e02f4189809b0b960e7c1cb85bb03e207d406d80dd019e2a647068aa1154a01d454f83f3090a09743e4881e80c7011c014806900d6018c3048a97153e2aa430986fb0d5d0346451806f01aa083204cc09700ce026c0f881f503de2a547c98915122601bc04c80d1002e213c098413987e61052098c171070e38f2081c3f3090902660f781f10136011c033809716be07d454a810500de2d5404c8b6b0206192a04cc1f103de2d641cf839d0c2204e4102821c812f019c04d81f103ea07bc023809701322a545af806f1afa2d545b58611026204e63c988570f5104c61cf839d043d034e2e5839f072e16ec22d88970e1d025e03380d3012e0e240b985b303d5025e033809b03e207d40f78a9516be01bc085810916aa025c308864b16d5025e0f8809b03de019c0fa8a9500de2d540848b5f012e011c09881f103de2d542e585c9073e0e7410e87ab0fc20fdc20a4131840249841028b5881a7034c04bc1f103de026c033809716cd034e16b8067013607c40f7809916be2d8c1f98d5b00ce07d404d81ef03e22a5403780d30582338c6f940d384a209641068ddc8133019c04bc38902e64702033c09b03e607c40f78adb0712034c8e0809b01a607c40f981ef15b6019c1c488d503ea2a0c46b8175002e026456f828d012e113a04cc1f303e2026c0f78adb01a607d45418131099e02646be810f050e2b841188ae50f5a16d426f409983e207cc0fa809b150604c403988d511ae07bc56d817501a6019c00b83890582026404081e915d216bc2d98aef15d610d46af813919c637da09cc25104b208346ef413183e607c404d88d511ae07bc56d817501a62bb4033801703ea2a0c573807d05220e64570823115ca1eb42e885af0b66043c5778aeb0806026404083f315d210d470e406783e207cc0fa8a83008e009c03280671afa2b745738af104922b7c10881c481a707c40f9809b03ea2a0c0698adf01fe1d7a069c1f103e6026c0fa8a8301fe092204dc1f301360e2409883c101a60034009801502ea3e9c0f385b5038e070c1b1835906ce045c09c86eb03aa2cac58f8b29164e2cbc26a86cd1ca5) (q (ReplayFast.packedGroup 6 0xcf20e9c0490675055e02482d70b563264609833c826f19cc2a786430d860b940bd40b785da083c053c6a1063e19cc1d9409f8ace216a04ec08303a5024e05391f6809b0f0c2fc8846809711f421c4049809601241cf404b809601242b0404b83f6012c0fe87d7076e0eec11783a9013a0124179820f013e024c026875e813f0e5c68940938ebe07dc0fd8b16809b01340b1815d236901363af81f703f62c740ac8bce8093012c2ed85d5012617e4024804d019633ec2bf888d1b81013605b80490ab6027c1dd85df0096024c32585db076e17e436185e3078617540fe81fb009a00ac492807701ce15fc22592070c721c1c1288db51bb20cac33440e78bc61c4c34f820b0c6d02de02580930bf2176c67d86ca80930ec402580930bf21c141d4804907360cda026c09f0096024c1db83bb045e213c2fc85db0bca01343af85d503fa07e42ad8cfb09ca15fc1f283e1042e093c2038dc1047a02dc20a81cd0b75027e049804b0bb60edc2fc86c30bca02741d482ef0d41024e02583c3013a0edc0fe81f90752024c177809f042e039c1ce86550c2e17dc0ab8137111a172209bc3a9026e02741db82ef02ae0ec419980490ab6012c0fc81fd042e013411e86071ae104de24e813682af1d7c0fb81f903f6248446a81591225039e04e83b70752024c177872b0d95027e1d4828b013a0edc04982ef0e55024e02583c303fe082432a85f70c2e012c1e181ff0b95013604980191e160064049804b03f207f410b804d078617540fd80e7013e01e41ee8bc30409039e00c804b076e07e41d881fb0859027e68983b707620eec1d4801d1609024e02583b703fa0ec41dd83a903f61b6c6e5801b1a261f5c2ff8dc0809736ec04f85df009611dc04087ab0bb648142ea8157043a024c36380e708ae33ac63b4093813e012c6dd92050bbe11dc04087ab01263242100c3311591055e0168f9081cf0a343af409f8bbe11bc025cdbb0096008c698804d83fa07e41e0404b8ebe0ec41dd804b010e01340e68245016d0136026809f0ebe039c04182011ac211346ac40e7809a027c3b280e703da3582073c09f009a18642288495013e1d7c073852703da3572073c09f009a1864229855b0ebe470c6e0404b813e012c125809d040a156c170404b813e013430c80811bd61b3422885db0bbe10c40258495043d02de0ab81fd03ee07e405b8b6101122ad205bc1fd03ee07e4048808d1529027e10880b701ce0a6c1ed88131b8a31242ad8569013e372214dd20503f20a6c6bd8e3b036e11941208b7e81cf481405b821101ce0a6c2ed851d03fa07e46bd8e3f0d0e06dc27e87a715450a6e1ed881307620ea43758c4881cf49cc10880b709d6328c22f8dc4816f08440fe81f90536481405b8d3d03fa07e405b83b107520ae469386eb01cd0ae63af83b107521bac7cb429b83fa07e41959205016e34da108c75f008236bc14d82110ebe00d46898005053607f40fd80790efa466214dc75f0076354a146c0350076341a125c1ed1a4d08ae2b68f9683db020c86a40e783fa07dc3a3919d1026094421e847901cd055e0fe81f703f22f745ab808b1559024e10f8092811f1d1c3ff404d8bb60edc1d883a9066a10a40268157057214740f6822b03f207ec195808f1b0a06dc5cd8ae5024a2e22047c32b03f2023c6c681b709fa2e6a115c1f91c3235dc153832b036e2e220f6cdbb051610a42ed81570a3a0ec41db82b9009a0ea419a828d0496020c11581ed1a9108ae14685db0a3a02740fe81f904550a360fe81f91a52363405b832d04760ce2125c28b07620edc15c83a9066a01242ad809d03fa07e4012823d010208ae05b87ab0476092c115832d0671092e3db824b14f239aa125c2a709fa0a6c643423d813a0b8469341ed8f5a352a0abc28b049634c40fe81f901022cd2047c0230ebe01243f9855b03f61f2419c808f1f2e1c9437a823d0da607b43c58cf3036206cc0ab8091168107b63af81ed0f6e1f4c11c82a906f60b1441f404d87620ea419a80490ab61d7c0fe81f71be23804145828d0662008c7cb8d5901061b1c6fa804319e61edc02682388f5b0cb427e82a7190d10a636587ad07620ea419a828b04960a341958dbb0092156c3af81fd03f21ef46a580810f5602cc6928429003238cc7cb86c71ad11ef63af83c9009207f40fc8339047602dc3de823904a21f943e982a905820b445988d348fcb156c3af81fd03ee1e2c5648c411a4d1ef63af80490ab607ec3db87b50f1645cc56481b30552457c69381590e86020c47790e886731d7c024855b03f629e43bf87b70f1606cc0ac816316890a36145875f03fa07e46f88e011a6e020405b87ab04760ce468a424b87620ea419a8db50656092c14687bc811f21f443f878b0e921f540d8823722be023c3a1428d810e0a323f0c78b230d092e195824a8f931b4443e887f0f161f94679424b810e0ec41dd824b1ba211941208c668f7b1d7c0fb81fb1c2609043bf8bd902b22c7a3d6c7ad01fa36ea3d6c28b002619441e48c248f57009c6f5439d822e0e723d3c08d17011dce0908b488ebf02746c8424f83fa07e41d883bb042e093a387c66d0d85169e01085a68127021c2ed85df005e024a366c1fd03f2009c05945c99af206dc69d439797e60e5c6f345a78e7e1e248c34445888a005a2bbc457189510a62ed85df07e2) (ReplayFast.packedGroup 6 0x7fc17c83ad076a057429f82af0312320425a85910b2a25fc4948203039226fc07f8bc0896b1c943f48b0d096a28f42578a48896b12ac25a8a5288e323b44fb8a0713fa27e40f9859109561c941a6853f0fce476437f861b0c422c341238c62888317cc00785ef075a0e942d585b30b621b942298335160e19cc2208921140206a44a4444188e21102339c0d91781110648e89c903522502098c00900fa01dc26781f7008e004c1d683b5074a19a43aa84410a2e04740a481b50ce625b44db88e5139a1c941a682d70b6612842c389410f2e0dd413b81308db307fc79689ab04622862339c6690be617bc16b85ab0b6616c424986e5066a11c42958a0088e317bc2f986e50a3e0e4e0ff82031e5a29cc482839314c10eae004807d00ee133c0fb804705f22744474896f13d60eac2138441136a0b5c4f185b1072627b2220c77d17810eae39288e903e627442cb8047002607fc1ee841d0a1227642c8817b13c6057429f818919020abc3f48203095612d44da89dd0c5a279a157cfdb1fc614947ee418b8d720c84004831f00ee1ad432c85f3002617a40ff831b062a0be41d683b5074a1a14339814f08e20fbc22080ff17820eac36c818b055e27444da896f0406323c85842af801201dc023882111da0abc4b948218ef620840928fa105a63e32410c8dd040623923bdc1ff205d1b66004800f036a091c05c418b801201f403b86590bde062c4da891f0146266411889d3066a1b6458686368317002403b804703fe20844b988dd12da245c0f98545024a0dcc051818b12d61dec8f5834904de08d41d082ad1ae60b4c6c5482183fe0abc47688e504063d8c27b9034855f07fc2a2812503161dec11a82af06921e5c3ff82031ec51ffe4cd80a312411e5e4cb80a312390eae04380130012053c03b804703fe27ec4ef898511fe28fc4e181f304e2080c1b983ab125a028c4d383491b621e5a1d5c34b0242164c0df8d730e8a0eaa220c32100120c7c03e8077099e1ae42f4831506361ad423883ef084e07dc1da91350881147e4bb893b035a262a238c0130012053c03e8077099e19cc023865905f20eb41da851f0882072423883cb083a05ec3ff8a5913f6277c47f892d02ba04847a947ff802605ec3ff835d1242247c49885cb02ba3d4a3ffc8e91206172c7ba88911ed911c6213925708e1147e004807d00ee196417c8087014a03fc5e087ff0a3d207e1a2834f0696316a3ffc0130012053c02381ff07961ffc0bd881f138627ec4ef88ff14b224b410181211041207e009817b03fe207c48e8921123e24c446a82030b9620860ae8f54903f163c1ae88e90b9620ba3ffc98511ba0d7448b46f583fe0c4437a47e583fe3e123e4c5a30b5229aa351c5370aa2155c4fd8a050c8f197c18386ac83c30784252860703c216ac2e885cf03f216cc32387c900261a8c3f2817f0bbd1f9600981ff05ea05e4365831305e20dfc19589b88f93004c0ff87c91fea05fc0bc87bd86fe359a323c1e10b6616ac32386070d461f9424f90f68d47096424f8f3e8c8f12940f0c7f30f7a16d40f082d10bde0cac323863c83c307843de81df05ae1a8a3dec2d703c2003c07486cb0d0e003c0f080e904a21ef43f9c2d70fad1f262f985ef0dde1f223f2c1ff02aa0bd41688a01129206b43c046878d0e402a3ebc60721ed1f2621491108f7b0b4467147ad8bde18f20f0c6070be6004c2f782d71e7e09640f0863d0e2e16b489e84e91392159c89841e18c0e0b5c79f825921ee07fc0f082f520160b443d685af10411eb687b85f3002617bc2748a012262159c3c0913d06461c5c37741e183fe17bc3b285b503c21eae54e86348f4f17cc00986da8a0f17cc009850709c91d9600981ff0bde05e4365817f0c7a1d7e18986f587160bc2375c9fd07e627ca36dc54d09c91b3624681f68d97004c0ff81791ad605fa363c5691c4d1a8e303900a8d0f07fc3038fe28ce717cc00984e48cd317cc0098e1105ad177e0ff8fe30c0240922eac1ff008e01542ea45db897e02d22eac22912dd172e095812511a917262f985e905760c6465e451f898e109c28f846e8b7707fc114457383fe3d8c7b38e851ede104c10a897a885710ac2b085bb1d463a9420685728b7707fc2b08215205e104c2b9ca350c1e28ca2b0c98d131e18344bd451f898e07dc24982d68a1f29541f98a3481bb03740f444fb854e412a226d05b20aa41fc27e8f6c88970e9c19944398f6e1e2c0d84431824a062a1b2c365085b0a3c12344298ada10561988a1887cb12ac21a848287670ecc50c43db852a192a1e0c32b1ded0eee0d3895e876f181c03343b38352252a1d8c0890116268a1d4c04703110e7e199863a873b0ccc37643978a5624ca19ec1ff1ebe3e1c1688f94867717cc0ff913705e90ce60ff80631b5a085468843378616183c35742e1850203ea162c50b09c90ae616b8c990b5607da14dc013019617da036c2ed078a07fc16b84071662083c00b806d1cc6154c31986a2851b04540c6817885170cc433442218442088c0e9424f9d423abc1538e8483af194c30a81d684973364274423d898213343d141c5944628942fb40498092071210fc0491bdd074602481d0843b01245bc421780923e22108c049184d082e024850e841301244204205809215ca0fec04909f507ee024851e83f301248cf41f78092)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24c09883ad076a130c25f8247094325fc4c688a90012003c05a896b011a187c73c4441812604c435a86b9063e0c5419083b50942131426084c30882085c40f884d842e27cc50186111d55211e16a82d11d7d128600981f70b6605dc25088ed11b2240c0b18840894307dc2d9867310823a3c02a87e7116610bc250811090833a3c36cc1ff23a620fc7e0459b8d2e3f4a1cec09302621ad435c831f062a0c841ce859b0be6004c0ff81f703f216ac2d98911141205dc274867314d6127c21782af1472016c2eccea105a63a6a2cdc0930982101c0988321062a0c7c35c86b501260e7426284c10882085c75085e9001212fc1f581ff1d623a7c1cb82d313e5110604984bf098a0c8436c88f6873b00242f488dd132607e426284c1091a12fc454897b07d60e72049c31f012611044c1859f13111106049831b088227742cf89e288830e94190831506360c7c35a81310126110435c859703ee0eb42cd85d91d4227e414b833314251766049859f062a0c7c35a86b90b2e07dc190831b026211042cd881f13f9166e0ff805b00aa474c42085a50b36211c26787e7147228c414b85d91419211e45988d311920a5c2ec88b49083289c26788be907f085416990888883004c00481ff001e23b447488dd11f616942cd8911120a176431d829723a63a82077c05911e5024e18f832101de2374049889d0db223dc18a88ed02621ad435c8441103f207c750444180b223cc26384408eab3d8c10a8f6e8db30c8418d88e90026002400783ad076a115c36c866f029e23fc3aa8247016a07242e58ed48db322741d683b5121a1b6412388e08db3115c004800f0476023431080b51dd103be04981310d6a1ae40ff831f06360c5419083ad076a1b6441f897312de260c45484b1108209144b58349108e25fc04680ef0cde26443108ef31dee0b4c77f40ef92de004c004814f130a07242a281250b16245c69580ee90830c7c41f80930db204c435c8841108e25fa420c009001e0eb41da84571bd120fe41f809306360c541d683a500aa21044594847898e0eaa420c8b103fe474c14b8333116920fe098883e903f207c0ff8e9e907f07fc16b882190423a7a36cc09302621ad418f8403107e25ec10b86d8907f20fc02d8057115120fe20186d98db220863038ea4903f0b4c75846d9880607fc75f86031d7115ce454839d80ae0e5e75291f11d450e4e1998a0c843b0ccc4bb421780aa016c45b40979d3a10a474c409382621ad435c801300120c7c18d831506420eb41d28093029e1434289866f1f72100c04b82170ba2132c20183930be617bc1ce85ef001e32e210bcfb90be617bc19983930dda085c373409791da23a40098009001e100c1cb88f2812704c435c80130012003c18d831506420eb41d28093043a100c04b88f311da23a41cbc397073f0a5c1cf4097875a0ed412383ad074a0ccc04b4393866a0e4c4b789d313aa016c0914393872625cc4bd8977052e15247618ec5081a3b1a2a4ce2b0822104c87043979d42410c2089048872707fc1c989f1141a016c7508eb105a63a7a1c9c1ff02461f9c14b91d282472c6c75040978d7204c4049821d063e0c6c18a83ad160e025c493891f122e2484491805b052e3a8204bc1f30d7204c4049821d063e0c6c18a82f9103e025c090812313a225bc4ee89d313aa26644ef827706d61524256866f13d61c942ca8242843b133c217866903ed025e2b980090bd232b2049c1310d6a1ae42f98013001e17bc18f831b062a0c8417c83ad076a0e9404b84cb012607dc0898111010e029422082d702f610bc10e85af0b6a035422a83330dde0e5c40f839302421b644e289c1137627243bdc3f300cd1b6636c877b0fce080c40a87e91ead205616882d31ec11f9e4b9805b13e51dee2df8e871d163a245b48e8c872727444b789d5136a016c1c9421d82621ae404b84cb076a0c8418a86b502260b5c217801302f60c6c052844103ee003c2f786730ef616b438b821d072e1f9c4f28b4700cd1f9e0ff81211eaa18047ae477b89961bfe2f78e46888323ec476801305ae05ec481842f11e60fcc8358fc705aa410a04bc1310d72004c00485e9063e0c6c18a832108820fac201809702f61bfc47688f311ee23fc48188fb079a0fcc3bd8ff905a2438237fc4030bd200241f5801302f61bfc0b285c38f2e27520b2c1ff0b861fa402d81648dff17a400483eb168e1e5c37f87e70fd325cc0ae89888fcf016c6e94797945204942b946ff8f2e0fcc37f89828f2f262437fc05b1d1d12d633985c3096919ce33989fd02b22572339c15b02ba25222e1cff92012104c74b44b58b863f1a255c2971ead11c6493893107e624aa233c125024224b2220c1310d72133c1d5c2d7085d062e4f28945035a274a098c6b50d721964009800903fe0c7c18d831506420be41d683b5008e01dc03e84cf03ee165c0c5866f075604c421383cb07ba1424289817b088211c42338a69121a26440ae853f055e06241018779139a1e645e080d5017a259c1ba81dc88cf002403e8077075a0ed41a68673096a23dc47d859109561d543cb86ff08ce205444447978c361884586824716591d5604382450392238404888d48ce70eb41da8a4f1486164425586730dfe222440a8467010e09140e489a9012224c2339c3ad076a186c3108b0d048e31ca25ac1f3008e) (ReplayFast.packedGroup 6 0x133e26084cf01c5137e0c6817680bf137c02f47b987da17943dc46cd893e1b3206cc4c501b11d2e30a87a30c7a0a2493041db8c26151c18381db0e9521a62fe8ec88db7083c434820c8263288c00f86db1d5204c40b280811d4e276475285270a4a27347478eb10f6e0bb439581230eb1288e00f813102ca020475386db1d5201fc73f8c6508fa3a944ecd2251d411b6e00f8131001a0f2c75585ff1d4a1b6c2fe8eb08db7195420386db1cc527362b49165105248da3e0c1cd0f81272619591948263007c6d08019004a0f2c0988dd31d4904c60ff83c5002e045c09849c188ba32fa132c265110a0e2c59849bf878e32723dfc65707921efa4ddc5d7161d01360268642935716bc2be49618506091a4adc5af1b01255620084d508792546274894d89ca0b5c64c85ab22da07da13bc27706920e824a1c2ff02ba061a46dc07111b524fe2d584bf03ed24d634886629267153c350492d88da07b2495c61909010f7630c820b07ba15d4229492587460ebc135491d839a149c59949158786005c2f4916d07d9036606c8b9e845b0a1413583a50459243e18782f107460ada486c8111129241e04982e50d41241601883eb07da12fc02448fd9796398a47cc07d00ee133c21348f7996a053a478c55b19b923be2ff91150bfa448c16b85e50c022c0485540b78bca02dc660414b9b36052a0abc5e502ae13a2473c2d7193207e2471c6510a1a139246dc2871cd91ae61c886b88ef716843bd45d98b42176246bc17303d52356149831103a5232638986150c6d040e25681028df7183c37d8336914716a4063889a85b3205416c8f54913f0e3c38f4897943625840d389349113022c0908e6e880b46ac20282e0910f00542d9817890b7194428687b8909b15041e688da860f0c1c358483f8cde1b0a3cbc49d08e51dee346870c8ed702fc13980fa8c8f150c32346bf89aa166437b46bb82e61ae62da81e68d6f009c03f876b06c602ca326c55706421afa2ecc6970e19040e2cf810281370e1404d42e1897a0b822ead06704823b82218c305086106260ad81888a3f12ec1828dec87571954274439386aa0e040e9421da2e6460439c829d09b219843684165803e008c73841319d5219347514093862a17cc04981650262173c2d886a50d7504c60b2831f062a0c8410e88ed06361f9c098431b8aa613040fb413186360c5410e89d1064223b40b281310126004c004831f00fa093c0d081f7098a130c426421d82ca04c418f8315064208740fb84c5098208f40778ea1002607fc74f82d102f63a3a077c21701de227210ec131012617cc00980090bd207fc18f831b062a0c8435b85530a9e06840bd807d07da1394420821d23a60e4c0c182d985aa0b6210ec1ff108e3a820b2c21d02ca024c00481ff063e0c841d5851f1d3d0eae19081650126002418f83ab0a3f01f42a98db703ee10bc2f7871b0c6910be1da864a875708743008eaa866b0cd42ec439f84fe09dc4d6433583fe211c16d8ec8843b05940988321008e0cd40fb821d073e227402c83ab11e50e7e0b2833503ee087402381310756085a19ac335008e04c404985f3002600242f4831f06360c5419086b70aa6153c0d083ed09ca0e4c02d8796872707fc8e988ed11fe20fc685421d876a05940238111066a04c40ff831f062a0c841d683a523a608741cf805b0fce0a5c1c9439f8026002400783ad074a0e7c4764335808e0594098831b06420ed447485d500b622c44ea81110aa607dc10ec553226a10ba0b2c13106360c840b2821d11d2175402d88b1099e27520b2c321063e059411ec00900ee133c03e421d8a3e133c1908315063e04c410e85d70126004c00481ff001e0eb41d286bb23a608f414b8335116a015431d451f86420c5418f8131043a175c04981ff075a0e9435d91d3052e147c02d8217141a13443d183348a3f004c004800f11e618ec02c8335113a13443d142dd91f6016c513421d91da1f9c02a84cf116505960098321062a05ec0ff80931d3e175c2f983ad074a1aec7508e8f0d4a1c4c1688335024627c2098c093043a1aec098831f00120c54190855300fa059210ec6b7063e002419083ad074a087416e807d099e07dc35c87150b5a16d419a851e8d730c5435ac5f30d490b76098831f062a0c840b2421d863e04c40048315064201dc0b2c8dd002605ec3f48e8e82630c7c19088dd03e60c6c4b7831512e60be41d683a502620594344821d099e1334454898d05021ca43f4833312ee0a5c1b5834105b9087646e885712e600242f4840312f6015c45484cb07d6152414b821c82cb059404986ba88830b4c1cecfe90a4a3fb2098c16501261aec1908315063e05940988047130607dc2f98013001e17bc16b86a5131210bc38a85ad12f611544c584e90ef504c62f981f90d4a04c20b2c047063e0c8446e8013001217a418a85530a9e05ec3f4897b080e0fb40b2840f08223ffa098c8dd12e6004c0fb81f90b66264c0bb86730b362622049c5f3002617bc18f831506420eb41d286b90d6a024c1ce8707088225cc46e813110ae07dc2d585b3131613a40bb867313121a5c7fa901d065613544bb8985066a19bc3724857898a1304454881f80ae25ea098c31f064211041ce809302621ad435c831510ae07dc262881e90af23744b980130b6605dc33989890d2e3a6a40fc441063e)) (q (ReplayFast.packedGroup 6 0x153c144835b078e0f0c2379157002202d41478ad705b2090c1ae837b06090d76005807d07920f0c1ed865908990c1618a821f0d7a083432c83cd12e222ac46f8919060a0d720e2c289038a0af21edc20f079a25c4455897511be246417d835d80ae0d721e6c3c3078a1512147c00b002202d403d801507860f140a78ad705b2090c21783cd072e016445e4243801600540a7807b13ae25f445c877300aa23d20e2c1f70b2e018c1e183c90862220c1e2842705120f1c237800b0136455c2f686c50e2e1b74720864b041a378413683b5052a1b0403d8689051e07142258a2a838b002c03d820d0be2179c2f684ab07b626840e2897d137a22e451d8a2f06920c0c0fa84b70a72090a1edc54108220f6c25984bb117912ae2c58583148d10461e183c50a8a26521edc7230e121cb444c88a7074307d440c428f93ae27844ed89ef128e1504259858b0e590a2603183c30742220c1e2842700160f6c1d08063078e0f0c23783c908620a2414783c520ae10441cb44318cde1452144c3a111060a3c03183c50786109c005842f0c960a2414a820d00f61512217c987079a2602208c3c3078a1044209905087b70f6c03d428f80c60f141e183a1084e283c325828f0512268411889bc8743018c00a809b0016153c2ab855303420dec6998431074228ac47a8a0f024a12ac441842e895723d4517801502f612ac4fa43a1886234cc1bd80630016154c2ab888300fa10bc1d044ab82ba12aa1d0c20f07860f142a283970742237a225c3c3078a15144c3442f885e018a218c88300c6155c04d88eb0aa6275c1e183c5001601f44b8805b072d10be2178e41041910be00a8c1905e90e861e183c50a92016c4bc829712e90dee3598d3285b3002c03e892f1456240452089e1130e230c02d888884331c8c610406380c6026e1b0867a80c710bc0318093002600240d0883f013605420c0c4991c8d026e0fb80930d821c6c37f85ab06ce17bc325870308963942031c42f03fe024c0e480090bd2018c04d81810a9e155c2a988dd080e0fb4479807d0a89060604981808137024c04d81818d821c6c0fb409b83fe024c0e480130b9e153c2a9818112de261416c81250d66306404d82f512ee1fa4255897283030604004855300fa17a42a783ed080e07fc10c82ad8a8a28a210cc1810012154c03e85e90a9e0fb4009809303fe086435e8c19055a016c2e142ad83fe0bd47428ea11d1e049442389d0843300242a985e90a9e0fb400985f309ca1acc2264063885e07fc04981c90be6004c00485e9055a018c0c082190a9e154c35984e507da01f416c82ff049e11344ef42ff801217a41f6805b089a28a216cc0090bd20fb400985f309ca09de2268984843317cc15686a5030207fc00985ef03ee192c14482ff09fd018e217821900c6190a10cc42f03fe024c0e4800911d22374325829500ee018c361824f0aa603ba0e4c293044d018e2f982ad0d4a1a241b280930d6619bc0fb859705b20554175864b052a0a2403188b113c6277c4f688e9136a14e43d2837b128a463c451879b13ba20442d5853309aa2792031c64b05120a4c14a826d02aa07dc2cb8365001e018c4d98993139e234c4888349060607d43d280e112d20de48c780bf0f3235543c840638e46192c149829504da05540fb859706ca018c4cb89c512da270c45788e5069214e418181f50f4a06944a0804706fa0e8467288050f2614d4303821880c71c8c3258295075e09b40aa81f70b2e0d941bd84310f4a0694023806303920c0c13b8bc9127a463c456427786061c8c3cc879f1ce6226413b870d23c626720e4c293052a0ebc136896b0c5a22a449d879d017e1d3c07a80870112072448b462d852a0a4c454918f127510c600981f70bde0bfe6f0817885b3024c0ff8609072a13fc474891111c20da41c38389044e1c8c1a488e511b2237413781ef0ede0c0c3c242ad86ca024c2f9801303fe2dcc33686c10d7a1f440c285371832196417a86ff0c5a2754156890311d223b448888e111ca1a5c1a4826f1bae068a156c1ff05ea0d940f982ad13f6269c52c89df14be270c1a4826f03450ab60f981ff05ea101c1b2843114d626a44fe89e3138a0d2417f812504de2a1c16c91bd055910c60f981ff05ea0d9440a815d133626dc4e88a09069209bc1bd8305024a1c8c2d083a1109a47ac4fb84311a1e0a4c3f3481583e607fc17a82af102a266c4db89d114120d24137837b060a04943918b18902b205409289ed0d2e40942ff900a902b20547ab49d583fe0bd451c8a2913aa27cc4798a2d024a057434b8f608a8b2a241cb8413081e4192218c54508612a267519057042a40ba3b9ce850ee62eac0928ae68ee704ac3b9484d8966162c4264a878e460dec6724a858e4633fa336c66f16ed199e18f822684871c8c1bd85a1048510be32583af0e0a199c217866d161529ce7c78f9509ea3e32388c3770e21243648685328ccf192c1d78702885f29cc21786bd0cce17dc32583af16992a0e39185a10d2e3082539c66d0c960ed435e4a3f86fa1c3251ec4c903ed28c623481f687bb18646fd8b3d231613041ee41438b5616bc0744111800e0bb4350817b02862df206cc11101b20a441064a258ca6464c35286e5062a20fa243c4871899288e197856d087a203c409878922e6457c0d8829d024e1d1a4ecc41903ed) (ReplayFast.packedGroup 6 0x4c2f786e70dde27c419c90f70a4e440c27281a7124204fc63e414580e204cc0ff85f3002617bc17a817906260dc4377801302f20ce487b81ff0de104ce0698071002604cc12983a1028a1f2436281ff05ea282451f88930e8a47644fe837f02c227ec00985f309ca420419186c509aa0a7c50087d30f9e1b743c587430f66281c0d8858d06a6054c0949217037d094e00980d300e2094c160817f0a023f4a0f0c1e1202914060b1834b8656285a19cc4070aaa0ae2129c0d300e21b140ff832b13e2288417a837d02aa1b2c19c903c82670e840998253065627c2129c13301a601c400981ff0d8a0bd40aa86cb02f20c4c178836904a60ce61958a2113720964316425383fe40f2099c071002604cc0a2c33902fd04ce19183a101a601c4362837f074201c40ff82f501a627f4333814513a2154481e80d3039a01c40ff82f513fa199c504837d0f9207bc362878104a2094c0ff82f5001e04cc4b9831d234601bc0708f288267003c1818a851e520cfc1a5834901c2266c3ff813286ff1f240ff82f5141228fc44c879f06fa3f8c0ee80bd04b20dfc4db43a180e2004c160817f0741051e0a382ba87433f4c0ff846286ff07fc0c3c381124a0cca069c07112d2034c4ac837f0742061c4ae81ff05ea252434b8fd308c70b4481e41878646257436281ff05ea25241bb85d911321a5c39185a1002637f47fa867311b215441e590f70a4e14840c38de5108a081487f855b0dba12a465f8bb112cd0f2e0ff90a519320b5c0fb81e1092643fa1d0c95d12d201c40ff837f05ea252434b80d312b2004c004800f0c620e8433988d9028a251414b904c8743004c00780090c620cac7fa437f80e217cc0098009001e17bc365817f02f2250418983710dce18c4118893d027b0d9431b40d392d2257403885f3002607fc2f784eb09ca04f406986ef12be13540c382f506732efc1b8418792ba004c0ff817f12921a5c88190d105a2407209ec96912ba01c42f980130bde1b143738967030e024c1b8817f12920ddc34b85d9112622548ec8c81027a19643308c89128904f61b8894912ce14e427585f30bd20ce4342835507720ad4489811d027a250c46c437183fe19ea0c3c96709d625742f980130bd207fc33e89650cb61a340c383390f7a05fa19cd10f03fe437c17a902905a225220c3c01303fe05e446c82f50ce640a2069c0130be613ac272895d0a7225a439185a100e200240ff800f0d8a1b74318837101a62594346877b1126225444c8745109203c46408647128a0ce40bc88d905ea19cc3f1830d203a13e40c3433986c213ac2e48319023a04f415b89130cb207c41a2858f103206fc28084a9010e118c1e5847712a5034e4b4801312ba01c40ff80d30d2e252417a8b7302f1034e04d89450026003c00486dd0c6201c4069817f12920a5c7fa867316e62362069c6c512d225742d08013001e002436e863106e21c3444c85390e4601c40ff82f502f2155c3b285ab127e07dc4a984a9098a162c1d088a480e301c41bf9193012617cc35285f50026034c1c3839502f2155c19c85ab03ee12245e180130b6e05e219cc5f30d4a0dfc06983870bde30ac37740d380e20dfc8c988c90986002a038d19306fe024c2f986a50bde01c4377835b0c7a087c3d140718be61a942f78071070e18f2038c37f0dba464c04985f30d4a1a240ff86c5072a055403880d30f921d2c510893906ce1e8c1b2821f052b26cc147c231139d034e8c9837f0136024c2f986a50d12004c004800f0d8a18c44ae8969122625141b885a106ce1c340e9888f01a624ec46a87a281a709b439183711ce607d419c80d3114a0a544b14071802617cc352919301260e540bc815506fe1b7404d868900121b140da828f00e205442dbc557012620fa038c1ff001e2df40388710851f0a3c4b481a714410a3e2db85b9051e28340d3894e8b7325740d38a16851f004c004800f0a7616e4318895706e20fcc147870c8b7314ec51f81a7112a284c40883f30a6916de2db85b90b4216943858a2c8e970df451f88990f3e077405e874a8c43187c3108a7689f73dc427d908c8ea707fc4c6854514651c2e527895714ae14ec396437fa32617bc2f986e70d4a0dfc04983950dca004c0bc855703fe003c19983af0e16192c26184d10e23038c3a5470b83fe23243d1826b0b560eee24881f6876716442c9893683570ecc0d583ba8e131ca43938a748e0707fc2a246bd8dda16b4373467b86fe0bc2336c7551d09199e0e5867302c623b2316c5a90ea61c2a2e1c553084d165e29482db13f915062d58c1e8a2b402c80a847d1e2513f634b890d038912ee540829c896f1d1c400881312aa2e32255ced104823c92225c69b1c9510c618d8406885f29e41988438828b0c640a24411a4723f6a1edcfdf078a17fc7ed43cda16a40ba0c0c5d10c2e06021bdc07f01fe3b4a1aec0e31a9a0392182c00d19a10a261448f5f200213dc80d428985123d6c27e8ffc85b33f447e182a71ea50a3e44a88110a690a2627c84f51eb105f60f4817c848705540f341c58d2e1c420d0c3f301823cfa05cc3c5078e035c2534063876e3cb2005c28906b6002c18f82930cce2fec0e9400b8136018c00a800b038a06842a98557078e0f0c2379157002201f41218295022631f405c4243838a155c2a98063001601f404d80150342))) (q (q (ReplayFast.packedGroup 6 0x7fc4a48941040640f2082c161026601cc64c80a3001217a40ff800f099e1b5424882f501c60414265822907d6094c15081630a8a253a150c1ff0a8a27ca129c97302c624ea118c71300e1069e00780e1098a03a20b0c07300e204cc0638c990e261a1a099c071002604ca063c071002607fc34480c702fe1d7c0bc40c78d1201cc64c80a300e217cc00981ff05ea08c4269884509ca1b8406381450a5a05841508253034d0a8616a81a7929227c40d3892082c304fc58383ad1a09031e344869903fe0bd4007894913e2031c4fc8633098a26dc45980e1017e2ed2063c94906de07fc1508bb5018e0582150c9490b46003c05e84cf03ba27cc3cd853b07e6204429842318d1207fc0398c990542028a0b0c0c1136e22cc1c7809b850e09aa039c0a30be6004c0ff809b02fe01cc118840702c2155c0b886a1051e181414a42ad8be6004c0b881ff0543181414742958be6155c35081ff002605c4203828f0bbe00242f4855107da17cc00981710c0e44c488b815f21ed0a3e157828f2176149c868416182c201c2147c5290a5a42ca13bc2d305b60e72118c07300e215540b041bd83fe0abc22085de8377196c0dd41ad9fe60b4c8144185a03a0b4c7f641618e2e07da039c0a301360514009817f00e217cc00485e903fe01cc04981610e2a07dc35989330aa613941f688f703520a241148159130905860498145002605fc2f980090bd207fc3e881850d82101c2a782af07da06a4114815902c225ec2a48e92835300240ff8e1482c307fc114815912e623744bd833505a612d4207900280e7028c04d8145002605fc2f981ff0d420584039822912e6263c3488fd280e717cc04d86a101460514009817f03fe01cc7f185fd1fbd062621088e680e7026c0b080470be61a840518145002605fc03885e903fe3f4c7e18fcd05a625244768a0512e6168c29f830d03121aa43bc8fd10f3206a41488073044e101c18b88910cfe3f2c36b8844835325240ff800f1166463c4db838f0c660a14071826a82c317cc04d86a101460514009817f00e20024007821302b201f40b08fd31f863f341698a050c1e280c314862b136e03a412c8f0682c3004c04d817f014601c40ff816111ce07dc15785ad108905860ff84210f4e0aba0a2c6670ce6236204dc071002607fc0a2831302f2026a0acc1ff1d1e3f0410a8fcc828b01c41c585f3002600242f481ff05de0bc40bc87150d3607dc0c8855502e215440ca84070b920fb42dd868304ee04f62f485f30d0600241f681ff089a0ab2051c0710026028c099c17f03fe0e2c0bc83130e260bc2055c1ff1e46085478b40a380e21c4c0998a1706561b1409980a314ce01c409e86d7015607fc7fa86051fad02ae50b81ff05ea27f44ae85f30bd20564481864d0aae18240a281610d0a02ac0de414592ba07fc17a850113f9028e051813300e206b40a286d70279051635381ff05ea27f450b85f30bd229a40d489e30cfe0a5c32e81448353257435381a9142d06b635380a30266285c4ae8071027a1b5c11881a914d21a9c2f985e9035a278a118c1ff05ea27f450b895d052e278c0d4c1a9037b069c49841a98be617a41af82b519420ada051c95d0266285c1b780710be600241da83ad0126299c0d48903037a278c187831713fa19cc350898904de08c41a28343126226a412280a300ee2102137c27104fe27143158a6284631c9c36c8346837b01c40ff809b054206a4481809314ce04cc50b80710be617a44fe8673052e04f436b8a69035b19fc72c41a98126299c0998a1700e217cc2f481ff06260c644fe86a113c60a5c09e86d714d219fc32e8ff3028b428c16d910e827b285c4ae81ad14c104ce4ae8071070a1b8453081a906660d64498409b8e260bd2038c0710266026c09e8a6b03fe0bd434a89fc827b026c09e8071002605fc0bc831306e20d2a069ca210d1a287a04dc13d026601c404d869303fe0bd450482d305aa07fc7e0409b827a04cc06987c900e217cc00981ff0bde1b140aa86cb02fe05e4189837105e21b9c1b483a3074e091c0a281bd01360cac4e941bd846207bc19589b9133a09bc1a481bd150a2264181879f12ee463c3b8806f116908c614a8a20828b0514118868d051e2882118ca1f0462272a15cccf91ed104f60998603027905164d9868d135d04f609e813301a601c40ff814505ea0ae420382d7069a0b2418d8b730926199c7f8823f1fd50d36346869114110b2653e869714090ae60ff82f51fd2094c3338a090d1a2dcc502414580e217cc00985ef02fe05e418983710dde0ce4821413d826601c42f980130bde051415c86cb02fe05e44e2831306e21b9c50b8231027a26a215cca6b03fe0bd44fe868f04a6299c20382d7093e0c6a129c1ff1fd20b6c84d41bf880e154c15c4161823a19643378675027e29a44f1893105f60d343ec83b8828b180c099c0d30f9201c400981ff0d8a04cc852814502fe3fd4339816102c60b244818a6b147e225407881bf07961f5a0dfc0090bd214dc2a885550aae101c1f68a2d14ce43dc875840d0d5d058603880d302660514009817f1fea05843e486c5141228fc44a80f113fa199c2f981cd1e7206fc49081a914021b7419c8a0721ee165429385210e5a440c2548171040906fe00783591cce071c19989d1074a0e043518769234505864fe86670be6) (ReplayFast.packedGroup 6 0x150c531890314b204ec28c80870116023409f8245123506f672f8070831f004c004818f02f60c3c0a7405980d6051c0638071072204341d683b502a6016412389a281f702f472f405990ba050442985c1095217bc25f84c70c722f0405e805901f206f44c440f9801207fc1184059875a0ed413e80f901f6021c02c8245133d054e42a91d910ba05040a380710722043403980c7075a12a40ff85ef0d8a09e40a984bf098e18e45e080bd01f203ec0438089008e08a40e3891700b2249a0dec983020625ea0a9c23b0012003c52480b50e0a293430e8153038e24a2035c14700e20e440868073018e0eb41da806b14c646ac194860d145a091c38284c713521884521406b828e01c41c8810d00e6031c1d683b5037a01ac12389ad134646ac263860d133d01ae1d684a904f201ac8d58bd30c1a1c1452684c7146d01ae254800903fe17bc52484bf098e18e45298a3317820fcc05e806b131a08c618e8079045106f60a380c700e20e440868073075a06f41d683b5042a0ca430d82470e0a26c210ac3ad076a091c4d641bd88ae0024007823b011a02d438286211dd1051e06380710722043403983ad076a1b140a382471159051e04988cf119a0eb425481470e0a23420a3c61d06a22f4c42a91d90df2054c32e865b114222c40a388c0821b1344086407380e2003c03981a1898618ac0728e5e82bb231445688bf116e04161f985d480e71964063809305f20eb41da8c99095217cc00981050dae13a41238073118a233446788ad0a7a09ec04c860f11520c4418e88b302f62274083c15d037902662bc86b080e7041436b80710132196406383ad076a091c00985f309d2024c038839119320854083830f06320c5c11e8072820f0eb41da8247042a07d4049870905f2326403881a104de14f411a8107140628744d689e70d220d041b582791995041e10a82f9012609bc29e870909520a0415086910d5a21bc4398c4708b60ca430682311332041c4e94231850207d4118899d06820dac3c142318462187c155ca11098e2832150c5d1002625cc18e80da84df1c245028a75143e26bc11889e8846b05bc5018a1d13ce0a5c348904c834317bc00791ed06220c4c11e81a1131a242402a826e834307fc17a815506260c441d683b5048e024c17c8281034205bc11a89e882df14f4307816f0d61068611e8093076a12a40ff85ef131e262c46e853d0b32068425087df097e02f493141a183ea024c38484a90bde068211ac311062608f40fa85ef001e47b40498709095208d44c7898b11ba14f42cc826f0343215c02b8639130625ec5e084c7017a06844bf426f9d623a9c11f8eac846b07fc11a890b00aa208211ac53d0c1e0c1c0b7c16f235508560fa80930e120be42548a6714c6285c4d48281068608544f1823113fa0c441898989047a240c30780551d5508c61a1828103ea0a5c4188235055508560498a6705f20c3c18b89fd13120dac307873c820b031c04985d100e20e442f980130bd219fc187831901b501ce009817b00e6263c4b988dd0d2205742ef407383fe0a3c0ac8073020a28141188a02821b17bc262810d01aa18e20b0ca7711a229340b089b0818f01c40638e5e82c3023430f85d51dfe149477e410d83fe17bc262809b0c71041e1b5836c818f175c360810d03fe01c41c882f1193212a40e580bd0922041c11381d3067e04cc128862b01aa031c4fe8a671312298c462830104de183c11881f50541031e38481ff02c2031c5028a75119e325c10a42a18e7a101416791d284a71d3c40b8c4701f2120c2308328842b29540ff800f0bde42243088a35098e11445258215214a431c21a832b0e81090e8d681b2842b07d413f82fd042a413417082cb0e61031e2548253018e27e41218a5284a70c2c0ff88b3119a1a44307827f1cb6436464a9106818f12a406384c704a627cc1218a3284a709f41f9806a818f003c2f78451018e27dc1218a48818f07d42cf853d0ba212a436281a104a61b5c2bd84d305421a4450180c7140d0a8629e86f70a6616442e38a7710ce0cda129ca0114de090e34882318c1e42220b0c70909521b144b9898f13062634454853d0d22167c0fa8161098e25fc063899103421b5c4c541a187ca1614614416192f615841f991388267124400785ef01ca134431c41078922003c083410d8ba201c41c88242820f098408380e4820b0b4482640738b2e14b4831407180e6175c038809304621b02063c5910e52186c6d286fc8147024c129407580121344266807a80e301c4389810502c204cc06380731932175c051807103fe0bd40a2810d063a468c03a806f0542058c4f988b3055e130c0d089f8855f27cc50281ff1406089c306828521b23d3c12c89b6854307fc4a48965129e094c4b1860d050f0a1c86c425383fe0722086c1ff05ea094c1508047021a25244b283010a7a0abc4a0820304e21bec86c89630c2613344a742af860207fc1c7826b0c5609b44b1860f0df60a1e1689106821b011c0ff8163140a14f4157810d136e0e3c13586330c560a1c4fc8a031166183c0608404821b011c12882b7067e00242f7871903a619240868639098201ea15bc27106f20c2c39381ef09521ccc3c1874f10e61dac19b88b309a2280a157c1ff17820aba150c1ff05ea094c2eb91a317820a840b182af936e40f412c8f288543)) (q (ReplayFast.packedGroup 6 0x16c38281050b6a34e458381c703d21ae40fb80db0dda047428380870116063c29b916d0a9a144437a830f0af607b40528075115223744b5896f12f609e428f405b875a0e94038801300b60c4469c81bb01b5016e03983ad00b60ac4583405b8126196403983ad076a091c2f980090bd219fc341808905ae023403e80c702820e7c04982f901e603e404c86b114c628cc529890910de016c2568803027103e629e8547145903ce16b8a67146a242c287805b1d95026604c8a2713ba0b740ed409985f212bc04c40c781260be446e898312d6263c4c68561095e09ec2a58098811b01642a684270a2631f2044c5e90be6024c34183b500b201c400485b303ee082c8b6854d00fa043c03a88dd0ae625ea03ac00900fa07fc077842b01f501ce1d683b5048e024c02c80710be600242f481ff001e01d4063830f00e616cc0fb8089020a1c14341820b0a9a01f4087864b016204ec0778477011a148a044c073018e0c3c03a805900e21b1407c86290b6607dc044854d075a1c1429b8009002605241da824701260be4079899913d2247c4b789eb13be279c1a7860f034103ce1d68705076a091c00481ff09f61cbc079866d00ee035c72f4089875a1c142d981f70a6e00240098149076a091c03e864b021a043c04480ef049d043e06b8cd2821b024c17c898f12de245c4c885610e5e20b207cc05900e201cc2d981f7018e0c3c03a83ad076a091c04983a50be600242f4800f0d0615340f381e900fa022c06b864b016212743cb808d1dd203e4077810d12fd03e673a823f1cf501ce0048013018e0c3c0a48075075a0ed4123809305f20e9402c80710be617a400785ef05ae34e408786590cfe1a0c0dd81f703d2082c2a6807d0c961d4c37f86d708aa18e423780d5016a03e40ae8073149605bc52141bb8be617bc2d785b50ddd043e03883ad1a72031c1878075076a091c02c85f30bde1c1408286bd1cbe07dc325810e8343163c0dd410f8012004c0a481ff0bde18e406a8077011213ec127872f01de19b42a680f38b96119c47f4089801e00240588999123e279c4f588b10112187477440c7875a0e9403885f30bde031c1d280710026036a03ac3ad00e20e942f985ef00ea031e2d785b506661bba03ac07100b2004c03a80c7062205ec1d281ff03d603fc11440c7876a17bc08780d501ae2b4a03ac00900260c440bd85f301261a841d683b5048e0e9402c8071001e02c403a85b303d61e5c04686b9042901d60078009075a0ed412380b1074a016403885ef00ea11cc22a857503cd01d616b800f00120eb41da8247016217cc04986a100e207fc04686b902a63bd43038efa80b301c40098009001e174402c81a10986132426884cd00ea031c1d283ad020a10b438280b5037a023407988d501b503ce0048079193203ca063c1a10c9217bc261805900e2031c10b87010449085e0d0864909a20024266807500f21dc426485ef001e130c02c8c9900e217cc37383831f620d5c059808d01e703cc03982171ce1031e0d0864909a20024266807500f21dc426485e907d617bc00784c308a201642eb85d100e217d42f98013018e1b9c372838319123ec45e181490a39031e2688009099a01e426485e907d6130c64c8013001e0d943828ccf016a0cfc1b380f300e6052404680c70612085c2df8bed049e277a03ac1a10992134402c807100ea08c41b2870506ce023400484c9001e134405a85f30c861a740b08214846301d40d084d10992016403885f30012003c2f786e70dca0e0c7d8835719de02cc04681730c861a9410ac1531dd901d610a81a10bde003c26484c308a201642e885f50be6004c0ff82310dca2f0c2bd81c911c601d48fd4231842a0684324805900e21c042f784c3044b2f340e942158342134426480590be6002400783b5075a024c18982470d3a054c05a81050e0a06f40468eec820b0eb41d2872081e7041447d408d811a03cc4d141bd8be617bc0e3870106b21b9a0d0c0590ba201c42f786370c6a12446c0416183fe0e246b3415382a60b245334153869a29ac34789fc828f0e243f24141828229d43088a348283183c3098a32827717cc34e8993131e22a44c488dd0ac225ec34680571d99016638980588243183c2ee4105920623cc08288e080ab01543ef40f983fe08a40798ee9021a19b407c891b1332048447040f98bde003c22880f91dc6187c21a8a52821b263430f896a81e70234079891a81f3291450c8a6f0c3e0f02046c08d011203e2046c8a1011a24a207dcebd0c0e3b2a07cc8bb01e70ec404888ac80df07fc148806f0449031e48d84710ba9022e2f9890680e726244b58983020a25ea02cc0710722003c08681a100e203ec063809300b20eb41da8073048e26ba039c0c70126016453a814700e20e44086806b1496054c26391ab146a03e43d4856080d7023430f80f280b3051c0fa80c701261c240388391021a0eb41da84a900260024007806b10ba311c0a0805908ae06f405e8491046201cc29e88450dae091c05a81c7076608d2039c0c7028e01ac42e814100b206f405e823100e2124422b8c4701261c241c8810d00e60eb41da8c990bae12a4004800f0116058404380b5027608ec10a416188ae07d4122870502c2164411ac7eb0b3e2694529808d027508c61d683b514c604ec043808d048a26a2045c53d0a96) (q (ReplayFast.packedGroup 6 0xec678429388f208961128251019603f410685e30c720a4c6809050844b0a5414d822505ae209433580fd0196178c00682a10ab615a422a911285430a1c13c927704dd08965fb828704f203f406585e3001a089429482d7222e0a8422a855b04de07341958ac918b21e2416087b50e56311488c42a1850e09e40aa80fd0196444c15091190ace09bc8e08581057a0cb48dc42a18e560b04671826e844b03f406585e3001a136c2ad845505ae089214dc29501fa032c2f1800d05360b5c7fc9113022a11540eb826f0ab60cac11c80fb0f6a32cc8b9925d09b10a6e14a826f0ad203f4065832b244a03ec11c8ff919661ed408a84d922e649740eb429581fa0a544778ffc852b0a1c13c80fd019644544468403053609bc32c8ce306560b5436d82c10472448c32287b70d3e1e2c14a429b81fa485214acf7d15910a1e3be827b81fa032c828427981fa3c6a137c0fd2081091e2fe90ea82cf07340b382c105ae451c598423d8ad249020ebc0fd1f1a03f411e8fa101963e6c2f285e3111a3e740eb923d1f3e085416b877d065611e4782803b039a18043a88f7b04a22cc41608c590ab615b42708fa322da1c4c51241d781fa032c7cd888d1f3a08f47d082d708f2075c7d1872b058220da0ebc0fd01963e6c3be8f0505ae11e44468f9d0ace1d8c0ea825104b21f4c7bd817790f60aa2073c7130bc6075c1cd88850646097c6a08d0102ee039a122c601042908f62fe8214846b181482e423183960382112c569222504be63a876d025d085e93d857b03ad085607e905683d716cc06e41db8712369a0e8c2ed02fd070e19686f3097506f62af8c4c820b14e408241bb808643b202fc03500bd06b604083dc8353168427e41a1883624520cdc02d03a101b642c806c81df0474077409b86fa026a05cc5b30171065e1c488d6831f0e2435d4177863e1c3a0b7c015053505b630a8aaa82d700bc59e41418a9a07f202fc0250306017a09dc3c307c5013e4158039009e1d1a064cb31071a4702029c00d04ce03a2027c04f0a4e20943d980cb002a004c02986030c0e40f4585903f065e21ac0e5891d1e2e3eec00680e908f21274436903280a7181c816404f9046456401c8527162646440068cb3009e2cc4160816b02da014c0e581cd080248d478c404f84a2099c78c81cd009e032209cc22f04520c44598410f8b5610fa086c38d070e05da07dc32b087208e207cc32b233903be012922081b707bc0f988d8818f002403c85ba815f130c31e409b8b52077204cc2d1046502360a0856080eb038c039c4a5077501c64a588b5017e26e202dc1ff01350166009800903fe01c402c805b01de07dc09c80730aae154c2a78075080e0e2417880898d66043a039c05901de07dc02d80710daa03cc039808d00ea06440cd86b9011101d609c80ef00e217cc00985ef01ba05ec03a408d8272016407781f700e217cc00985ef0aaa2f2c06e80758d721fe404c849d249901ce038805b0daa03cc09c805901de07dc009808d057601d42aa854d1796036c08683a3160e01ca046c07100b61b54079813900b203bc0fb85f3002617a42f7808d015e1c0469c82b50d06154406e817b093a1ae492640af8be6004c2f4867d0cfe154415a83a301b502362f980130bd202640bd80f90aa231f433e407580e2016c36a80f30272016407781f700ea026407c8b0718fa0d6404640998bde1ae45e681e6811b01d415d840700e2016c36a80f30272016407781f70be6004c2f786e70dda0e4435c8e5f0af6036c0ca80f9020e07b42a885bb038602bc09e864b01f501d609c80ef00e217cc2f78075011a1b9c3768e5f093a15ea046c0750576101c038805b0daa03cc09c805901de07dc2fa85f3002617bc1c187f906ae07a406d8195093a15442dd8d990dca04f431480fa80eb01c463e80c70576101c038805b0daa03cc09c805901de07dc00485e9027615641f68075032a16ec04c813d011a25cc4bb829712dd04ee09c805901de07dc03885f3002600242f485ef0aa2146c0bd83eb0d721504377413980b203bc0fb805b00e217cc00985ef09ca05c4282854f0daa03cc0bd80db0d721fe41d187050dcd04ae15c9042824b0e442ab869b01b5043e47b81a903fe08a400485e907da11345148703130904362f785f300e21ae407787f90dde079402c81f70bea004c8b69257178502260a985570b7607fc14a8a6713fa28b44c488410c260a1a03ac05901de07dc2a885570b92016c03880f300ea17a42f9868314ce27f44988a5913c604ac32f833c80eb0ab414a40738be61a8403980750111041e00785ef04c233da082c5830d7d03ee4b7872f09f503e616b85f3002600242f4817b1796155c2a8819503220fb42dd85c90d0604f44c4896f12f6260c48b898507e604ac15c8a7281e707fc5dd40ef80e217cc2f785af0b6a06ec37280c7870630aa02dc05b075a0e9402c80711a7206ec0fb819703cd029607788a9103e237204cc24f13a60cac750408d83fe15248e9897a811707fc226898514ba270c52d860f206e09647914089802605ec53389fd14b2278c32f85cb067901d60838a0513a227ec32f81251f563d7c2968fbc80e7004c0bd85f30d4207fc481890b11d223fc476828f0cbe1a4489d91490a4e06b202dc3b500b2192c03983ad076a091c04983a500b201c42f980130bde) (ReplayFast.packedGroup 6 0x816169832b0465055e02681568403016458541e3804e26fa0b6c73b0e8e20343fb8d4682cf14ec54140fd862e0e4a073c221041902c605880b30476113a066c5f91b46175c67d40cb96da2cc2042c04d08da462c0b580cb010a45b420c849303ed032e026820908920b5a053c039008a3a7a036c49b03ed013606580a700da01347e3811920c603342fc906920863dfc83690650c0240c45c8855c814f0334026806d0bf2223405390871f9a41c408c907b24864122053c88d019a013403680fd014e494c82285fd0c02101c20e902d0efa039c8ef8e8f1e0e13e400e814d806621c2073c8592099029e073804d014e05343008fc0829b039c08c8224814f053407380cd023a01b42fc84d3014e046c2fe86010fa640ec81e8af3058205f20a6c0e7111a1fea073c88d019a013403685f901ce3f2483a811910b20a9c608906f02da1f2c27c8bb881cf0534446806d19be033408e804d0bf203f491281671f960b648ef81d7048a3f542fe820501ce3f4a0b3c11910b217f40b640cd809a032c8c2922d241e0fe4446921f0c0248947c1404d819a059c82481e3111a41147b28117208e15a493e85fd0c021e34826902d0efa013478c8201209d059e0f180cd00da059c17b8ea082cf00740c18035019a412493680cd03c61cdc589877d02ce3c62112c601206907c600e8e9e83c749a4066c0cb019a419490880cb019a07c4831906502aa178c00685fd20d6078c7188b311e3a09441958295047211e43db878b24ee156c2b4845520c1078e0a6806d019617e483485e305820cac6a0829f03c61f3c4428325044907c603680cb0bf203348348155029a178c08b8f6903e240c4132832b18221f3c3d983250472094461f8b31110a0bcc112c7070e261b3c83641f1819638a4066c77d019905a6300908a819b01b42fc80cd02d23c9c01d81171ee6055477c82252076201c00e81f0844b01b42fc8224848b0cbc379856d05d108f684582298bfa425a0b4c169019a045c1148e35054e055440d806d0bf231a466f85e5080e0b5c17b841b07c211e408f819f09c2288c59b8205170600747594229829a05a4066811702aa01b42fc82291ede47fc19585fd1eea075c67d8f770de615b443c422980da08a460887d314fe0bdc73f4229839a0a9c03685e304ca0554066881b0bf231a419586db18222fc43e782bd181e1ecc1d783ad0eb2340417981e3119105a6066806d0bf2134c446814d20ea3c7c1fa82a7007607341148169100d08a68198809003a0bdc75342258c02421a0c3c3d92069033644680cd030e073410bcf21041f489478f4187819a07345b240cd82aa206c44685e50bc6083c0668d01074e0ebc199818705ae127c314924c841f055408d888d029a061c026816d047e469a0c3c5810a560af41958c1482db42049129076819b061c0aa811b103622340368cdf029a17e42f1816d0c6e18e42d88049019a2324112815505ea01b408d8cdf009204744468bff0af6083c203806d0bf210746db8229180e30045e2860f09aa48a2066c1550b0214ac066820f18620b4438e8c0305de0c541878311186e2fe45e8860f0cbe421a0b6c15510362234036814d0bf205b42c0852b019a0b44601821589fe4982066c52b2076033481f420f82aa0bd41128c0282db223403685f90bca178c16b816d0c6615ec66d418782aa206c446820f042a08f44648187042d08f60aa82f5180a089616882d520790856446820f05ae046c2f18265009a08545a885e50bc61bbc15086e4842b2234107816d0af5083e2c0852b186907c617b8eae829b053482592270196419c842888d20e61804364414d8196419c93880fd243a412c15380cb20ce4214608832b0f9a1f4c3e587cf16261e2c41487ed0f662234839823d244609ec93b411f829a010408f414d829a3c2401b8e7c829b00f401d814c83af106c20341d58c02427a0e1c31d1cc906e65988c3f23ae0e9c17941af8946368a0bec5e524f645843be86a50c861c740be414d80663a4208fc03b006a3a02066c6f3065e21e2053c56903a901360368cdf24f6012444681170bc6085c607835506b2053402686d480db091407e902f050e09e40368117019a075c137811901fa179419591df0076073440381b90eee1e2c93b81af0ab6047c8f982c105aa083c82e80a709c106e6440826e819b0a1c13c822500760854036826f022e075c15384d301960cac60887cd0fa61f2c3e78b130f161fb43d9927704f603343a18169865630443e787b30472096c12a81cd0fa61e2c0d781b924ee16240f887cb0fda1f34589803b054e04a408f81c30cca198c0b491f30e4a0c042cc856f0f2109ee0e6878b035e06e40f8803b0ac61d0c11c8129023e17f412a825b0cca198c0b491f30e4a0c0435587910b8e14ba112c06d09a603f4925406d80da0852066c0fd019641cc446905080db01b407e8601205d01b613780fd044a09ec14d806d05260334927429b84f6089424a806d0526033414d42a186b6303a066c495050e09e419580cd053e0b045988251052903361438279039a00ec07e87cd0fa646443c580cd24ee09442ad8f7d1662085c616839a85370a1c13c803b01fa489488e81cd0656135a0cec19d199901b613d822501fa003414d811d023601b447780fd244a17f424a911c853703f40eb923d022a489424a8ffa852b))))) (q (q (q (ReplayFast.packedGroup 6 0x4fc04384e7142a479c7be84ed1f01031e02d80670186030426185ef1cbe360431b40c380ce016c2f98013018605c424481f68187019c0a0832b00b20af42f980090bd207fc2be80ab143207dc29b85510aaa155c50b8a15141a0fb450f84d5018606ac4918fa903161a0c32f8f4b2296448486783d118f5030e03381410656016415e8e5f03ca065c51081550351019e02d849900b20af40a0832b00b616ac50c80670b6217cc09580c3085215ac7a0820504662d2c89f40c380b6019c0958013001e016415e8141065600242d986310b5628640ba817f058208cc7a485691f0103060fb84a70aaa101a055c059001e17bc2e8857d23d9019e2f980131c21016e0a0832b018e016415e800f0bde284c033845108aa016c4dc80c3018211ac05583508187019c00785ef08aa016c2d6863c818301642f980130afa05c40fb40ab84760b5c00785ef08a211ac26584c702ba030c255405b8bde003c033845508a2016415e8a13018e07fc4928961133a02ac009800f00b20af4004895b0c6217cc2d6838f0afa016c0b888b50422030425540ab80b20af450b8013001e00242f7806708aa256c31885f3144206fc4f886a502fe058c2cd406780b20af450980c70be6004c004800f021a18c4033857f067216b450b8a21015606fc4f886a502fe058c34b85148157019c02c857f0b5a1eb2033c013021a17cc274818102fe019c0df87ac80cf09dc02c82bd1426285c00985f309d2286416b806707e62834063810d030205fc189800f001218c40ff869b143e0b2449288db043e0e6445a8a1d12ee0304055860f08090b2613b80c700b20af45098a17002617cc2748a1905ae019c1f98a0d0aaa17bc31c871b063109de0638013021a17cc274818102fe0c4c0ff86cb05e20e2c3d6410d80b20af450981410be60b1c1a6812b021a206c8e08a17071227c416482d104ee1452086c059057a0b1c50c80c7069a397c51085f302e6285c35289f10d2e0434432914c821b10a42b5913e818f17bc063824f021a18f2163c0590b5e15fa086c01303fe17bc08687aa849f004c72f8178837f07fc2f789251782087c31a40c7818e016415e80130012003c2f781bf09a6093c0a1863b0c620b1c50c857f0b5a285c510815b0a7e18f410a81a9835227c2163c0130be6156c274429788523c4210ac1ff0429093e2f98013176e13a20dfc0c70bde060472f8bcd2381060609580590b02050415e80130012003c0a18a190c6205d42b6856b201e0a6c7a0417582ea15a47a681cd203d05d67a481cd202d050e1958140825701642c08141057a07fc796832b1431048e33982d1028a2cea063c059001e17bc06384550afa17bc007818108a9031e2f7800f08aa11440048571025607dc51881fd0996100c03c80c7014a0e5c02c82bd02462832095c5070be6004c0a187a7080601642f7800f08aa15c4199812b0602175c0a085f3002600240ff82bb09ca2d1c2a7829702ea0bd427f869d07160bbc188807d19a6029412741758dd627e2095c7a70806016415e8a0d142605d409583f3142d05d62f9801302871414272414180b20af42f98013001e17bc19a832502ea09440a0814308a218e431e84c90b5a397c0fb857d068a05c4199834282870504192833500b20af42f98013001e16ac087857d061205c419980dd068a0d0a0a0c335093a004c2f9832500b205d412881430afa139419a85ef24ae0af4007845101ca0d140a084cb141a284c50b81f707e6141c282812a8287003c0a1417580b20c9419a85f300260b1c0df85ab091215f40ba81f6837f016415e8345064a0b1c0df8335001e17bc2288347098e170c2368249133a31e48254347868a016415e8a13142e0c9416381bf068d0d46124899c858f016415e8345142e26e419283350be6004c00785ef143e0b1c2d686330c5615f422882d7142628742728141141a0fcc30690f2858f016415e8345142e0c9419a85f300261a7406983510b5612242be81f709ca0c0c3d3916d21d6283416390f686a307fc3f990a4869f132431a422589820892192c335064a22341a74325869a0c9402c82bd082a07fc2b58607213d0d3e1a6832500b20af418090f10ad628621a6c5f3002613a21a5c05919b10d1e50683f320850d1619883248687004c004800f0c62285c31d815b1f850d06303830082570aec02c82bd060204ac4e9433580b207fc81683350b0215fc334833d8c0e410a19ac32500b20af42149044866717cc0098171065303740bc432580b207fc853860122110c8e34e8cc50d49067e0d2819f06260c2a18cc4cd03ed0c560408c1c80db122c036430b823205fa184c61708a2114c24482ac860f01643df42e98062142c3dc411385d2142c08b85ab178502860fb854f1039019614884cb0142019408943038a060ab2180c32b066243e2179c1b7085d0ba6285811709c50b86284865109c10216042802f137d0b7621181f685b7001c02683ec835b17e401781ac85b30d740898d65074e3482167c331188a46b456442c98ce21a9215bc60120ad0ac626d918d18a10abe010801b1d0906062d68180855b15c40fb42a1866235ba14dc32d01310a4e5de87b6850f3b7c00d8ea284f703fc35b42798c9a05ea137c28522a5096e041809d093a03a40ef857c848b01342f28e10844b15340fb422182e60382104c3a503d1) (ReplayFast.packedGroup 6 0x287445a8a19097a02940828a0d0a9a2852037c059057a01540358a210d36287c50b853d00ae1df438e871b0be6004c007807d072a05e4044813301c207dc03781710aa215540ca819100e204f44bb408980aa1a2402b8059057a003c319862b1426038c50e806f095e25dc19b860f0af101f6009800f00b20af4004863100aa01ac510869b143e1c9c50b868900ae02f40a082f906260c3c188863b0112274c4bb807d06f226e4319862b14262874257812080fb168c0f781dd0f361e646408791054a0afa035c0550be61c1c34e806380ae016415e806b137209a402a8689017a004c004800f01260e5450b81550b42018c0ef863106fa226a031c70700ae01642f98013001e17bc03184e909ca15fc2a7806d08a20d3c156406380ae1df402c82bd03fe15f450c809d00c501ae383805500ae016415e80130012003c2f78251026618f431b849d094a0d2c0fb8a1900d6024c18d80a30142155c2a786b3142e25dc03e863b142a23dc17f84d51d5101ae02a85f30d39015602b8059057a17cc00985ef00d619e402a863d093a0d2c50c824b0a55015603580570282016415e85f3002607fc1c6805502aa0bd40f389f10b5e0b4450b877d09d20a3a02ac059057a01ac02b80df1426035445a84b1017a004c004800f0116058407981470c76024c4bb8a1f04fa0152045c059057a01ac02b80df1426035433c8a21017a004c00789f101160d7404b81f71796283450b81c51b3a040a04bc059057a01ac33c8a2106ee015c06f8a1301aa22d425881f50bde18d400784cd099228342288a11058e28642c28167142d022e02c82bd00d619e451080570be6004c0ff800f0b5e077c50b877d09d2471c34b81e1051d01ae0a08059057a17cc009800903fe003c318808b1442025c319889f071e173c2d688e7142e01ac36584e9238e27c4147816305a6078204bc059057a022c5108013001e00243188057028226e407480e1034e1274252862903f20d2c725871f143a14dc50c89f1074a0e9c13a859d0a02023602c82bd13e226e41bc8057017a05040098009001e07743cd879d19021f1412e82c3040625dc0378bc7075218ea045c013001e016415e805703fe1c1c045808d13e20bd404b80e9034e12940fb8a1702f2155c069409780b20af40ff808b011a27c436582f4811b016415e8697142d022e009800f00b20af4004863106fa16a402b80bd028207fc3b788990f3e026c0aa82f508c627c2038c55103221722035c01303fe2f9c17a406783fe0bd42f986b907121a7404982ee80b70ad4341405780ae016c24c806b00ce016c0a08059057a17cc00980090bd207fc00780dd01b6022c03884d3069a13942ad810f044a0fac0a1863b142e18c45088089141a14fc2d184b3012e3f647868d9704b203ec102808c812f01ac0a083cf00b207fc1fb8f0f201a31ec7ed408d8b261bda038c01300ce037402c82bd00e2050c044c0130012003c060863a80e307fc035805b00ce004c06e808b00ae02ac0fb808d011213fc10a85ef001e01642be8453057a050c4dc809708da161c12480710956267204bc009001e004c31d86890be617a40ff80970d3a287c314871d143a0bbc13a830f062202944bb8a0d02b208940cc8a150d060a22052c4b90c1a177204bc0130012024c2a786b3142a23dc14440898be6004c00489330d42024c18d8088811b01642be808b0026019c06e806b02820af40ff82f5011a050c50c89f1142e0a3c0c282d30ad640aa046c673028a240a045c88d00ad01ae033805b0026023202bc067002601ac04585d11b0205e402d834b00ce022c2608009098a01e403581ff045a029402b8059057a07fc76084291d75015e02d806b0116123426084c50696019c0a08059057a085402b82d1068227c2045c08b0256016402d806b0c66019c0a082bd0be6004c04b85b302f2085409186a502860c9c0f04097811604ac02d806b0c66019c0a0801303fe129c04b80dd080e1b2c17a831b0246054c2ef406b80ce016c009808b025601ac046c1eb02f1022e02d80590be6004c125406b80b20af402d806700d6022c046814105a2050c009800903fe003c31d89f105ea025c2d980c1942e056c31840978be6129c218869c811b016c1a58059057a050c4dc8a1904b23c442b68f14811701ac02d834b00ce016415e85f30026002400781f91cbe093c4dd916d09ce04ac04581430c6226e450c817504b20a5a045c5f300b60d2c009806b03f226ec8b684e7025618a40078009034217cc00984e700ce093c02d85b11cbe050400485e903fe101c091831b031213fc09c833b061e053c341808a80d7016c1a58067028201642f980130ba21314260806b0182093c046844b00ae092c091812a80af002403c8059057a004c0078143012e18ec506805711690236033805b098a0024260807909860d2c0a08059057a07fc2dd80a5011a025c75e8e8305363b3a060c05b098617bc31b406b80b6130c2f78e5f0c6d019e02d814100b20af42f98013001217a40ff832b00ce030c1a580c11432131426084bf141a0fac50880c70356248c0358071124a2c1c09f84e71c2e2852035c059057a050419580c300b60d2c50c8067018213142618a1d098217a400484bf07d628440638013001e18c42ce81ab1246161445a82810e5207d425485f300d626741b18b07038e)) (q (ReplayFast.packedGroup 6 0x31c79b418f880e195416b83c502ae0234317869d0aa61a9417186c300ce3cf40638f508313195416b83c502ae0234317869d080e154c35282e30d86019c0c4904f00b2195416b847900e2134c2b6916f007649440638ff08313195416b83c502ae0234317869d080e154c35282e30d86019c0388059022e2ecc160881b08f205dc0c482bd200a0a847d1803b216e073405687d305322bf20c4c0c7212105de2b68681065e203c8b987391611018e0bb8ba100c505de0c4817700c600cc0c7886905ee091a0c7c2d708f2101c2058c4f0bfa1174885417781a2018c11482d708f205da0c5c119080e398c2e78555065106260688063196217f406d9096823f1954100800f009a1392068c08b1e2e062c0c4865500e20f1408f874310c640b481f902f00ce40ec81c86f301a2041602682d703ae0412068c65509ca03442758f63054e199208fc03b023e0bdc7ec418b8312062c7958f3100b219540388f09022e0b5c78184791445062e0c4865500e2016421b82d708f2062c01d8fe0831745bc2b690dc8313018c2fe903c830b11e43404183822e034202ec03500b904de08c8136801f194c00740d9898a0362089c607022505960b282868303045426f40fd850a03f205cc4c5017105f641a868080c7018c81b82d708f2422c0bbc6811c4a203c128917302ed018e0be82bd0232016420382d700c611e488391091b6e15b419880d50d161a4c65b417d9e6a05d67f79109066208aa0b8c48f189901760c1805c82d715a41958ce3106e30f462c416796860a7427587d30aee0fba0aec60102b9058e03f801680570f0c0154161809a0c1a057c6150e2602bc4644149807a052209bc3c90402330409b86d482bb181481240cd8c2a0f0c10080a319f626ec066415b84b227220acc45718a9054e2b48b9c829f21c427583ef08ae2d720a4c32b2335051e0428200828b3da401290508287181c8974141805e07ec0b5413f839e414209ed05102be3f1a09dc2af1ce2007476a41398c0e223471441339dc200847b4412b878e222c04d4125809a0282091c4d90f0e06c204cc32b0131048601680c082271814619410da2ca10f2015c02b002d041e0e1822e820b0c8c317808c8207105c176885905ae05fc2d98d9281e71854389917c81a701fc06940f1881e12da06ec0331885036e19680d785be355c8ce40d58eba10f2069c02d002d028e1e185f90145034632a82c4819f209c8db40c7886e0162042c40702fa1b541728b028013002404240c3801224aa060c009137d02ae004813a814b00248bf40a380121e82050c0091085026e004915a812f00242404095801246c2049c0090fb5005e0048016811b00242fb408b82ae0c1a044c3c302260b5a03ec00918d501c63e38119129901be00486550792046417680b707561a942fb85ad0dbe15fa001c0030b9901ae0048029051a06343ad8d19071201dc48782f1019e05241da809522d5019e17087ef03ae24fc16b40638ca204644a68b7080b319544a8405783ee1b345c240558012078a009c00900560f0c2ba801323ca0b6c2224013884a0b72007c7130daa153c19140098286015c02c82bd0be6004c007805500c6019c38d871d00d604cc0fb8009143a18a4074812501a1002602c82bd00aa17cc03180670e36015c035813303ee24cc50a853713e226e41b98689017a05040098009001e17bc31f82750c7212741a58a1909ce04ac168820312ee01bc45a80d7052218c42ce81dd011a1e6c049831701e2287c32389d280df016415e806313e2050402b806b0bde18fc31c849d0be60154033871b026607dc49980130696139c09582d114321ca450a868903ea12f40828a1680d70154033871d0e36016415e806313e2015c0a085f30026003c2f786330c56098450e872901a2024c0e9833f00d6049403780d503ee22d40fa80711a0625dc17e8733059601f43088a0d098e114416384e9025501f60a08059057a018c4f8805704c20154033871d0e3617cc068809303a60cfc3158a1d0e5201ac03780d5116a07d468189772356086c42f407180b20af402b806b01aa22d402a80670e3617cc031871d01a2004c09281f700de18cc5098a170b3e18ac50e84af017a205c1298103055501ae02c82bd00ce18cc5098a170b3e015438d85f300c61c7406889f100ae02f40098009001e18c41ba816303ba1e7440b8103141a154c26781f680cf018c35a805480c7016415e806300ce287a031c05500b20af434d80631441019e035805500b20af42f986a70d3a019c3198629137209d450e406780aa17cc353869d0e3a01ac02b8059057a07fc007807100ce0bbc07483110c5625dc13f8a1c80e3016415e8a1300aa17cc353869d0e36285c29e806b0d12015c05e8013001e0554172807d141a01c40378179099e15540fb407184da07fc4dc8271044e25da037c05700b20af431580d5143a0a0445a406b80aa1a2402c82bd00260024007806b14421a6c50b8a1f00de063c35c863b05ca01c4319862b1426287425785dd0c1e09bc4bb4071861a07cc35c81550e4e14f402a871d0e361a2402b80bd00b20af44dc813303ee01c450981070b3e074c19f807d141a1e9c2a6857d04b6285450c812b09aa14cc12b8783107501f62cf83f302061d3429a407183e61ae40aa872700aa1a2402b8059057a127431480d70696) (ReplayFast.packedGroup 6 0x38c41608209009e410c83085670175013e01081db1c620b0410482bd03b616042b58e310582099c010800d0662062c08a821b02d607d47e1904d2466098c102804f06f63a820c5c33103b615ac71882c1004248bc0ff818b043d0826006904f02d641e20edc021005b099c718849d0c2e37fc6f081da80431df40fc877d00ca38c4160852b004241b410a9060804301942958e3105820af42c080210412088c8fa8331005a0812111c1ff044627343e9422386620aa410fc1f52099082682790790412212c8fa84f0805b01fc0168a1b002d0846827922520f10816198821b042a08148f0821108f220dc63285271f85084665783fb0421086e830904519aa3f220fac525106621840fa8210842b02ec82142119096412a0ffc1ff20c1080e2ff90d683f3370c83141e983d2411a0d3c32d034d070e8ca9078833300a40e191c5044630240cc854d11f100863be802120c60194010906d20c2410c7188567058202ee19682a90fa61f3c8b2843b0152419a010c021017504368b288808043080c03282bd04c6160429582671c6247d41608209066207e450d810d0032005c03f82050042390a102cedd040a3b62086cd4f021a3f0a104d04f20f23f54102c5271095080e10180bb80ca16042958f6d210638c416080bb21060cc415e904714360aa404d87d30fc23b9205dc3311eda3aa405d803900fe169c772420380ca38c4160820283f341e47b58fc9066207e40218ea70b4e0dec771420383fe1e540c5c16b00fe20dc42583fd0a4a062a0ffd04520f241dc2928e02821b159c15480db19ae1f4c1fe810c83f703fc0138076817702ec754803901b6411a0fcc527056103962ff908a8177006400b83c3017501961668083093a099c0f680e500ca08320fac0a91049002624b808305ee002416c40ef8032030407741f3a0d608fc83341f183ba015409941ef823206fc2ae41eb806e010474741e9809241ba0f3cee3048241ca0f2cee10baa0bca0f1c0371885025604a804d07da474489a89d883c33d8c27b902e83bb3da400e8ea4835306a4759406b80d63a3a0eac1f11ec507061e481190381071e83c9091107a3bba0ddc2d50375041e1769189088e041c0bd41c581fe3a9a0b2c12922ed04461978ac880d30bb48c480690221058e00c816302c907060418016837f105c1d5895b03a101a6034817a822319540888cc0825f018c09741b98f6a049c8b991ae83570cac2b49194835300747bb41a7a42e006c8cb41a58072010c747419f9dc2026c752418b9eea425c776818b0ad6169a0c5c331212d06062ad85a682fb00bc060417990b2101c17688fc82ef00cc5ca8b8318ae218c49a40678ace0372024c001030e05dc2198001078a01244408c3b009a1df4100878b02063c8429592771f95012600080571d52019c0008ea9003200747b68c3b03ae040c02c8cdf24f6012465d417780ae00047549055003e019e8b8832b00661d0c033415d8c161892062cc6f236e031441287b3246104161608180819707548804057982e49ec02b40c780463b6a055c56d06624782045c1170155018e0318f62811301c464f40018efa0002033c0f90fa61b8a02cc1c323450006044888d00b2000403390768113223400091a480b30004446805921c6022c04490fe8117223406390fc811322347db405980022234045805901963d1a02cc88d0002022402c40cb911a00047a1408b911a00040458fc90002223408c810481172234000808b2066032c14d907881970004446808b20660c1c0268059040a41da045c88d0076022c83c832f02ba1d0c1f387d320ee0a7c32a82c101950576446905309a600941fa810580b2469a068d21b20a5022679d84371e8901ae00e8f5280c70a9c81d40018116018c000806700b20b5c23c81170caa01ac820817720bd01ae0128cc302ee3dda033c655078a019c08280588003057404482f70002018c068806b1e360094780408982ba10cc044818b02b90006031815d02fa0bdc068819f00d60004661904080030964000832b0f020b0418581cb0ff903be3f880ef16223b5a035c119078a01aa068c15d0232101c16b847901a205e414685d3041a094471286db209d067e17b8119078a0f34035c28d1a32216c7cc806a82fb0574219808900c605f40c4819f0343410400f8ea0833f067c102905c833f007c1028eb082fb018c0ae81310542410416b80d108f20c2c82f82c102f9065e8b2928482bb05745d1418f9d6a006c778415d82ba3f4c2fe8fcc83133384817415d80e206240ae823d031e40f417b81b904a206462b682ce831f0b540ba4157865e055a0aec15d03134044826415d82ba062416a905c82a307040a84189a0be05d619682a90fa61e2c2b68ac882bb0734195815d212e423c2b689c082bb0b5462c85fd0ada422a0abc56d18b1022693d808880c7022c03140718c0a3cba031c15700c6057432a8071081105760ab80630866057420382d724f6102c23c81750113046417b81d7065202240cf8209034905d63028601229e44a422e8c4e82af062432a83c502ae02340ba82c1107105d60318155031e2d6c3008174831f018c020860105be422a0c4c0631e5e181403140e783a6097c07340d18b660b9c0f44063811603441e280630caa0b5c0ab840708f2023431786a50d3a0b8c2a986c300ce06240c781771e66))) (q (q (ReplayFast.packedGroup 6 0x16400d8119037e02fe01c800280b3006c001808b003204ec08b850b029601642aa82e8803703c401080d10036021c00181210b020af4295832b01aa11f45ba85bd195e203c06c878922e6460456781b1053e0a7426c80bf0252163c17d81c3043a20ba06ac0d10242000c06a81551d4e007490f8603020e41da06ac0210242000c092847d169e3f546c7886d0ace0cb43b1843d01aa0954407881322e61d2414f829d046e0d240d14125800641e47e4832d12390486010801b08da185c6fd81d9093215f2081d0771f9206740dd40d181e2006c0108103000600fc0a980da802f034400b40218036008400183f1019b033401c40218c2a008207dc2510ec5006e061800301f6006c8ed40fb9ba6000a078cdc30005036e06d907881bb049402a40138a4e46fa007c7132492003c009404b9936115c02540c58a4e21b2061c003011703b4440406588fa03c201dc47d0d01000e04580dd2086000c8368f1d00764194032811d01863f1c1fc81208187419405b90610186156c2b59063022e17f483580550caa3b84311802320a101967b4806520c215b405d82c11662094491881b901f502de0c88d5702e901960a2813300ca07c201dc0dd1e3a410c001906d1b7e036c01d90651f8e05047b480b703de418c2b5813f20c2212c05d80c5058213bc2798b3104a21d8c145859f08f60ddc34b8218827f022c01380dd0182040c09f414181ba3c74001904320da022c06d803b1f8e419408a8121831a03242ae40b79e3a00ec7e390651ed207bc831856b03c9022e06e9043000641b41968ea518e2036c00f801b003a07748288ee1016e418c045811719a20204834906120ce15b405d8c7f058221fc3a48758816f0374821800320da0cb478e84d30ad6040c83080bb016e0b047e383f9166205fc12881cb048648c2081c06502f903760818001208e000c827888d208a159c78c80571d42160415e8331080e49f406e878d0e9206840d98c45083202fc1288acf1f660832081c001111a07a4107888d00060af4090832f0002160429581e90282040c91291a68283206c60a81cd2031048600080032106223410840e78062142c31185e507dd0326176817a816f000c2c082bd016d030e440878b022102de0aa8175039a0b040648c14811f0154032c61701a10086068817c8007000c78c80212086223402b8ea10066412c02b8ea12082412420981a119564112010c0032086223401081d700fa33ea001c06500063c74830808f0c9e030c83181610c2a01f4183905120ca419c0f9845d016e3f1c01d83d502da3a9400c81450046143407382b302a23b82061d06100fa030c83340e78332099407340c3a0a204348b1408f80ca023c83183070bf601940019061019a07ca047c065000641a4830906703e6350c06690508007019478e806500060f1c30c804d1b7a1902001c065011e41940618de5035a015483190511d4a04c400184f702423da2061d06501864144770802320ce1754232920911021ebc3fa847f02ba0f5a047c61920d205046f2808100aa418c752803302ae4144098808e82af05f40a040038066000a0a0d065065617543bf85fd05821cac835406580020194446821680cb000444681e900ca223402b9225028200cc82981310bc105067518ea71d5a04c411f845d1d6211640bc803b1d1d035e82b80231dcd01960008065111a07a2032c88d244a41c403291a881a301340068dfb08da0504229406599be18541e281d71b7a1b346d1406185da346202ed169009203cc0248263000a099c42791f504260194030800d022e3b4c19580eb02ae42447bb805d1faa0dec0218eef0526485a02ec1a501a206a406d873702b23acc3ab805c81a33f5403580d680c338c4160800500c20f2404d832b053e1f3c2ff87b3210a485c7734061809247d400283c9034a01840b185ff01b6422a030c04923ea069442782131c620b040168005012603440c1813b00c2056606d8f7680c31d1c40987370eae1cfc3ba80db1d66071c03083f318a103467ea8fcf1d1e069c76c40659c620b048fa802d04ce098c00284d320f23f24196829f0fa61f3c3d98065001a0fd4769920914fe07140f34065805a47d47e480050792019482988511d4e026c0688c8a80cb00b404981e7046d012600280390002190201cc6030bfe4222016c02d00c900163be80048053446c02490e4804300e482240058052418c0028029009a008400a8201040500a6002804d002a008410080290546005402682010f2900a600280291c620b04016800d02d64182014c04d004200541008e31058200b40068028809f4594414802b809a001c5cc856902b100160fc800500ca00840158267009d024630a8cf4809f185467a8039a09608fc826402b87be43ba002c00500ca4184015802103e64182015c56920ce0cac8f08ee1012604f482881d108ba072c363402982d62bea002ce31058201940108005002205ac91f400584ce185444287131c620b04002801700fe0cac14f87d30f1645943bf81e70ad2212c21d81b10a4a024477640059c620b0400c8005007200a4015816b20a6317c7b540399c620b04195829f0fa60064002874302d600e4753402183b6013c0109083208e41bc0abce3105820aa40ab87d3039645940c28052809f1df4027418ba48a10ea0b3c04d000e059a027c1db0042) (ReplayFast.packedGroup 6 0x141e183c7013e028401c81ab205902861e48005078e42fc84e815f06561e0408283da813f42ac85481ab2131023e1e28011078e0e3405c80df0b660ef42ed84a680eb0f141e38075021603fc04784a680eb009c1e38011078a0f2400283c3011e027c6738074813f249425384bf160e02ca047c4a5001d01fe03f89e0811b027c04683c9078a0f1c2c082bd06560edc50d408d8142003c047808d1596154c36a408d811e028405182eb0582003c195878104a2457404680af110e07da051c72b01430f14089408981fe0f24002801503f605ec051808905e102661e48005031a02840fd405b8be2179c04c805a814b0f241e18516814700540c9831102f5028668c8f990519027e1e2833c813317c42f3868306c219f204bc5f1012e022c3504097863e0c840fd4095801e17c400880ff06f6038404480918d721a92047c3c907860f1420f8607027a418a046c0ff002208841bd408b86260c440fd408980220e1c1c480e0805b00b40014085a14217fc84d407f80c640b2012c2a7004a2e0a027d175009e1f4a035c88d0821019685985ff2195008e07f802700fe15b41988064803f003c00f8023033d019605881b5036210bc3c4823b101e062a030c0091f923d4c7ea80651d1d011608b804d000e01ac08c800d013a12740f684dd0ae211a40304041808a010400c405d8c2a028c02e40838c02181c80440818c2e127409540718ad61e2c4148165036101b689a820b005d018603082d880d7462c281846d00da1eec18181010629012e379804a80d3181c1264037806e019600e8b53019e204c2758ce900c901861f783ed084a28c2025c04b00c1019e3fa91650046117c4788c48801300241e1800f006201c40b881af040101962b3843a80c30cb490b4009801200c6300860720c90026007913500c20f0c0188083014a0022030c05502d21ec493e86010e921f548248c45040e0aa2014c001005100262438008805f00bc04a405d8792047a02cc0010379015600081e880930464034403d818e40ba01cc005206900ce02e800280430124001401b800204d2002c0050005003e007800316c9003e010800f0006061a007c01b0006003c01c803d006607841e6902f20622234819903910ea1712019d03100660bdc0ea4033a0623d8c30a8097207613e48168057054e3a7c0198b83058205dc395903c807b000c007801b206200e44469033207e159c7b18055205e473441580570079015681f888d20660bdc74f81d500cd00f674f81d5175d00e601e801b0006003c8188055007e40c401c902f00ae062474f80330e8e1fdc81c8a7b206d00e61e285f9040200e202ac00f0006006c818803f001e006c00190312076015481784f500ae06240a68e9e80ab003c001801b206200f41e28031205a40dc195856900b23f040e685fd0d8e2f542de903d08ae13ac23c8055040101661e28147011100f60078003003640c401e803f207e36b42b38059205a015c19681891d3e00cc5ca873f1a8a46743a382df0fa621f48c08813053a1b448db83bf087501662b386590bf21f0c289902d08ae0cb421d809f101e45cc39c867705521b4c34b8ff6807b003c001801b206200f401fc88d206500f60078003207e159c81d801b206240b4196821d101e21da007c01b1c5222343d88057007e003c03e803d0342096443a81aa807b00f43a38813029241048b1904a807f006c7148071007e0f1410080850c023f3404c904880ab491c1f4403f80361804832800f801e00fa025c7350c4d003e3008433083e003c43a815a807f1804838888d0c02006c832403b879219442fc808c807340f411f90388043000400191ef0037000c71b40199f96005e0008fc6801f422c2b390708007000c0079168802704640df400f801e1594001400f801e000c009803b247d004e001801301c9003e0018617002e003c06180390caa05bc00c80c10bfe035a00bc013002e012c0618131004a000c00d84752456015200dc00f0096030c09880230032073c07780c102be3b640c68ee701921f72009c0130006008400186150026195c0b78de48027006c009800f000601646c38025007e41ec7b7815f0c063f340309088807f17fc001401b8026000c007801b1b0e370c01f85ff20e2019475540599b86054c91f404b8006003c6c340138026003c001808b0bfe00e406e80d6803704c46c34013801e000c2ff803920ae41ec0e7815f020e3f32007c00f0026006c00180e50bfe00e4838806f016e3f3200dc013001e005e00180170bfe00e4838907b2116105c23e80fa802f17fc838907b1f9a422c23e80c48027000c0098017023206fc01c4017801e000c0098017011e00fc02588810bfe00e408b850b0f163f34845865509ce156c0884013800602fc007801b011e00fc00980610095004e2ff8cb31f9a422c009907a809717fc4408ee7177a3dba010c039026e0244128923f08fa17fc14a8fcc801f000c1f880cd002e000c01c807d001e028200bc0170042006c001804b023206fc57d8603212e00ee086803a8097012c01080170036000c195805908fa01ac0c1803880d706a43e0806a80b33a9c081801d03063daa025c021002e0164017801b000603b490687d3102603445ce8b7b009600ec2ad8457212a039c04040d1807e036a040cc111eed005e1e1861700b200bc040801680b3)) (q (ReplayFast.packedGroup 6 0x260498007800e00a400481cf003a008c008803700ae40cc75b927d006a06243a3400780720074014903d00460134003800d0ba2016420c89051899003600e8029008a013401182f7003600440068e9f001e40e489a80151db600bc0cd84eb025e3d8a00ac011006a0074014801b009a005401f40458046013417b801d0052006c0088015001a3a7c0079039006a05c40368edb007f069c100903e807317f4014800909a6001481b4037911a008e01480230012134c002903080530024269801102aa01d400481cf056d008e00e8e368037107c00d800909a60014850401b8012006c0e79040803717fc300801b003a00fc84d401b8012134c002801a803b002426980048037180484d80110c02015c75a80350012013400a85fd214a49ec66f8201214e17ac0c7801d03363de2004c01b083e00a4008801b0012045c0008f690046051455c40298c0e006e004801b0066002400d8029022e449a014c0290022002400d8043009a00dc74f8039060e40fa01cc00f0022055419780392066020404e81811db500e6197800f0ada169c02740378052002401b801b004e40ec153801d1872004201bc029001240bc01b801b081e00740088043001a003c76d81b7065603e402f80ad04a203ac11840378036103c00e80110086045c0aa8007001a003c07c8c5d00be094411d80eb19da0e8c76940298012006c0198046803700048218001009a014c0078307005a38c48369061058200662b680ba801300e400c80290012006c0a1400980124152014cb6f0021008e08e8001004e008c30382b880470474000811300520004007804500ba181c830813320da008c0ee40299012004200cc0050195004601b8011003204640a18029003204640088065006f223402a8011802200ae3be800e8023004430381cf005200ac8168f83001e40bc195892d013a3b6c81c855b243246b48c3402b8022181c01490330032073c08a804d000e40b47c1800f205e0cac2b4816700c601f481f80370056053c0db80a7009f008c76d4037806e049c0968122806f0a740b387d300e241e2008c1cf20a201ac03080290022006408a806920c2003c195804d002a001c027906b040241b4833803701563a940118ee080d700a48184061805204e4818402980320464002401980e601840358e5500323fec00d900680333954030806b00323fe4000802900ae00142b48a0b1d2a078c7e040199caa073c00c407380c23f9c0e78c6100e5018603c806109a63f04019801880f3018403bc4d30c0e0062030c07900ee013400a82010c0e018203ccfd30c0a01de0028fc080eb002408d406180d601340038fc70032015c0f5806080d701d4016806a80eb223404140739fda00047f4402b866206c43358789104a203c015405b8072014e000903080a300cc82140478002021201dd0370bfe40c2013c6510bf214241708c83004e14242fc865119060b842ad803b0d8a334408783050afe16bc0288053008e40ca029d26b065633243da823904a203a40074051807614242fc865119060b8422b855b00a24a14664880e80a300ec66885090bf21944641841f05c21b142bf85af021e40b4023c053000500ee01d807d000200cc836403b807601f400083ff217900ee0008030804f110c01d4011883e426a005c09b079200142f885ed0016014402380bd002218f45c786348023009c084810b0bda002c0088ad2804f17b400580110c7201441e48005078617c41e2802700e6133402d80770b86072418886a080e717b400580110c720f24002802723ba01e4629405b8bda002c008863907860f1426692128023014438d871d008e02f41e480050022009c1358285050601cc084807b016a15540fe404780a2002c04683c9000a00441e38047001e03fc8ae80e300b61c4c03a89ab1e5a232a02dc05b00164574130801101fe038c1e4800500fe022c0b9822703f501fe02885f10d4901d61e383c9078a1c4c31582bd13563cb450d8a71060217fc202405b80164574134801101fe038c02883c9000a17c404b82ef01210146005808d079200141e28087008e003c05e80ff22ba01441ed82f5051e29444ff88c7096203dc3b0888f0b82016c536862b14ca10142ff909b05aa42ea02dc5a506ee1e3c301848480a3002c007915d04d2098400880ff01c617b404481df032a064c0e9827b00a228f431a4051801e002c8ae80890326065400880ff01c602643d281df011a0f2400280150cf2016c13c81f704d209840e9870104f60f241e185f10bce0f1c263857b0a2e0f4c02880fd0d0901ce1e48005004e0e3c13581091015002e007808f0016027c0ca807280b70f241e180a500b6342c15d807e8017023c03a808d079200140058491012a0f1c1e487130b020af47968a1b065640b204ac01101fe03841e185f1078a1a9434e81730b861ba2005c08f078e01d404683c9000a0f0c1e285ed137602542e88de10b5616c4443828d0c6e145c2f8869d0792179c2f683c70646002c3728685057a3cb47d48896812b00541e28011078e009c2538329098a12fc0598bad031a2c1a047c075012a01d404683c9000a0f14043804705ea0a3c4e3800f017a03fc047409f910e00540448328811f0f241e2828f118e27fc13980f506e61d9c3b0407980f60c7403c407588f20f24002802704a2023c03a808d0792) (q (ReplayFast.packedGroup 3 0xc01090510caa001c3e98da88037000401390690096419a00cc00120d9005e00090608027000471b9031000238dc7144011802e00cc03b9238801f01bc0e08012801b003c0068e3104ce00cc01082c1003e00048219061003241b2006c4d30ca2009c0068011003a40cc02d8fc1004640e2008c4d3001a0f2432880010082181c830801b0022419a011c043002100360139041205e414c7e2832b05a200341288235004e0cac82c801f20be0a7c2b687d30f9e02a40cb401f860e02bc3898da3048a42b40fb401d8312002c01e4007800e019a00dc007003d005600380d28023001c0b6400b800e002a006c781083d) (ReplayFast.packedGroup 2 0x2001401580310075000600980010042001c0018050800f01240074003802600cc0038013002200041e480031dc20024005801520a23a947b480351c6200b4160800d004a41a2003c0070026000c0798020800f004c01680170032004c00d832d0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34009 : (runProg 6 (evenMask 217) (s34009,get4 s34009 0) p34009).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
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
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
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
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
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
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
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
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 51] [63] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 58] [63] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 53] [63] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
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
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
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
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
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
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h9 h13 h18 h21 h50 h51 h57 h67 h77 h82 h85 h89 h107 h110 h116 h118 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u21 (R u13 (R u1 Z211 1) 13) 21)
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
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s34009 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3651,Z7359,(R u1 Z3 1)⟩,⟨Z936,Z4494,Z936,Z936⟩,⟨(R Z1787 u33 33),(R Z5252 u107 107),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u51 (R u49 Z2579 49) 51),(R Z6530 u89 89),(R u51 (R u49 Z2579 49) 51),(R u51 (R u49 Z2579 49) 51)⟩⟩,⟨⟨(R u65 Z227 65),Z3873,(R (R Z7550 u18 18) u82 82),(R u65 Z227 65)⟩,⟨(R u32 Z1221 32),Z4732,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1999,Z5583,Z1999,Z1999⟩,⟨Z2995,Z6735,Z2995,Z2995⟩⟩,⟨⟨Z383,Z4096,(R (R Z7712 u89 89) u116 116),Z383⟩,⟨(R u32 Z1420 32),Z4928,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2162,(R Z5930 u116 116),Z2162,Z2162⟩,⟨Z3191,(R (R Z7039 u18 18) u82 82),Z3191,Z3191⟩⟩,⟨⟨Z565,Z4280,Z565,Z565⟩,⟨(R u96 Z1600 96),Z5095,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R (R Z2346 u77 77) u110 110),(R Z6212 u116 116),(R (R Z2346 u77 77) u110 110),(R (R Z2346 u77 77) u110 110)⟩,⟨Z3437,Z7220,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3697,(R (R Z7383 u116 116) u118 118),(R u1 Z40 1)⟩,⟨Z1021,Z4550,Z1021,Z1021⟩,⟨Z1853,Z5270,Z1853,Z1853⟩,⟨Z2754,Z6574,Z2754,Z2754⟩⟩,⟨⟨Z286,Z3978,(R (R Z7582 u89 89) u116 116),Z286⟩,⟨Z1307,Z4760,Z1307,Z1307⟩,⟨Z2021,Z5706,Z2021,Z2021⟩,⟨(R (R Z3049 u107 107) u115 115),(R (R (R Z6795 u18 18) u82 82) u89 89),(R (R Z3049 u107 107) u115 115),(R (R Z3049 u107 107) u115 115)⟩⟩,⟨⟨Z471,Z4142,Z7751,Z471⟩,⟨(R u96 Z1458 96),Z4956,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2198,(R Z6008 u116 116),Z2198,Z2198⟩,⟨Z3264,(R (R Z7088 u18 18) u82 82),Z3264,Z3264⟩⟩,⟨⟨Z614,Z4332,Z614,Z614⟩,⟨(R u32 Z1642 32),Z5144,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2407 48),(R Z6272 u116 116),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3467,Z7255,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3758,(R (R (R Z7512 u18 18) u82 82) u89 89),(R u1 Z102 1)⟩,⟨(R u21 Z1105 21),Z4596,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1901,Z5342,Z1901,Z1901⟩,⟨Z2852,Z6624,Z2852,Z2852⟩⟩,⟨⟨Z309,Z4022,(R Z7606 u116 116),Z309⟩,⟨Z1360,Z4803,Z1360,Z1360⟩,⟨(R u112 Z2061 112),Z5748,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z3103 u116 116),Z6817,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z499,Z4198,(R Z7811 u118 118),Z499⟩,⟨(R u32 Z1520 32),Z5003,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2253 48),Z6076,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3324,Z7145,Z3324,Z3324⟩⟩,⟨⟨Z714,Z4390,Z714,Z714⟩,⟨(R u96 Z1658 96),Z5193,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2463 48),(R (R Z6366 u18 18) u82 82),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3533,(R (R Z7307 u18 18) u82 82),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z165,Z3842,(R (R Z7531 u18 18) u82 82),Z165⟩,⟨(R u119 Z1184 119),(R Z4674 u107 107),(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z1934,(R Z5437 u107 107),Z1934,Z1934⟩,⟨Z2965,(R Z6670 u116 116),Z2965,Z2965⟩⟩,⟨⟨(R Z347 u67 67),Z4062,(R Z7688 u89 89),(R Z347 u67 67)⟩,⟨Z1394,Z4907,Z1394,Z1394⟩,⟨(R Z2130 u107 107),Z5849,(R Z2130 u107 107),(R Z2130 u107 107)⟩,⟨Z3147,(R (R Z6950 u18 18) u82 82),Z3147,Z3147⟩⟩,⟨⟨Z530,Z4236,Z530,Z530⟩,⟨(R u96 Z1558 96),Z5064,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u13 Z2308 13),Z6142,(R u13 Z2308 13),(R u13 Z2308 13)⟩,⟨Z3392,Z7186,Z3392,Z3392⟩⟩,⟨⟨Z769,Z4444,Z769,Z769⟩,⟨Z1752,Z5215,Z1752,Z1752⟩,⟨(R u112 (R Z2487 u110 110) 112),Z6420,(R u112 (R Z2487 u110 110) 112),(R u112 (R Z2487 u110 110) 112)⟩,⟨Z3613,(R Z7327 u118 118),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3661,(R Z7364 u116 116),(R u65 Z22 65)⟩,⟨(R Z957 u17 17),Z4510,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R (R (R Z1817 u67 67) u107 107) u115 115),Z5257,(R (R (R Z1817 u67 67) u107 107) u115 115),(R (R (R Z1817 u67 67) u107 107) u115 115)⟩,⟨(R u51 Z2633 51),Z6536,(R u51 Z2633 51),(R u51 Z2633 51)⟩⟩,⟨⟨Z261,Z3877,(R (R (R Z7555 u18 18) u82 82) u116 116),Z261⟩,⟨(R u96 Z1236 96),Z4736,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u119 Z2006 119),Z5603,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨Z2999,Z6757,Z2999,Z2999⟩⟩,⟨⟨Z391,Z4106,(R (R Z7722 u89 89) u116 116),Z391⟩,⟨(R u32 Z1430 32),Z4932,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2170,Z5962,Z2170,Z2170⟩,⟨(R Z3232 u55 55),Z7055,(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩,⟨⟨Z590,(R Z4290 u107 107),Z590,Z590⟩,⟨(R u96 Z1604 96),Z5116,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2352 48),Z6226,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3446,Z7225,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3704,Z7395,(R u65 Z63 65)⟩,⟨(R (R Z1038 u82 82) u116 116),Z4562,(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨Z1866,Z5275,Z1866,Z1866⟩,⟨(R u119 Z2821 119),(R Z6583 u118 118),(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z290,Z3986,Z7589,Z290⟩,⟨(R Z1328 u18 18),Z4765,(R Z1328 u18 18),(R Z1328 u18 18)⟩,⟨Z2030,Z5714,Z2030,Z2030⟩,⟨Z3054,(R (R Z6799 u18 18) u82 82),Z3054,Z3054⟩⟩,⟨⟨Z477,Z4154,(R Z7757 u116 116),Z477⟩,⟨(R u13 Z1482 13),(R Z4960 u107 107),(R u13 Z1482 13),(R u13 Z1482 13)⟩,⟨Z2205,Z6034,Z2205,Z2205⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7093 u18 18) u82 82),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u13 Z622 13),(R Z4346 u107 107),(R u13 Z622 13),(R u13 Z622 13)⟩,⟨(R u96 Z1646 96),Z5148,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2411 48),Z6288,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3510,(R Z7260 u118 118),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z146,Z3762,(R (R (R (R Z7516 u18 18) u82 82) u89 89) u116 116),Z146⟩,⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z4606,(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨Z1911,Z5368,Z1911,Z1911⟩,⟨(R u119 Z2876 119),(R Z6634 u118 118),(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨(R Z321 u5 5),Z4030,Z7611,(R Z321 u5 5)⟩,⟨Z1368,Z4812,Z1368,Z1368⟩,⟨(R u112 Z2070 112),Z5752,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3109,(R Z6837 u89 89),Z3109,Z3109⟩⟩,⟨⟨Z506,Z4206,Z7830,Z506⟩,⟨(R u32 Z1530 32),Z5014,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2260 48),Z6090,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3328,Z7151,Z3328,Z3328⟩⟩,⟨⟨(R Z723 u110 110),Z4402,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5198,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2467 48),(R (R Z6374 u18 18) u82 82),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3543,(R (R Z7312 u18 18) u82 82),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z181,Z3859,(R (R Z7536 u18 18) u82 82),Z181⟩,⟨(R u119 Z1194 119),(R Z4686 u107 107),(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z1951,Z5459,Z1951,Z1951⟩,⟨Z2978,Z6702,Z2978,Z2978⟩⟩,⟨⟨(R Z352 u67 67),Z4070,(R (R Z7692 u89 89) u118 118),(R Z352 u67 67)⟩,⟨Z1404,Z4912,Z1404,Z1404⟩,⟨(R Z2135 u107 107),(R Z5862 u107 107),(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨Z3154,(R (R (R Z6954 u18 18) u82 82) u118 118),Z3154,Z3154⟩⟩,⟨⟨(R Z534 u9 9),Z4250,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨Z1572,Z5068,Z1572,Z1572⟩,⟨(R u13 Z2313 13),Z6166,(R u13 Z2313 13),(R u13 Z2313 13)⟩,⟨Z3397,(R (R Z7206 u18 18) u82 82),Z3397,Z3397⟩⟩,⟨⟨(R Z774 u77 77),Z4458,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1760,Z5225,Z1760,Z1760⟩,⟨(R u113 Z2510 113),(R Z6427 u116 116),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3617,(R Z7344 u89 89),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3668,(R Z7371 u116 116),(R u65 Z30 65)⟩,⟨(R (R Z988 u67 67) u115 115),Z4518,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨Z1828,Z5261,Z1828,Z1828⟩,⟨Z2647,(R Z6548 u116 116),Z2647,Z2647⟩⟩,⟨⟨Z267,Z3881,(R (R (R Z7560 u18 18) u82 82) u118 118),Z267⟩,⟨(R u96 Z1244 96),Z4746,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u119 Z2013 119),Z5658,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨Z3009,Z6766,Z3009,Z3009⟩⟩,⟨⟨Z404,Z4118,(R Z7732 u89 89),Z404⟩,⟨(R u96 Z1444 96),Z4936,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2177,(R (R Z5973 u18 18) u82 82),Z2177,Z2177⟩,⟨(R Z3236 u55 55),Z7060,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z595,Z4306,Z595,Z595⟩,⟨(R u96 Z1608 96),Z5127,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2362 48),(R (R Z6238 u18 18) u82 82),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3452,(R (R Z7242 u89 89) u116 116),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3715,(R (R Z7492 u18 18) u82 82),(R u65 Z70 65)⟩,⟨(R u21 Z1044 21),Z4570,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R Z1870 u116 116),Z5293,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u119 Z2828 119),Z6596,(R u119 Z2828 119),(R u119 Z2828 119)⟩⟩,⟨⟨Z294,Z3998,Z7595,Z294⟩,⟨Z1349,Z4773,Z1349,Z1349⟩,⟨(R u48 Z2039 48),Z5731,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3078,(R (R Z6804 u18 18) u82 82),Z3078,Z3078⟩⟩,⟨⟨Z486,(R Z4166 u107 107),Z7780,Z486⟩,⟨(R u21 (R u13 Z1486 13) 21),Z4968,(R u21 (R u13 Z1486 13) 21),(R u21 (R u13 Z1486 13) 21)⟩,⟨Z2211,(R (R Z6046 u18 18) u82 82),Z2211,Z2211⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7106,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u13 (R (R Z643 u5 5) u9 9) 13),Z4362,(R u13 (R (R Z643 u5 5) u9 9) 13),(R u13 (R (R Z643 u5 5) u9 9) 13)⟩,⟨(R u96 Z1650 96),Z5173,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2435 112),(R (R Z6351 u18 18) u82 82),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3519,(R Z7267 u118 118),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z154,Z3823,(R (R Z7522 u18 18) u82 82),Z154⟩,⟨Z1148,(R Z4628 u107 107),Z1148,Z1148⟩,⟨Z1920,Z5389,Z1920,Z1920⟩,⟨(R u113 Z2927 113),Z6648,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z329,Z4042,Z7616,Z329⟩,⟨Z1374,Z4859,Z1374,Z1374⟩,⟨(R u112 Z2076 112),Z5801,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z6887 u18 18) u82 82),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z510,Z4216,(R Z7840 u116 116),Z510⟩,⟨(R u32 Z1534 32),Z5053,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2281 112),(R (R Z6113 u18 18) u82 82),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3337,(R Z7166 u118 118),Z3337,Z3337⟩⟩,⟨⟨(R u13 Z737 13),Z4422,(R u13 Z737 13),(R u13 Z737 13)⟩,⟨Z1727,Z5203,Z1727,Z1727⟩,⟨(R u112 Z2474 112),(R (R (R Z6382 u18 18) u82 82) u118 118),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3559,(R (R Z7317 u18 18) u82 82),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z185,Z3863,(R (R (R Z7540 u18 18) u82 82) u116 116),Z185⟩,⟨(R u32 Z1206 32),Z4696,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z1972 u110 110),Z5493,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2985,(R (R Z6717 u18 18) u82 82),Z2985,Z2985⟩⟩,⟨⟨Z360,Z4080,(R Z7698 u89 89),Z360⟩,⟨(R Z1408 u89 89),Z4917,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2141,Z5867,Z2141,Z2141⟩,⟨Z3158,(R Z6960 u89 89),Z3158,Z3158⟩⟩,⟨⟨Z541,Z4264,Z541,Z541⟩,⟨(R u32 Z1576 32),Z5072,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2332,Z6182,Z2332,Z2332⟩,⟨Z3424,(R (R (R Z7210 u18 18) u82 82) u118 118),Z3424,Z3424⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4470,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1765,Z5236,Z1765,Z1765⟩,⟨(R u113 Z2518 113),(R Z6494 u89 89),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3632,(R (R Z7348 u89 89) u118 118),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3677,(R Z7378 u118 118),Z35⟩,⟨(R Z1010 u18 18),Z4534,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨Z1845,Z5265,Z1845,Z1845⟩,⟨(R u113 Z2724 113),Z6558,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z277,Z3885,(R Z7578 u89 89),Z277⟩,⟨(R (R Z1275 u9 9) u17 17),Z4754,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u119 Z2017 119),Z5686,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u51 Z3019 51),Z6771,(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨(R u65 Z447 65),Z4128,Z7740,(R u65 Z447 65)⟩,⟨(R u96 Z1451 96),Z4942,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2185 u110 110),Z5992,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u119 Z3252 119),(R (R (R Z7084 u18 18) u82 82) u89 89),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨Z605,Z4318,Z605,Z605⟩,⟨(R u32 Z1631 32),Z5140,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2402 48),Z6256,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3460,(R Z7247 u89 89),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3722,(R (R (R Z7496 u18 18) u82 82) u118 118),(R u1 Z92 1)⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z4586,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5305,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u119 (R Z2836 u115 115) 119),(R Z6609 u118 118),(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩⟩,⟨⟨Z298,Z4012,Z7602,Z298⟩,⟨(R Z1356 u89 89),Z4779,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u48 Z2047 48),Z5743,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3094,Z6809,Z3094,Z3094⟩⟩,⟨⟨Z492,Z4186,(R Z7785 u116 116),Z492⟩,⟨(R (R Z1516 u77 77) u85 85),Z4986,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R u48 Z2243 48),(R Z6059 u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3320,(R Z7126 u89 89),Z3320,Z3320⟩⟩,⟨⟨(R u13 Z677 13),Z4378,(R u13 Z677 13),(R u13 Z677 13)⟩,⟨(R u96 Z1654 96),Z5186,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2458 48),(R (R Z6361 u18 18) u82 82),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3525,(R Z7280 u116 116),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z160,Z3829,(R (R (R Z7526 u18 18) u82 82) u118 118),Z160⟩,⟨(R u21 Z1160 21),(R Z4650 u107 107),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1927,Z5417,Z1927,Z1927⟩,⟨Z2946,(R Z6664 u116 116),Z2946,Z2946⟩⟩,⟨⟨Z336,Z4054,(R Z7621 u116 116),Z336⟩,⟨Z1379,Z4903,Z1379,Z1379⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5814,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3135,(R (R Z6918 u18 18) u82 82),Z3135,Z3135⟩⟩,⟨⟨Z518,Z4226,Z518,Z518⟩,⟨(R u96 Z1548 96),Z5059,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R Z2292 u107 107),(R Z6126 u89 89),(R Z2292 u107 107),(R Z2292 u107 107)⟩,⟨Z3375,Z7178,Z3375,Z3375⟩⟩,⟨⟨Z741,Z4434,Z741,Z741⟩,⟨(R (R Z1736 u33 33) u50 50),Z5211,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2482 112),(R (R Z6398 u18 18) u82 82),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3566,Z7322,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3869,(R (R Z7545 u18 18) u82 82),(R Z189 u67 67)⟩,⟨(R u32 Z1215 32),Z4718,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1977,Z5507,Z1977,Z1977⟩,⟨Z2990,(R Z6726 u118 118),Z2990,Z2990⟩⟩,⟨⟨Z377,Z4088,(R Z7704 u89 89),Z377⟩,⟨Z1413,Z4924,Z1413,Z1413⟩,⟨Z2146,Z5872,Z2146,Z2146⟩,⟨Z3180,(R Z7004 u118 118),Z3180,Z3180⟩⟩,⟨⟨(R (R Z560 u67 67) u107 107),Z4272,(R (R Z560 u67 67) u107 107),(R (R Z560 u67 67) u107 107)⟩,⟨(R u32 Z1580 32),Z5083,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R Z2342 u110 110),Z6198,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3432,(R Z7216 u89 89),Z3432,Z3432⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4482,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u51 Z1775 51),Z5242,(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u113 Z2556 113),(R Z6505 u89 89),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3644,Z7353,Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z3656,Z7360,(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z941,Z4498,Z941,Z941⟩,⟨(R (R Z1812 u107 107) u115 115),Z5253,(R (R Z1812 u107 107) u115 115),(R (R Z1812 u107 107) u115 115)⟩,⟨(R u51 (R u49 Z2589 49) 51),(R Z6532 u89 89),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩⟩,⟨⟨(R u65 Z233 65),Z3874,(R (R Z7551 u18 18) u82 82),(R u65 Z233 65)⟩,⟨(R u96 Z1229 96),Z4733,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2001 u55 55),Z5597,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨Z2996,(R Z6742 u116 116),Z2996,Z2996⟩⟩,⟨⟨Z385,(R Z4098 u107 107),(R Z7716 u89 89),Z385⟩,⟨(R u32 Z1424 32),Z4929,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2164,(R Z5934 u118 118),Z2164,Z2164⟩,⟨(R (R Z3208 u110 110) u118 118),Z7040,(R (R Z3208 u110 110) u118 118),(R (R Z3208 u110 110) u118 118)⟩⟩,⟨⟨Z567,Z4282,Z567,Z567⟩,⟨(R u96 Z1601 96),Z5101,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2349 48),Z6221,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3439,(R Z7221 u116 116),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3699,(R Z7385 u116 116),(R u1 Z42 1)⟩,⟨Z1023,Z4554,Z1023,Z1023⟩,⟨Z1857,(R Z5271 u107 107),Z1857,Z1857⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z6578 u116 116),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z287,Z3980,(R Z7585 u89 89),Z287⟩,⟨Z1311,Z4761,Z1311,Z1311⟩,⟨(R u119 Z2022 119),Z5707,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R (R Z3050 u107 107) u115 115),(R (R Z6796 u18 18) u82 82),(R (R Z3050 u107 107) u115 115),(R (R Z3050 u107 107) u115 115)⟩⟩,⟨⟨Z472,Z4146,Z7752,Z472⟩,⟨Z1466,Z4957,Z1466,Z1466⟩,⟨Z2202,Z6018,Z2202,Z2202⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R (R Z7089 u18 18) u82 82) u116 116),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z616,Z4334,Z616,Z616⟩,⟨(R u96 Z1643 96),Z5145,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2408 48),(R Z6274 u118 118),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3503,Z7256,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3759,(R (R (R Z7513 u18 18) u82 82) u89 89),(R u1 Z103 1)⟩,⟨(R Z1121 u18 18),(R Z4598 u107 107),(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨Z1905,Z5345,Z1905,Z1905⟩,⟨(R Z2864 u55 55),Z6628,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z310,Z4024,(R Z7607 u118 118),Z310⟩,⟨Z1362,Z4806,Z1362,Z1362⟩,⟨(R u112 Z2064 112),Z5749,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z3104 u116 116),(R Z6829 u89 89),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z500,Z4200,Z7816,Z500⟩,⟨(R u32 Z1521 32),Z5004,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2254 48),(R Z6079 u116 116),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3325,(R Z7146 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R (R Z719 u77 77) u110 110),Z4394,(R (R Z719 u77 77) u110 110),(R (R Z719 u77 77) u110 110)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5195,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2464 48),(R (R Z6368 u18 18) u82 82),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3536,(R (R (R Z7309 u18 18) u82 82) u89 89),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z178,Z3848,(R (R Z7532 u18 18) u82 82),Z178⟩,⟨Z1191,(R Z4678 u107 107),Z1191,Z1191⟩,⟨Z1937,Z5450,Z1937,Z1937⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z6680 u118 118),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R Z348 u67 67),Z4064,(R Z7689 u89 89),(R Z348 u67 67)⟩,⟨Z1395,Z4908,Z1395,Z1395⟩,⟨(R Z2131 u107 107),Z5852,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3151,(R (R Z6951 u18 18) u82 82),Z3151,Z3151⟩⟩,⟨⟨Z531,Z4238,Z531,Z531⟩,⟨(R u96 Z1559 96),Z5065,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u13 Z2310 13),(R Z6146 u116 116),(R u13 Z2310 13),(R u13 Z2310 13)⟩,⟨Z3393,(R (R Z7202 u18 18) u82 82),Z3393,Z3393⟩⟩,⟨⟨(R Z771 u77 77),(R Z4446 u107 107),(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1753,(R Z5216 u107 107),Z1753,Z1753⟩,⟨(R u113 Z2507 113),Z6422,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3614,Z7330,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3663,Z7368,(R u65 Z23 65)⟩,⟨Z967,Z4512,Z967,Z967⟩,⟨Z1818,Z5258,Z1818,Z1818⟩,⟨(R u51 Z2634 51),Z6538,(R u51 Z2634 51),(R u51 Z2634 51)⟩⟩,⟨⟨Z262,Z3878,(R (R (R Z7556 u18 18) u82 82) u116 116),Z262⟩,⟨(R u96 Z1238 96),Z4737,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2007,Z5624,Z2007,Z2007⟩,⟨(R u51 Z3004 51),Z6762,(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨Z392,Z4110,(R (R Z7725 u89 89) u118 118),Z392⟩,⟨(R u32 Z1431 32),Z4933,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2171,Z5964,Z2171,Z2171⟩,⟨(R Z3233 u55 55),(R Z7057 u89 89),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z591,Z4294,Z591,Z591⟩,⟨(R u96 Z1605 96),Z5120,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2359 48),Z6227,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3447,Z7226,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3706,Z7397,(R u65 Z65 65)⟩,⟨(R (R Z1039 u82 82) u116 116),Z4564,(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨(R Z1867 u116 116),Z5280,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u119 Z2822 119),(R Z6584 u118 118),(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z291,Z3988,Z7590,Z291⟩,⟨(R Z1329 u18 18),Z4767,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R u48 Z2032 48),Z5720,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3066,(R (R (R Z6800 u18 18) u82 82) u116 116),Z3066,Z3066⟩⟩,⟨⟨Z478,Z4158,Z7769,Z478⟩,⟨(R u21 (R u13 Z1483 13) 21),Z4961,(R u21 (R u13 Z1483 13) 21),(R u21 (R u13 Z1483 13) 21)⟩,⟨Z2208,Z6035,Z2208,Z2208⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7096 u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u13 Z628 13),Z4350,(R u13 Z628 13),(R u13 Z628 13)⟩,⟨(R u96 Z1647 96),Z5150,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2429 112),Z6290,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3514,Z7262,Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z147,Z3763,(R (R (R (R Z7517 u18 18) u82 82) u89 89) u118 118),Z147⟩,⟨(R (R Z1145 u85 85) u118 118),Z4610,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z1912,Z5371,Z1912,Z1912⟩,⟨(R (R Z2892 u116 116) u118 118),(R Z6636 u118 118),(R (R Z2892 u116 116) u118 118),(R (R Z2892 u116 116) u118 118)⟩⟩,⟨⟨(R Z322 u5 5),Z4032,(R Z7612 u116 116),(R Z322 u5 5)⟩,⟨Z1371,Z4848,Z1371,Z1371⟩,⟨(R u112 Z2071 112),Z5760,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3115,(R Z6850 u116 116),Z3115,Z3115⟩⟩,⟨⟨Z507,Z4210,Z7831,Z507⟩,⟨(R u32 Z1531 32),(R Z5015 u107 107),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2261 48),Z6098,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3331,Z7155,Z3331,Z3331⟩⟩,⟨⟨Z724,Z4410,Z724,Z724⟩,⟨Z1712,Z5199,Z1712,Z1712⟩,⟨(R u48 Z2469 48),(R (R (R Z6378 u18 18) u82 82) u116 116),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3553,(R (R Z7313 u18 18) u82 82),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z182,Z3860,(R (R Z7537 u18 18) u82 82),Z182⟩,⟨(R Z1195 u85 85),(R Z4690 u107 107),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1954,Z5463,Z1954,Z1954⟩,⟨Z2982,Z6706,Z2982,Z2982⟩⟩,⟨⟨Z353,Z4072,(R Z7695 u89 89),Z353⟩,⟨Z1405,Z4913,Z1405,Z1405⟩,⟨Z2136,Z5864,Z2136,Z2136⟩,⟨Z3155,(R (R Z6956 u18 18) u82 82),Z3155,Z3155⟩⟩,⟨⟨(R Z536 u9 9),Z4254,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u32 Z1573 32),Z5069,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u13 Z2314 13),Z6168,(R u13 Z2314 13),(R u13 Z2314 13)⟩,⟨Z3399,(R (R Z7207 u18 18) u82 82),Z3399,Z3399⟩⟩,⟨⟨Z775,Z4462,Z775,Z775⟩,⟨Z1761,Z5226,Z1761,Z1761⟩,⟨(R u113 Z2515 113),(R Z6432 u118 118),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3618,(R Z7345 u89 89),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3670,(R Z7372 u118 118),(R u65 Z31 65)⟩,⟨Z989,Z4522,Z989,Z989⟩,⟨Z1834,(R Z5262 u107 107),Z1834,Z1834⟩,⟨Z2648,(R Z6550 u118 118),Z2648,Z2648⟩⟩,⟨⟨(R Z270 u5 5),Z3882,(R (R Z7564 u18 18) u82 82),(R Z270 u5 5)⟩,⟨(R u96 Z1245 96),Z4749,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2014,(R Z5666 u107 107),Z2014,Z2014⟩,⟨(R u51 Z3016 51),(R Z6768 u89 89),(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨Z405,Z4122,Z7733,Z405⟩,⟨(R u96 Z1445 96),Z4938,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2182,(R (R Z5974 u18 18) u82 82),Z2182,Z2182⟩,⟨(R u119 Z3248 119),Z7066,(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨Z599,Z4310,Z599,Z599⟩,⟨(R u32 Z1628 32),Z5133,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2363 48),(R (R Z6240 u18 18) u82 82),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3454,(R (R Z7243 u89 89) u118 118),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3716,(R (R Z7493 u18 18) u82 82),(R u1 Z89 1)⟩,⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z4574,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨Z1871,(R Z5298 u107 107),Z1871,Z1871⟩,⟨(R u119 Z2833 119),Z6598,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z295,Z4002,Z7598,Z295⟩,⟨Z1352,Z4774,Z1352,Z1352⟩,⟨(R u48 Z2041 48),Z5733,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3081,(R (R Z6805 u18 18) u82 82),Z3081,Z3081⟩⟩,⟨⟨Z488,Z4170,Z7781,Z488⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z4974,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨Z2212,(R (R Z6048 u18 18) u82 82),Z2212,Z2212⟩,⟨Z3317,(R Z7118 u89 89),Z3317,Z3317⟩⟩,⟨⟨(R u13 (R (R Z644 u5 5) u9 9) 13),Z4366,(R u13 (R (R Z644 u5 5) u9 9) 13),(R u13 (R (R Z644 u5 5) u9 9) 13)⟩,⟨(R u96 Z1651 96),Z5183,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2436 112),(R (R (R Z6357 u18 18) u82 82) u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3521,Z7269,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z156,Z3826,(R (R Z7523 u18 18) u82 82),Z156⟩,⟨(R u21 Z1149 21),Z4634,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z1922,Z5410,Z1922,Z1922⟩,⟨(R u113 Z2930 113),Z6649,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z330,Z4046,Z7617,Z330⟩,⟨Z1375,(R Z4862 u107 107),Z1375,Z1375⟩,⟨Z2083,Z5810,Z2083,Z2083⟩,⟨(R (R Z3131 u53 53) u57 57),Z6892,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z511,Z4218,Z511,Z511⟩,⟨(R u32 Z1535 32),Z5056,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2285 112),(R (R Z6114 u18 18) u82 82),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3339,(R (R Z7174 u18 18) u82 82),Z3339,Z3339⟩⟩,⟨⟨(R u13 Z738 13),Z4426,(R u13 Z738 13),(R u13 Z738 13)⟩,⟨Z1730,Z5205,Z1730,Z1730⟩,⟨(R u112 Z2475 112),(R (R (R Z6384 u18 18) u82 82) u118 118),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3560,(R (R Z7318 u18 18) u82 82),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z186,Z3864,(R (R (R Z7541 u18 18) u82 82) u118 118),Z186⟩,⟨(R u32 Z1209 32),Z4706,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5495 u107 107),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2986,Z6718,Z2986,Z2986⟩⟩,⟨⟨Z372,Z4082,(R (R Z7699 u89 89) u116 116),Z372⟩,⟨(R Z1409 u89 89),Z4921,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2143,Z5868,Z2143,Z2143⟩,⟨Z3163,(R Z6966 u118 118),Z3163,Z3163⟩⟩,⟨⟨Z544,Z4266,Z544,Z544⟩,⟨(R u32 Z1577 32),Z5075,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2333,Z6183,Z2333,Z2333⟩,⟨Z3425,(R (R Z7212 u18 18) u82 82),Z3425,Z3425⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4474,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1770,Z5237,Z1770,Z1770⟩,⟨(R u113 Z2519 113),(R Z6497 u89 89),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3635,(R Z7350 u89 89),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3680,Z7380,(R u1 Z36 1)⟩,⟨(R Z1011 u18 18),Z4536,(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨Z1846,Z5266,Z1846,Z1846⟩,⟨Z2748,Z6562,Z2748,Z2748⟩⟩,⟨⟨Z281,Z3886,(R Z7579 u89 89),Z281⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4755,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2018,Z5692,Z2018,Z2018⟩,⟨Z3032,Z6777,Z3032,Z3032⟩⟩,⟨⟨(R (R Z455 u77 77) u89 89),Z4130,Z7741,(R (R Z455 u77 77) u89 89)⟩,⟨(R u96 Z1452 96),Z4944,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2187 u110 110),Z5994,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u119 Z3254 119),(R (R Z7085 u18 18) u82 82),(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨Z606,Z4322,Z606,Z606⟩,⟨(R u32 Z1634 32),Z5141,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2403 48),Z6260,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3463,Z7248,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3724,(R (R Z7498 u18 18) u82 82),(R u1 Z99 1)⟩,⟨Z1095,Z4588,Z1095,Z1095⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5306,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u119 (R Z2838 u115 115) 119),(R Z6610 u118 118),(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩⟩,⟨⟨Z299,Z4014,Z7603,Z299⟩,⟨(R (R Z1357 u82 82) u89 89),Z4782,(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨(R u48 Z2048 48),Z5744,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z3099 u116 116),Z6810,(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨Z495,Z4190,Z7794,Z495⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),(R Z4996 u107 107),(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2247 48),Z6066,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3321,Z7129,Z3321,Z3321⟩⟩,⟨⟨(R u13 Z678 13),Z4382,(R u13 Z678 13),(R u13 Z678 13)⟩,⟨(R u96 Z1655 96),Z5189,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2460 48),(R (R Z6362 u18 18) u82 82),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3528,(R Z7282 u116 116),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z161,Z3830,(R (R Z7528 u18 18) u82 82),Z161⟩,⟨(R u21 Z1162 21),Z4658,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z1929,Z5432,Z1929,Z1929⟩,⟨Z2958,(R Z6665 u116 116),Z2958,Z2958⟩⟩,⟨⟨Z340,Z4056,(R Z7622 u116 116),Z340⟩,⟨Z1380,Z4904,Z1380,Z1380⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5815,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3138,(R (R Z6946 u18 18) u82 82),Z3138,Z3138⟩⟩,⟨⟨Z519,Z4228,Z519,Z519⟩,⟨(R u96 Z1549 96),Z5060,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2295,Z6133,Z2295,Z2295⟩,⟨Z3384,Z7181,Z3384,Z3384⟩⟩,⟨⟨Z743,Z4436,Z743,Z743⟩,⟨(R (R Z1737 u33 33) u50 50),Z5212,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2483 112),(R (R Z6400 u18 18) u82 82),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3572,Z7323,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3870,(R (R (R Z7546 u18 18) u82 82) u116 116),(R Z190 u67 67)⟩,⟨(R u32 Z1216 32),Z4720,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1981,Z5508,Z1981,Z1981⟩,⟨Z2991,Z6729,Z2991,Z2991⟩⟩,⟨⟨Z378,Z4090,(R (R Z7706 u89 89) u116 116),Z378⟩,⟨(R u32 Z1414 32),Z4925,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2153,Z5883,Z2153,Z2153⟩,⟨Z3181,Z7007,Z3181,Z3181⟩⟩,⟨⟨(R (R Z562 u67 67) u107 107),Z4274,(R (R Z562 u67 67) u107 107),(R (R Z562 u67 67) u107 107)⟩,⟨(R u32 Z1581 32),Z5087,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R (R Z2343 u77 77) u110 110),Z6202,(R (R Z2343 u77 77) u110 110),(R (R Z2343 u77 77) u110 110)⟩,⟨Z3433,Z7217,Z3433,Z3433⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4486,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u51 Z1782 51),Z5247,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R (R (R Z2574 u82 82) u116 116) u118 118),(R (R Z6516 u89 89) u118 118),(R (R (R Z2574 u82 82) u116 116) u118 118),(R (R (R Z2574 u82 82) u116 116) u118 118)⟩,⟨Z3645,Z7354,Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3658,Z7361,(R u65 Z20 65)⟩,⟨(R u51 Z943 51),Z4502,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨(R (R Z1814 u67 67) u115 115),Z5254,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u51 (R u49 Z2590 49) 51),Z6533,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩⟩,⟨⟨(R (R Z244 u77 77) u85 85),Z3875,(R (R (R (R Z7552 u18 18) u82 82) u116 116) u118 118),(R (R Z244 u77 77) u85 85)⟩,⟨(R u96 Z1232 96),Z4734,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2002 u55 55),Z5598,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z2997,(R (R Z6750 u18 18) u82 82),Z2997,Z2997⟩⟩,⟨⟨Z386,Z4102,(R (R (R Z7718 u89 89) u116 116) u118 118),Z386⟩,⟨(R u32 Z1425 32),Z4930,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2165,Z5942,Z2165,Z2165⟩,⟨(R (R Z3210 u110 110) u118 118),Z7043,(R (R Z3210 u110 110) u118 118),(R (R Z3210 u110 110) u118 118)⟩⟩,⟨⟨Z586,Z4286,Z586,Z586⟩,⟨(R u96 Z1602 96),Z5104,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2350 48),Z6222,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3443,(R Z7222 u118 118),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3701,(R Z7386 u116 116),(R u1 Z44 1)⟩,⟨(R Z1036 u82 82),Z4556,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1859,Z5272,Z1859,Z1859⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z6580 u116 116),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z288,Z3982,(R Z7586 u89 89),Z288⟩,⟨Z1313,(R Z4762 u107 107),Z1313,Z1313⟩,⟨(R u119 Z2023 119),Z5709,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R (R Z3051 u107 107) u115 115),(R (R Z6797 u18 18) u82 82),(R (R Z3051 u107 107) u115 115),(R (R Z3051 u107 107) u115 115)⟩⟩,⟨⟨Z475,Z4148,Z7753,Z475⟩,⟨(R u21 (R u13 Z1474 13) 21),Z4958,(R u21 (R u13 Z1474 13) 21),(R u21 (R u13 Z1474 13) 21)⟩,⟨Z2203,Z6026,Z2203,Z2203⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R (R Z7090 u18 18) u82 82) u118 118),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z617,Z4338,Z617,Z617⟩,⟨(R u96 Z1644 96),Z5146,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2409 48),(R Z6276 u118 118),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3505,Z7257,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3760,(R (R (R Z7514 u18 18) u82 82) u89 89),(R u1 Z104 1)⟩,⟨(R (R Z1142 u82 82) u85 85),Z4602,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z1906,(R Z5357 u107 107),Z1906,Z1906⟩,⟨(R Z2865 u55 55),(R Z6630 u116 116),(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z319,(R Z4026 u107 107),Z7609,Z319⟩,⟨Z1363,Z4808,Z1363,Z1363⟩,⟨(R u112 Z2065 112),Z5750,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3105,(R Z6830 u89 89),Z3105,Z3105⟩⟩,⟨⟨Z501,Z4202,Z7817,Z501⟩,⟨(R u32 Z1522 32),(R Z5006 u107 107),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2255 48),(R Z6080 u116 116),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3326,(R Z7147 u118 118),Z3326,Z3326⟩⟩,⟨⟨(R (R Z720 u77 77) u110 110),(R Z4398 u107 107),(R (R Z720 u77 77) u110 110),(R (R Z720 u77 77) u110 110)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5196,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2465 48),(R (R Z6370 u18 18) u82 82),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3540,(R (R Z7310 u18 18) u82 82),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z179,Z3854,(R (R (R Z7533 u18 18) u82 82) u116 116),Z179⟩,⟨(R u119 Z1192 119),(R Z4680 u107 107),(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z1943,Z5453,Z1943,Z1943⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z6684 u118 118),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R Z349 u67 67),Z4066,(R Z7690 u89 89),(R Z349 u67 67)⟩,⟨Z1396,Z4910,Z1396,Z1396⟩,⟨(R Z2133 u107 107),(R Z5859 u107 107),(R Z2133 u107 107),(R Z2133 u107 107)⟩,⟨Z3152,(R (R Z6952 u18 18) u82 82),Z3152,Z3152⟩⟩,⟨⟨Z532,Z4242,Z532,Z532⟩,⟨(R u96 Z1560 96),Z5066,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u13 Z2311 13),(R Z6148 u116 116),(R u13 Z2311 13),(R u13 Z2311 13)⟩,⟨Z3394,(R (R (R Z7204 u18 18) u82 82) u89 89),Z3394,Z3394⟩⟩,⟨⟨(R Z772 u77 77),Z4450,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1755,Z5217,Z1755,Z1755⟩,⟨(R u113 Z2508 113),(R Z6425 u116 116),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3615,Z7331,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3665,Z7369,(R u65 Z28 65)⟩,⟨(R (R Z985 u67 67) u115 115),Z4514,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨Z1821,Z5259,Z1821,Z1821⟩,⟨Z2645,Z6541,Z2645,Z2645⟩⟩,⟨⟨Z263,Z3879,(R (R (R Z7558 u18 18) u82 82) u118 118),Z263⟩,⟨(R u96 Z1241 96),Z4740,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u119 Z2009 119),Z5649,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨Z3005,Z6763,Z3005,Z3005⟩⟩,⟨⟨Z398,Z4114,(R (R Z7726 u89 89) u118 118),Z398⟩,⟨(R u32 Z1432 32),Z4934,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2172,Z5966,Z2172,Z2172⟩,⟨Z3234,Z7058,Z3234,Z3234⟩⟩,⟨⟨Z593,Z4298,Z593,Z593⟩,⟨(R u96 Z1606 96),Z5122,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2360 48),Z6230,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3449,(R Z7238 u89 89),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3708,(R (R (R Z7490 u18 18) u82 82) u89 89),(R u65 Z66 65)⟩,⟨(R Z1040 u116 116),(R Z4566 u107 107),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R Z1868 u116 116),Z5287,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u119 Z2823 119),Z6590,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z292,Z3990,(R Z7591 u116 116),Z292⟩,⟨Z1330,Z4769,Z1330,Z1330⟩,⟨(R u48 Z2035 48),Z5724,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3075,(R (R (R Z6801 u18 18) u82 82) u118 118),Z3075,Z3075⟩⟩,⟨⟨Z479,Z4162,Z7775,Z479⟩,⟨(R u21 Z1484 21),Z4962,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2209,Z6038,Z2209,Z2209⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7099,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u13 Z634 13),Z4354,(R u13 Z634 13),(R u13 Z634 13)⟩,⟨(R u96 Z1648 96),Z5160,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2430 112),(R (R Z6349 u18 18) u82 82),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3515,Z7263,Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z152,Z3764,(R (R (R Z7520 u18 18) u82 82) u89 89),Z152⟩,⟨(R (R (R Z1146 u82 82) u85 85) u118 118),Z4614,(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨Z1918,Z5372,Z1918,Z1918⟩,⟨(R u113 Z2921 113),Z6641,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z326 u5 5),Z4034,(R Z7613 u118 118),(R Z326 u5 5)⟩,⟨Z1372,Z4849,Z1372,Z1372⟩,⟨(R u112 Z2073 112),Z5785,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3121,(R Z6872 u116 116),Z3121,Z3121⟩⟩,⟨⟨Z508,Z4212,Z7832,Z508⟩,⟨(R u32 Z1532 32),Z5028,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2279 112),Z6102,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3333,Z7157,Z3333,Z3333⟩⟩,⟨⟨(R u13 Z735 13),Z4414,(R u13 Z735 13),(R u13 Z735 13)⟩,⟨Z1723,Z5201,Z1723,Z1723⟩,⟨(R u48 Z2471 48),(R (R (R Z6380 u18 18) u82 82) u116 116),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3555,(R (R (R Z7314 u18 18) u82 82) u116 116),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z183,Z3861,(R (R Z7538 u18 18) u82 82),Z183⟩,⟨Z1201,(R Z4692 u107 107),Z1201,Z1201⟩,⟨Z1957,Z5464,Z1957,Z1957⟩,⟨Z2983,Z6712,Z2983,Z2983⟩⟩,⟨⟨Z354,Z4074,(R Z7696 u89 89),Z354⟩,⟨Z1406,(R Z4915 u107 107),Z1406,Z1406⟩,⟨Z2138,Z5865,Z2138,Z2138⟩,⟨Z3156,(R (R Z6957 u18 18) u82 82),Z3156,Z3156⟩⟩,⟨⟨(R Z538 u9 9),Z4258,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u32 Z1574 32),Z5070,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u13 Z2315 13),(R (R Z6178 u18 18) u82 82),(R u13 Z2315 13),(R u13 Z2315 13)⟩,⟨Z3417,(R (R Z7208 u18 18) u82 82),Z3417,Z3417⟩⟩,⟨⟨Z777,Z4466,Z777,Z777⟩,⟨Z1762,Z5230,Z1762,Z1762⟩,⟨(R u113 Z2516 113),Z6444,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3619,(R Z7346 u89 89),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3672,Z7375,(R u65 Z32 65)⟩,⟨Z999,Z4526,Z999,Z999⟩,⟨Z1843,Z5263,Z1843,Z1843⟩,⟨(R u119 (R u113 Z2718 113) 119),(R Z6552 u118 118),(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩⟩,⟨⟨Z275,Z3883,(R (R Z7565 u18 18) u82 82),Z275⟩,⟨(R u96 Z1247 96),Z4751,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u119 Z2015 119),Z5671,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u51 Z3017 51),Z6769,(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨(R u65 Z434 65),Z4124,Z7734,(R u65 Z434 65)⟩,⟨(R u96 Z1446 96),Z4939,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2183 u110 110),(R Z5986 u89 89),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3249,Z7067,Z3249,Z3249⟩⟩,⟨⟨Z600,Z4312,Z600,Z600⟩,⟨(R u32 Z1629 32),Z5137,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2364 48),Z6244,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3455,(R Z7245 u89 89),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3719,(R (R Z7494 u18 18) u82 82),(R u1 Z90 1)⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z4578,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z1873,Z5303,Z1873,Z1873⟩,⟨(R u119 (R Z2834 u115 115) 119),Z6604,(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩⟩,⟨⟨Z296,Z4006,(R Z7599 u116 116),Z296⟩,⟨(R (R Z1354 u82 82) u89 89),Z4775,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨(R u48 Z2044 48),(R Z5738 u107 107),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3082,(R Z6807 u89 89),Z3082,Z3082⟩⟩,⟨⟨Z489,Z4172,(R (R Z7782 u116 116) u118 118),Z489⟩,⟨(R (R Z1514 u85 85) u89 89),Z4981,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2214,Z6050,Z2214,Z2214⟩,⟨Z3318,(R (R Z7122 u89 89) u116 116),Z3318,Z3318⟩⟩,⟨⟨Z671,Z4370,Z671,Z671⟩,⟨(R u96 Z1652 96),Z5184,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2437 112),(R (R (R Z6358 u18 18) u82 82) u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3522,Z7271,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z158,Z3827,(R (R Z7524 u18 18) u82 82),Z158⟩,⟨(R u21 Z1151 21),Z4638,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z1923,Z5411,Z1923,Z1923⟩,⟨(R u113 Z2933 113),Z6652,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z334,Z4050,(R (R Z7618 u116 116) u118 118),Z334⟩,⟨Z1376,Z4875,Z1376,Z1376⟩,⟨Z2084,Z5811,Z2084,Z2084⟩,⟨Z3133,(R (R Z6903 u18 18) u82 82),Z3133,Z3133⟩⟩,⟨⟨Z512,Z4220,Z512,Z512⟩,⟨(R u96 Z1546 96),Z5057,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2286 112),(R (R Z6115 u18 18) u82 82),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3341,Z7175,Z3341,Z3341⟩⟩,⟨⟨(R u13 Z739 13),Z4430,(R u13 Z739 13),(R u13 Z739 13)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5206,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2476 112),(R (R Z6390 u18 18) u82 82),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3561,(R (R Z7319 u18 18) u82 82),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z187,Z3866,(R (R Z7543 u18 18) u82 82),Z187⟩,⟨(R u32 Z1210 32),Z4710,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5502,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2988,Z6723,Z2988,Z2988⟩⟩,⟨⟨Z374,Z4084,(R (R Z7700 u89 89) u118 118),Z374⟩,⟨(R Z1410 u89 89),Z4922,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2144,Z5870,Z2144,Z2144⟩,⟨Z3165,Z6969,Z3165,Z3165⟩⟩,⟨⟨Z550,Z4268,Z550,Z550⟩,⟨(R u32 Z1578 32),Z5077,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2335,Z6193,Z2335,Z2335⟩,⟨Z3427,(R (R Z7213 u18 18) u82 82),Z3427,Z3427⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4476,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u51 Z1771 51),Z5240,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u113 Z2520 113),(R Z6498 u89 89),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3639,(R Z7351 u89 89),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3684,Z7381,(R u1 Z37 1)⟩,⟨Z1014,Z4538,Z1014,Z1014⟩,⟨Z1848,Z5267,Z1848,Z1848⟩,⟨Z2749,Z6569,Z2749,Z2749⟩⟩,⟨⟨Z282,Z3974,(R Z7580 u89 89),Z282⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4757,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u119 Z2019 119),(R Z5697 u107 107),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R (R Z3046 u107 107) u115 115),Z6778,(R (R Z3046 u107 107) u115 115),(R (R Z3046 u107 107) u115 115)⟩⟩,⟨⟨Z459,Z4134,Z7746,Z459⟩,⟨(R u96 Z1456 96),(R Z4946 u107 107),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2188 u110 110),Z5996,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u119 Z3255 119),(R (R Z7086 u18 18) u82 82),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨Z612,Z4326,Z612,Z612⟩,⟨(R u32 Z1637 32),(R Z5142 u107 107),(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2405 48),Z6264,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3464,Z7249,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3733,(R (R Z7499 u18 18) u82 82),(R u1 Z100 1)⟩,⟨(R u21 Z1098 21),Z4590,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5309,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u119 (R Z2839 u115 115) 119),(R Z6612 u118 118),(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩⟩,⟨⟨Z300,Z4016,Z7604,Z300⟩,⟨(R (R Z1358 u82 82) u89 89),Z4800,(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨(R u48 Z2050 48),Z5745,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z3100 u116 116),(R Z6812 u116 116),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z497,Z4194,Z7796,Z497⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z5001,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2248 48),Z6070,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3322,Z7136,Z3322,Z3322⟩⟩,⟨⟨(R u13 Z680 13),Z4384,(R u13 Z680 13),(R u13 Z680 13)⟩,⟨(R u96 Z1656 96),Z5191,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2461 48),(R (R Z6364 u18 18) u82 82),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3530,Z7290,Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z162,Z3831,(R (R Z7529 u18 18) u82 82),Z162⟩,⟨(R Z1173 u55 55),Z4662,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1930,Z5433,Z1930,Z1930⟩,⟨Z2959,(R Z6666 u116 116),Z2959,Z2959⟩⟩,⟨⟨Z341,Z4058,(R Z7626 u118 118),Z341⟩,⟨Z1383,Z4905,Z1383,Z1383⟩,⟨Z2116,Z5816,Z2116,Z2116⟩,⟨Z3141,(R (R (R Z6948 u18 18) u82 82) u89 89),Z3141,Z3141⟩⟩,⟨⟨Z522,(R Z4230 u107 107),Z522,Z522⟩,⟨(R u96 Z1556 96),Z5062,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u13 Z2302 13),Z6134,(R u13 Z2302 13),(R u13 Z2302 13)⟩,⟨Z3385,(R Z7182 u116 116),Z3385,Z3385⟩⟩,⟨⟨Z749,Z4438,Z749,Z749⟩,⟨Z1749,Z5213,Z1749,Z1749⟩,⟨(R u112 Z2484 112),Z6413,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3578,Z7325,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3871,(R (R (R Z7547 u18 18) u82 82) u118 118),(R Z191 u67 67)⟩,⟨(R u32 Z1218 32),Z4726,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1990,Z5511,Z1990,Z1990⟩,⟨Z2993,Z6732,Z2993,Z2993⟩⟩,⟨⟨Z379,Z4092,(R (R Z7707 u89 89) u118 118),Z379⟩,⟨(R u32 Z1418 32),Z4926,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2156,Z5887,Z2156,Z2156⟩,⟨Z3182,(R Z7017 u118 118),Z3182,Z3182⟩⟩,⟨⟨(R (R Z563 u67 67) u107 107),Z4276,(R (R Z563 u67 67) u107 107),(R (R Z563 u67 67) u107 107)⟩,⟨(R u32 Z1582 32),Z5092,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R (R Z2344 u77 77) u110 110),Z6205,(R (R Z2344 u77 77) u110 110),(R (R Z2344 u77 77) u110 110)⟩,⟨Z3434,Z7218,Z3434,Z3434⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z4490 u107 107),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1783,Z5248,Z1783,Z1783⟩,⟨(R u51 (R u49 Z2577 49) 51),(R Z6525 u89 89),(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩,⟨Z3647,Z7355,Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3660,Z7362,(R u65 Z21 65)⟩,⟨(R u51 Z954 51),Z4506,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R (R (R Z1815 u67 67) u107 107) u115 115),Z5255,(R (R (R Z1815 u67 67) u107 107) u115 115),(R (R (R Z1815 u67 67) u107 107) u115 115)⟩,⟨(R u51 (R u49 Z2591 49) 51),Z6534,(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩⟩,⟨⟨Z247,Z3876,(R (R (R Z7554 u18 18) u82 82) u116 116),Z247⟩,⟨(R u96 Z1235 96),Z4735,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2004,Z5601,Z2004,Z2004⟩,⟨Z2998,(R Z6753 u89 89),Z2998,Z2998⟩⟩,⟨⟨Z389,Z4104,(R (R Z7721 u89 89) u116 116),Z389⟩,⟨(R u32 Z1426 32),(R Z4931 u107 107),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2166,Z5958,Z2166,Z2166⟩,⟨Z3211,(R (R Z7054 u18 18) u82 82),Z3211,Z3211⟩⟩,⟨⟨Z588,Z4288,Z588,Z588⟩,⟨(R u96 Z1603 96),Z5105,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2351 48),Z6224,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3445,Z7224,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3703,(R Z7387 u116 116),(R u65 Z62 65)⟩,⟨(R (R Z1037 u82 82) u116 116),Z4558,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R Z1865 u116 116),Z5274,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z6581 u118 118),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z289,Z3984,(R Z7587 u89 89),Z289⟩,⟨Z1317,Z4763,Z1317,Z1317⟩,⟨Z2025,Z5710,Z2025,Z2025⟩,⟨Z3052,(R (R Z6798 u18 18) u82 82),Z3052,Z3052⟩⟩,⟨⟨Z476,Z4150,(R Z7756 u116 116),Z476⟩,⟨(R u13 Z1476 13),Z4959,(R u13 Z1476 13),(R u13 Z1476 13)⟩,⟨Z2204,Z6030,Z2204,Z2204⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7092 u18 18) u82 82),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u13 Z621 13),Z4342,(R u13 Z621 13),(R u13 Z621 13)⟩,⟨(R u96 Z1645 96),Z5147,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2410 48),Z6284,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3509,(R Z7259 u116 116),Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z141,Z3761,(R (R (R Z7515 u18 18) u82 82) u89 89),Z141⟩,⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z4604,(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨Z1907,Z5362,Z1907,Z1907⟩,⟨Z2866,(R Z6632 u116 116),Z2866,Z2866⟩⟩,⟨⟨Z320,(R Z4028 u107 107),Z7610,Z320⟩,⟨Z1364,Z4811,Z1364,Z1364⟩,⟨(R u112 Z2067 112),Z5751,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3108,(R (R Z6833 u89 89) u116 116),Z3108,Z3108⟩⟩,⟨⟨Z504,Z4204,(R Z7821 u116 116),Z504⟩,⟨(R u32 Z1523 32),Z5007,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2259 48),(R Z6084 u118 118),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3327,Z7150,Z3327,Z3327⟩⟩,⟨⟨(R (R Z721 u77 77) u110 110),(R Z4400 u107 107),(R (R Z721 u77 77) u110 110),(R (R Z721 u77 77) u110 110)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5197,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2466 48),(R (R Z6373 u18 18) u82 82),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3542,(R (R Z7311 u18 18) u82 82),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z180,Z3858,(R (R (R Z7534 u18 18) u82 82) u118 118),Z180⟩,⟨(R u119 Z1193 119),(R Z4682 u107 107),(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z1950,Z5455,Z1950,Z1950⟩,⟨Z2973,(R Z6686 u118 118),Z2973,Z2973⟩⟩,⟨⟨(R Z351 u67 67),Z4068,(R (R Z7691 u89 89) u116 116),(R Z351 u67 67)⟩,⟨Z1403,Z4911,Z1403,Z1403⟩,⟨Z2134,(R Z5860 u107 107),Z2134,Z2134⟩,⟨Z3153,(R (R (R Z6953 u18 18) u82 82) u116 116),Z3153,Z3153⟩⟩,⟨⟨(R Z533 u9 9),Z4246,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u96 Z1561 96),(R Z5067 u107 107),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2312,(R Z6152 u118 118),Z2312,Z2312⟩,⟨Z3395,(R (R Z7205 u18 18) u82 82),Z3395,Z3395⟩⟩,⟨⟨(R Z773 u77 77),Z4454,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1758,Z5221,Z1758,Z1758⟩,⟨(R u113 Z2509 113),(R Z6426 u116 116),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3616,(R Z7343 u89 89),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3666,Z7370,(R u65 Z29 65)⟩,⟨(R (R Z986 u67 67) u115 115),Z4516,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1822,Z5260,Z1822,Z1822⟩,⟨Z2646,(R Z6546 u116 116),Z2646,Z2646⟩⟩,⟨⟨Z264,Z3880,(R (R (R Z7559 u18 18) u82 82) u118 118),Z264⟩,⟨(R u96 Z1242 96),Z4741,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2010,Z5652,Z2010,Z2010⟩,⟨Z3006,(R (R Z6765 u18 18) u82 82),Z3006,Z3006⟩⟩,⟨⟨Z403,Z4116,(R Z7730 u89 89),Z403⟩,⟨(R u96 Z1440 96),Z4935,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2176,Z5968,Z2176,Z2176⟩,⟨(R Z3235 u55 55),Z7059,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z594,Z4302,Z594,Z594⟩,⟨(R u96 Z1607 96),Z5126,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2361 48),(R (R Z6237 u18 18) u82 82),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3451,(R Z7241 u89 89),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3710,(R (R Z7491 u18 18) u82 82),(R u65 Z68 65)⟩,⟨(R (R Z1041 u82 82) u116 116),(R Z4568 u107 107),(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨(R Z1869 u116 116),(R Z5292 u107 107),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u119 Z2827 119),Z6594,(R u119 Z2827 119),(R u119 Z2827 119)⟩⟩,⟨⟨Z293,Z3994,Z7594,Z293⟩,⟨(R Z1333 u18 18),Z4771,(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨(R u48 Z2038 48),Z5727,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3077,(R (R Z6803 u18 18) u82 82),Z3077,Z3077⟩⟩,⟨⟨(R Z483 u9 9),Z4164,(R Z7776 u116 116),(R Z483 u9 9)⟩,⟨(R u13 Z1485 13),Z4965,(R u13 Z1485 13),(R u13 Z1485 13)⟩,⟨Z2210,(R (R Z6045 u18 18) u82 82),Z2210,Z2210⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7102 u118 118),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u13 (R (R Z639 u5 5) u9 9) 13),Z4358,(R u13 (R (R Z639 u5 5) u9 9) 13),(R u13 (R (R Z639 u5 5) u9 9) 13)⟩,⟨(R u96 Z1649 96),Z5164,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2431 112),(R (R Z6350 u18 18) u82 82),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3517,(R Z7266 u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z153,Z3810,(R (R (R Z7521 u18 18) u82 82) u89 89),Z153⟩,⟨(R (R Z1147 u82 82) u118 118),(R Z4626 u107 107),(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨Z1919,Z5381,Z1919,Z1919⟩,⟨(R u113 Z2924 113),Z6646,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z328,Z4038,Z7615,Z328⟩,⟨Z1373,Z4854,Z1373,Z1373⟩,⟨(R u112 Z2074 112),Z5788,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z3127 u53 53) u57 57),(R Z6873 u116 116),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z509,Z4214,(R (R Z7835 u116 116) u118 118),Z509⟩,⟨(R u32 Z1533 32),Z5031,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2280 112),Z6108,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3335,(R Z7161 u116 116),Z3335,Z3335⟩⟩,⟨⟨(R u13 Z736 13),Z4418,(R u13 Z736 13),(R u13 Z736 13)⟩,⟨Z1725,(R Z5202 u107 107),Z1725,Z1725⟩,⟨(R u112 Z2473 112),(R (R (R Z6381 u18 18) u82 82) u118 118),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3557,(R (R (R Z7315 u18 18) u82 82) u118 118),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z184,Z3862,(R (R Z7539 u18 18) u82 82),Z184⟩,⟨(R u32 Z1203 32),Z4694,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R Z1971 u110 110) u118 118),Z5480,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2984,Z6714,Z2984,Z2984⟩⟩,⟨⟨Z359,Z4078,(R Z7697 u89 89),Z359⟩,⟨(R Z1407 u89 89),Z4916,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2140,Z5866,Z2140,Z2140⟩,⟨Z3157,(R (R Z6958 u18 18) u82 82),Z3157,Z3157⟩⟩,⟨⟨Z539,Z4262,Z539,Z539⟩,⟨(R u32 Z1575 32),Z5071,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2316,(R (R Z6180 u18 18) u82 82),Z2316,Z2316⟩,⟨Z3422,(R (R (R Z7209 u18 18) u82 82) u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4468,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1763,Z5233,Z1763,Z1763⟩,⟨(R u113 Z2517 113),Z6446,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3620,(R (R Z7347 u89 89) u116 116),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3675,Z7376,(R (R u65 Z34 65) u67 67)⟩,⟨Z1008,(R Z4530 u107 107),Z1008,Z1008⟩,⟨Z1844,Z5264,Z1844,Z1844⟩,⟨(R u119 (R u113 Z2719 113) 119),Z6557,(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩⟩,⟨⟨Z276,Z3884,(R (R Z7566 u18 18) u82 82),Z276⟩,⟨Z1255,Z4752,Z1255,Z1255⟩,⟨Z2016,Z5679,Z2016,Z2016⟩,⟨Z3018,Z6770,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z441 65),Z4126,Z7739,(R u65 Z441 65)⟩,⟨(R u96 Z1450 96),Z4940,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2184 u110 110),Z5990,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u119 Z3251 119),(R (R Z7082 u18 18) u82 82),(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨Z601,Z4314,Z601,Z601⟩,⟨(R u32 Z1630 32),Z5138,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2401,Z6255,Z2401,Z2401⟩,⟨Z3456,(R Z7246 u89 89),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3721,(R (R (R Z7495 u18 18) u82 82) u116 116),(R u1 Z91 1)⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z4582,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R Z1892 u33 33) u53 53),Z5304,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u119 (R Z2835 u115 115) 119),(R Z6608 u116 116),(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩⟩,⟨⟨Z297,Z4010,(R Z7600 u118 118),Z297⟩,⟨(R (R Z1355 u82 82) u89 89),Z4777,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u48 Z2045 48),(R Z5740 u107 107),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3088,Z6808,Z3088,Z3088⟩⟩,⟨⟨Z491,Z4182,(R Z7784 u116 116),Z491⟩,⟨(R (R Z1515 u77 77) u89 89),(R Z4985 u107 107),(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨Z2242,(R Z6058 u89 89),Z2242,Z2242⟩,⟨Z3319,(R (R Z7123 u89 89) u118 118),Z3319,Z3319⟩⟩,⟨⟨(R u13 Z676 13),Z4374,(R u13 Z676 13),(R u13 Z676 13)⟩,⟨(R u96 Z1653 96),Z5185,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2456 48),(R (R (R Z6359 u18 18) u82 82) u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3524,(R (R Z7278 u116 116) u118 118),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z159,Z3828,(R (R (R Z7525 u18 18) u82 82) u116 116),Z159⟩,⟨(R u21 Z1159 21),Z4646,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z1924,Z5414,Z1924,Z1924⟩,⟨(R u113 Z2936 113),(R (R Z6656 u116 116) u118 118),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z335,Z4052,(R Z7620 u116 116),Z335⟩,⟨Z1377,Z4900,Z1377,Z1377⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5813,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3134,Z6907,Z3134,Z3134⟩⟩,⟨⟨Z517,Z4222,Z517,Z517⟩,⟨(R u96 Z1547 96),Z5058,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2287 112),Z6120,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3352,(R Z7177 u89 89),Z3352,Z3352⟩⟩,⟨⟨(R u13 Z740 13),Z4432,(R u13 Z740 13),(R u13 Z740 13)⟩,⟨(R (R Z1735 u33 33) u50 50),Z5208,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2481 112),(R (R Z6393 u18 18) u82 82),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3564,(R Z7321 u89 89),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3868,(R (R Z7544 u18 18) u82 82),(R Z188 u67 67)⟩,⟨(R u32 Z1212 32),Z4714,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R Z1976 u110 110) u118 118),Z5505,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2989,(R Z6725 u116 116),Z2989,Z2989⟩⟩,⟨⟨Z375,Z4086,(R Z7703 u89 89),Z375⟩,⟨(R Z1412 u89 89),Z4923,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2145,Z5871,Z2145,Z2145⟩,⟨Z3167,(R (R Z6987 u89 89) u118 118),Z3167,Z3167⟩⟩,⟨⟨(R Z559 u67 67),Z4270,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1579 32),Z5078,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2338,Z6194,Z2338,Z2338⟩,⟨Z3428,(R (R Z7214 u18 18) u82 82),Z3428,Z3428⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4478,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u51 Z1773 51),(R Z5241 u107 107),(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R (R u113 Z2521 113) u115 115),(R Z6501 u89 89),(R (R u113 Z2521 113) u115 115),(R (R u113 Z2521 113) u115 115)⟩,⟨Z3641,(R Z7352 u89 89),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3688,Z7382,(R u1 Z39 1)⟩,⟨(R Z1015 u18 18),Z4542,(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨Z1851,Z5268,Z1851,Z1851⟩,⟨Z2750,Z6573,Z2750,Z2750⟩⟩,⟨⟨Z283,Z3976,(R Z7581 u89 89),Z283⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4758,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u119 Z2020 119),Z5704,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R Z3047 u115 115),(R (R Z6793 u18 18) u82 82),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z470,Z4138,Z7747,Z470⟩,⟨(R u96 Z1457 96),Z4955,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2193,(R Z6006 u116 116),Z2193,Z2193⟩,⟨Z3260,(R (R Z7087 u18 18) u82 82),Z3260,Z3260⟩⟩,⟨⟨Z613,Z4330,Z613,Z613⟩,⟨(R u32 Z1639 32),Z5143,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2406 48),Z6265,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3465,Z7250,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3756,(R (R Z7500 u18 18) u82 82),(R u1 Z101 1)⟩,⟨(R u21 Z1099 21),Z4594,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1899,Z5312,Z1899,Z1899⟩,⟨Z2840,Z6618,Z2840,Z2840⟩⟩,⟨⟨Z308,Z4018,Z7605,Z308⟩,⟨(R Z1359 u82 82),Z4802,(R Z1359 u82 82),(R Z1359 u82 82)⟩,⟨(R u112 Z2058 112),Z5746,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3101,Z6816,Z3101,Z3101⟩⟩,⟨⟨Z498,Z4196,Z7801,Z498⟩,⟨Z1519,Z5002,Z1519,Z1519⟩,⟨(R u48 Z2249 48),Z6074,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3323,Z7143,Z3323,Z3323⟩⟩,⟨⟨Z697,Z4386,Z697,Z697⟩,⟨(R u96 Z1657 96),Z5192,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2462 48),(R (R Z6365 u18 18) u82 82),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3531,Z7291,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z163,Z3832,(R (R Z7530 u18 18) u82 82),Z163⟩,⟨(R u119 Z1181 119),Z4670,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1931,Z5436,Z1931,Z1931⟩,⟨Z2962,(R Z6668 u116 116),Z2962,Z2962⟩⟩,⟨⟨Z346,Z4060,Z7630,Z346⟩,⟨Z1385,Z4906,Z1385,Z1385⟩,⟨Z2128,Z5837,Z2128,Z2128⟩,⟨Z3145,(R (R Z6949 u18 18) u82 82),Z3145,Z3145⟩⟩,⟨⟨Z529,Z4234,Z529,Z529⟩,⟨(R u96 Z1557 96),Z5063,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u13 Z2305 13),Z6137,(R u13 Z2305 13),(R u13 Z2305 13)⟩,⟨Z3388,Z7185,Z3388,Z3388⟩⟩,⟨⟨Z768,Z4442,Z768,Z768⟩,⟨Z1750,Z5214,Z1750,Z1750⟩,⟨(R u112 Z2485 112),Z6417,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3579,(R Z7326 u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3872,(R (R Z7549 u18 18) u82 82),(R u65 Z221 65)⟩,⟨(R u32 Z1219 32),Z4730,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z1998 u55 55),Z5537,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨Z2994,(R (R Z6734 u18 18) u82 82),Z2994,Z2994⟩⟩,⟨⟨Z380,Z4094,(R Z7710 u89 89),Z380⟩,⟨(R u32 Z1419 32),Z4927,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2158,Z5926,Z2158,Z2158⟩,⟨Z3184,(R Z7029 u118 118),Z3184,Z3184⟩⟩,⟨⟨(R (R Z564 u67 67) u107 107),Z4278,(R (R Z564 u67 67) u107 107),(R (R Z564 u67 67) u107 107)⟩,⟨(R u96 Z1599 96),Z5093,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R (R Z2345 u77 77) u110 110),Z6206,(R (R Z2345 u77 77) u110 110),(R (R Z2345 u77 77) u110 110)⟩,⟨Z3436,Z7219,Z3436,Z3436⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4492 u107 107),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u51 Z1785 51),Z5251,(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u51 (R u49 Z2578 49) 51),(R Z6528 u89 89),(R u51 (R u49 Z2578 49) 51),(R u51 (R u49 Z2578 49) 51)⟩,⟨Z3649,(R Z7356 u116 116),Z3649,Z3649⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34009 ok34009)
