import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s38712 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3539313) (lf 1062960569982205972) (lf 286731)) (node (lf 90673421238059478307602444) (lf 1135020364117164099) (lf 9224281872839343685702) (lf 90673421238059478307602444)) (node (lf 7583965263) (lf 8855364995867386429492) (lf 7583965263) (lf 7583965263)) (node (lf 1117028513516011702) (lf 115459526344786) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 96217938911371) (lf 1080943082922860560) (lf 1098993765584617494) (lf 96217938911371)) (node (lf 134153036538020) (lf 6420178589958019465240) (lf 134153036538020) (lf 134153036538020)) (node (lf 16711885015) (lf 9372081032898448162936) (lf 16711885015) (lf 16711885015)) (node (lf 1153060609606975676) (lf 738665109035188232) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 32437673615371) (lf 819744752982736926) (lf 9076545771971115532324) (lf 32437673615371)) (node (lf 8389107765) (lf 9371783744745506291740) (lf 8389107765) (lf 8389107765)) (node (lf 1056849) (lf 91270269943828) (lf 1056849) (lf 1056849)) (node (lf 3162391) (lf 8707610877302113878028) (lf 3162391) (lf 3162391))) (node (node (lf 270365) (lf 1080959579020197934) (lf 16375513138) (lf 270365)) (node (lf 1468216364308684866) (lf 963862685005971496) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 69826572574799) (lf 1157560355305472038) (lf 69826572574799) (lf 69826572574799)) (node (lf 3506497) (lf 7748524301755060109326) (lf 3506497) (lf 3506497)))) (node (node (node (lf 92369178460297) (lf 3539321) (lf 1098962979258581014) (lf 92369178460297)) (node (lf 61026049777679) (lf 1117024657037197347) (lf 8707908148962381332554) (lf 61026049777679)) (node (lf 14698602707) (lf 8855364999165921312826) (lf 14698602707) (lf 14698602707)) (node (lf 136905641238745) (lf 135247849963553) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 79724190736521) (lf 83567716098072) (lf 9224110711864247484442) (lf 79724190736521)) (node (lf 135252682408119) (lf 8043618169236979400728) (lf 135252682408119) (lf 135252682408119)) (node (lf 104576584816600607743361050) (lf 1098966828892192776) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 9445881521099733975230) (lf 9127215112) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 120407194820755) (lf 810740302842593320) (lf 7453376408669798318116) (lf 120407194820755)) (node (lf 4228341807) (lf 8043537107742221467678) (lf 4228341807) (lf 4228341807)) (node (lf 1925283) (lf 137449758998548) (lf 1925283) (lf 1925283)) (node (lf 3440925) (lf 9224263826554996965388) (lf 3440925) (lf 3440925))) (node (node (lf 1315075283132653602) (lf 1116991674574110772) (lf 135253487173706) (lf 1315075283132653602)) (node (lf 50033081278475) (lf 8043591158634331406380) (lf 50033081278475) (lf 50033081278475)) (node (lf 111225898279994892218925104) (lf 15839010924) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3244363) (lf 84664140349460) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13624270987) (lf 3441023) (lf 1098969576328445974) (lf 13624270987)) (node (lf 3288702993) (lf 1144052852273938499) (lf 3288702993) (lf 3288702993)) (node (lf 48934106587159) (lf 1117005965339246664) (lf 48934106587159) (lf 48934106587159)) (node (lf 13946306041455445884986) (lf 78074452492296) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 1243022086335823893) (lf 774708756574732316) (lf 135250265948186) (lf 1243022086335823893)) (node (lf 12416639145) (lf 6862900449926877265948) (lf 12416639145) (lf 12416639145)) (node (lf 8389369947) (lf 1157536164304470028) (lf 8389369947) (lf 8389369947)) (node (lf 3252619) (lf 8560181037701221892104) (lf 3252619) (lf 3252619))) (node (node (lf 85837127663781805736280076) (lf 783720904101576748) (lf 111061815083046) (lf 85837127663781805736280076)) (node (lf 12819226783) (lf 7600878300367170224158) (lf 12819226783) (lf 12819226783)) (node (lf 136355549880488) (lf 141303619682326) (lf 136355549880488) (lf 136355549880488)) (node (lf 3162407) (lf 78068681195534) (lf 3162407) (lf 3162407))) (node (node (lf 100066833784994) (lf 927843788759089210) (lf 137454792163436) (lf 100066833784994)) (node (lf 15906513099) (lf 819750794525327406) (lf 15906513099) (lf 15906513099)) (node (lf 204517485248629) (lf 141302814277682) (lf 204517485248629) (lf 204517485248629)) (node (lf 3318163) (lf 11006148628) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1171471) (lf 774708755769425936) (lf 127550328553494) (lf 1171471)) (node (lf 1378131176279400482) (lf 9371720687753653223440) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 135804116164807) (lf 9372081009808703979598) (lf 135804116164807) (lf 135804116164807)) (node (lf 9298289549712696230074) (lf 1125974681820758024) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 84628054252200188107210772) (lf 1080949679992365084) (lf 9224281848650087874586) (lf 84628054252200188107210772)) (node (lf 11585104751533025091610) (lf 6862972507520915324956) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 17114587355) (lf 9530515470) (lf 17114587355) (lf 17114587355)) (node (lf 3293449) (lf 9395404812) (lf 3293449) (lf 3293449))) (node (node (lf 52231030431767) (lf 1080958479508570156) (lf 7748542329347709157414) (lf 52231030431767)) (node (lf 1548473) (lf 8043744273325080887326) (lf 1548473) (lf 1548473)) (node (lf 1639378441600868458) (lf 11007172644) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3162419) (lf 747675610851360782) (lf 3162419) (lf 3162419))) (node (node (lf 128104447402121) (lf 131948912115747) (lf 1098989367538040882) (lf 128104447402121)) (node (lf 100949364644900102929432590) (lf 9298086850338686091310) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826975031351) (lf 1107994370789785670) (lf 69826975031351) (lf 69826975031351)) (node (lf 3228009) (lf 16509747220) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 1335435) (lf 3342709) (lf 115456103563284) (lf 1335435)) (node (lf 103915460010125) (lf 981902377450422358) (lf 8707908146763358076998) (lf 103915460010125)) (node (lf 7583965201) (lf 9298140896832749518900) (lf 7583965201) (lf 7583965201)) (node (lf 66528440393833) (lf 1157560358258262098) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 783713206245908618) (lf 1134986279256612880) (lf 1099008059235991574) (lf 783713206245908618)) (node (lf 31339772698647) (lf 7895918115857467949080) (lf 31339772698647) (lf 31339772698647)) (node (lf 16711884953) (lf 1157502079175065608) (lf 16711884953) (lf 16711884953)) (node (lf 69827243729007) (lf 8560027915313891016712) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 10404224882845128286218) (lf 927831144039825438) (lf 115459727441956) (lf 10404224882845128286218)) (node (lf 12685107381) (lf 9371873816738053865500) (lf 12685107381) (lf 12685107381)) (node (lf 2105567) (lf 10804936724) (lf 2105567) (lf 2105567)) (node (lf 3326231) (lf 115458116829196) (lf 3326231) (lf 3326231))) (node (node (lf 1319069) (lf 1144009971319816227) (lf 115462009143366) (lf 1319069)) (node (lf 1687751) (lf 9298140890235679752232) (lf 1687751) (lf 1687751)) (node (lf 61030076637231) (lf 13288128545) (lf 61030076637231) (lf 61030076637231)) (node (lf 3211591) (lf 9224263827654508593166) (lf 3211591) (lf 3211591)))) (node (node (node (lf 92369178460297) (lf 3277179) (lf 90163309215766) (lf 92369178460297)) (node (lf 855780697969049742) (lf 1135039058432458864) (lf 1062960570116702282) (lf 855780697969049742)) (node (lf 14698569875) (lf 9298122885732774887482) (lf 14698569875) (lf 14698569875)) (node (lf 9445854497302812360888) (lf 1157560360539963508) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 114908697059465) (lf 981874339165716504) (lf 7453232287984164061210) (lf 114908697059465)) (node (lf 1515577) (lf 7896134288639582126104) (lf 1515577) (lf 1515577)) (node (lf 138003676356811) (lf 1157562552315494408) (lf 138003676356811) (lf 138003676356811)) (node (lf 1056895) (lf 127552476479496) (lf 1056895) (lf 1056895))) (node (node (lf 8043618172539944263826) (lf 92363809120296) (lf 9076689887159191650340) (lf 8043618172539944263826)) (node (lf 4228309023) (lf 8043555122140730982430) (lf 4228309023) (lf 4228309023)) (node (lf 66528037642313) (lf 270358) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359007) (lf 9002920912068589207564) (lf 3359007) (lf 3359007))) (node (node (lf 810742502202319010) (lf 100066497462326) (lf 14093762642) (lf 810742502202319010)) (node (lf 12175256455500754599946) (lf 7896026213243641315372) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1153054011597586608) (lf 2105454) (lf 1153054011597586608) (lf 1153054011597586608)) (node (lf 3359055) (lf 3355623444) (lf 3359055) (lf 3359055)))) (node (node (node (lf 15944059559947) (lf 94568939282476) (lf 13288128534) (lf 15944059559947)) (node (lf 7583703057) (lf 5829873768000938803216) (lf 7583703057) (lf 7583703057)) (node (lf 65426781003799) (lf 1135039055815114824) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204713140443) (lf 639585921259388936) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 30238650343447) (lf 819744752848519196) (lf 1062934181702942746) (lf 30238650343447)) (node (lf 12416622745) (lf 8043492070646436053020) (lf 12416622745) (lf 12416622745)) (node (lf 6376087639) (lf 141296640311308) (lf 6376087639) (lf 6376087639)) (node (lf 3318163) (lf 9002920909869565952008) (lf 3318163) (lf 3318163))) (node (node (lf 103364831715482) (lf 819749701120606252) (lf 11140972582) (lf 103364831715482)) (node (lf 516153) (lf 7896044219945569435678) (lf 516153) (lf 516153)) (node (lf 7315742795) (lf 10805788698) (lf 7315742795) (lf 7315742795)) (node (lf 3309863) (lf 78072707727374) (lf 3309863) (lf 3309863))) (node (node (lf 22542605918217) (lf 981886984287633466) (lf 135256305746036) (lf 22542605918217)) (node (lf 15906463885) (lf 9150404811357684154414) (lf 15906463885) (lf 15906463885)) (node (lf 139104933028083) (lf 141303753916466) (lf 139104933028083) (lf 139104933028083)) (node (lf 3473761) (lf 11140382740) (lf 3473761) (lf 3473761)))) (node (node (node (lf 43432789811215) (lf 810737552788455440) (lf 135247849472022) (lf 43432789811215)) (node (lf 31339638579237) (lf 9371783738148436525072) (lf 31339638579237) (lf 31339638579237)) (node (lf 1108007568621101266) (lf 9150666042126304673878) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 68727329366109) (lf 74770146312200) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 101165808427144) (lf 1116978477548462108) (lf 9076843004048964386842) (lf 101165808427144)) (node (lf 137451705696443) (lf 6862999529118679597084) (lf 137451705696443) (lf 137451705696443)) (node (lf 14967038111) (lf 891801246435426318) (lf 14967038111) (lf 14967038111)) (node (lf 3211535) (lf 9395421196) (lf 3211535) (lf 3211535))) (node (node (lf 86441664369572614550765582) (lf 1144008874291871788) (lf 1044926380397887526) (lf 86441664369572614550765582)) (node (lf 1515697) (lf 9371927861033094037534) (lf 1515697) (lf 1515697)) (node (lf 16175177963) (lf 945846092506480676) (lf 16175177963) (lf 16175177963)) (node (lf 3326259) (lf 115458251046926) (lf 3326259) (lf 3326259))) (node (node (lf 128105521160329) (lf 136347495497795) (lf 1108013059601662002) (lf 128105521160329)) (node (lf 122609439695047) (lf 9150566940944269787182) (lf 122609439695047) (lf 122609439695047)) (node (lf 1684415537855774774) (lf 1157554860163170378) (lf 1684415537855774774) (lf 1684415537855774774)) (node (lf 3244397) (lf 115454224252948) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 22541666230281) (lf 3309943) (lf 135247849963540) (lf 22541666230281)) (node (lf 1062952877965025444) (lf 1144031964036055126) (lf 1062958371093446726) (lf 1062952877965025444)) (node (lf 1974481) (lf 9297996782744185028662) (lf 1974481) (lf 1974481)) (node (lf 113643749955258445145505848) (lf 1126027460996972648) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 927837191354310794) (lf 734173610880778264) (lf 137447141654550) (lf 927837191354310794)) (node (lf 65424633258023) (lf 8043555118842196099096) (lf 65424633258023) (lf 65424633258023)) (node (lf 52232909840411) (lf 17248092168) (lf 52232909840411) (lf 52232909840411)) (node (lf 115457138711704186634616894) (lf 91268592222216) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 102815008792731) (lf 1080953531370700830) (lf 134151425392676) (lf 102815008792731)) (node (lf 12685058221) (lf 8855419025868775440412) (lf 12685058221) (lf 12685058221)) (node (lf 1777825) (lf 115459526115348) (lf 1777825) (lf 1777825)) (node (lf 3473689) (lf 134149814779916) (lf 3473689) (lf 3473689))) (node (node (lf 303139) (lf 819754092724666420) (lf 134153707094086) (lf 303139)) (node (lf 57729259986953) (lf 9298275998224501112872) (lf 57729259986953) (lf 57729259986953)) (node (lf 13503584177088541343790) (lf 13557309514) (lf 13503584177088541343790) (lf 13503584177088541343790)) (node (lf 3342663) (lf 9076707889463073259534) (lf 3342663) (lf 3342663)))) (node (node (node (lf 5033271307) (lf 3391869) (lf 1098968476816801814) (lf 5033271307)) (node (lf 855780697969049742) (lf 1144046255204073539) (lf 1107996566927294538) (lf 855780697969049742)) (node (lf 1089990970954113170) (lf 9298140900131284402234) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 2056315) (lf 6051162634893771505672) (lf 2056315) (lf 2056315))) (node (node (lf 6493974569610265067656) (lf 1116976278525206552) (lf 10335174682) (lf 6493974569610265067656)) (node (lf 8120639543) (lf 9372026936926361485336) (lf 8120639543) (lf 8120639543)) (node (lf 120410684874907) (lf 725164211797442572) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105599) (lf 135249057988616) (lf 2105599) (lf 2105599))) (node (node (lf 1286173) (lf 981877088682983464) (lf 9076743930354720194596) (lf 1286173)) (node (lf 8523341855) (lf 783713201413275678) (lf 8523341855) (lf 8523341855)) (node (lf 1621361844068098088) (lf 10804936726) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3490079) (lf 891790796242714638) (lf 3490079) (lf 3490079))) (node (node (lf 1368103) (lf 981884785264377910) (lf 129757942218856) (lf 1368103)) (node (lf 14698537163) (lf 9371873825534146887724) (lf 14698537163) (lf 14698537163)) (node (lf 16577896691) (lf 17248993398) (lf 16577896691) (lf 16577896691)) (node (lf 3227987) (lf 135247849242644) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1206988891270258698) (lf 684626310546522128) (lf 15838576662) (lf 1206988891270258698)) (node (lf 16174686383) (lf 9371648630159615164432) (lf 16174686383) (lf 16174686383)) (node (lf 103366625961301253300994070) (lf 8855401038958056620110) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 139105067032763) (lf 747672307484491784) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1252030385236410391) (lf 85766739091484) (lf 7453376403172240179226) (lf 1252030385236410391)) (node (lf 16711622809) (lf 9371657643955939688476) (lf 16711622809) (lf 16711622809)) (node (lf 6376054863) (lf 88520215658510) (lf 6376054863) (lf 6376054863)) (node (lf 3449251) (lf 1044909887723470856) (lf 3449251) (lf 3449251))) (node (node (lf 17044242358287) (lf 94568939323436) (lf 891803990382493734) (lf 17044242358287)) (node (lf 466993) (lf 9297996769550045495326) (lf 466993) (lf 466993)) (node (lf 13355992209000642732106) (lf 909815645750247450) (lf 13355992209000642732106) (lf 13355992209000642732106)) (node (lf 3506473) (lf 90169483231246) (lf 3506473) (lf 3506473))) (node (node (lf 57727649128485) (lf 1135009371618508858) (lf 945864778902454322) (lf 57727649128485)) (node (lf 1941645) (lf 9371783754641110941742) (lf 1941645) (lf 1941645)) (node (lf 139104933028021) (lf 909835985037639750) (lf 139104933028021) (lf 139104933028021)) (node (lf 3162467) (lf 409620) (lf 3162467) (lf 3162467)))) (node (node (node (lf 43433863536651) (lf 79169669324816) (lf 1107994367903711254) (lf 43433863536651)) (node (lf 64324987412501) (lf 9372026932528314974224) (lf 64324987412501) (lf 64324987412501)) (node (lf 1777753) (lf 9150666044325327929434) (lf 1777753) (lf 1777753)) (node (lf 114852675792889672658288700) (lf 1107960283042856968) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 972878685320454280) (lf 1144003926019784732) (lf 9076897047244492931098) (lf 972878685320454280)) (node (lf 137451705688218) (lf 7896026204447548293148) (lf 137451705688218) (lf 137451705688218)) (node (lf 9371950412022486253726) (lf 1062938032275816462) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3440913) (lf 9002704739286475030540) (lf 3440913) (lf 3440913))) (node (node (lf 122608365592719) (lf 837765199141748782) (lf 9076897053841562697766) (lf 122608365592719)) (node (lf 2105521) (lf 8855211866882985787432) (lf 2105521) (lf 2105521)) (node (lf 15906726061) (lf 17248337958) (lf 15906726061) (lf 15906726061)) (node (lf 3473723) (lf 134149948997646) (lf 3473723) (lf 3473723))) (node (node (lf 8560118005452542083208) (lf 963883580894396494) (lf 137447141654578) (lf 8560118005452542083208)) (node (lf 999913480378728646) (lf 9298239972726016966702) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 140204444672215) (lf 141300801060938) (lf 140204444672215) (lf 140204444672215)) (node (lf 3285391) (lf 909835981346619412) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1188972293469110281) (lf 3424633) (lf 891797393312530454) (lf 1188972293469110281)) (node (lf 8707709976289488437388) (lf 1135026963804553306) (lf 1107994367904038982) (lf 8707709976289488437388)) (node (lf 1522266157846519874) (lf 9150666024534118629430) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 136905775554745) (lf 1108015261510713452) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 44531361882121) (lf 810737553325326360) (lf 90170288537626) (lf 44531361882121)) (node (lf 93696104730989123407757334) (lf 7600869289869380583448) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 67626072629275) (lf 945844441561317384) (lf 67626072629275) (lf 67626072629275)) (node (lf 140204578889919) (lf 8560036922513145774088) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 102814874558603) (lf 1144003926154002462) (lf 945846087204618276) (lf 102814874558603)) (node (lf 16980091053) (lf 9372026939125384740892) (lf 16980091053) (lf 16980091053)) (node (lf 876611) (lf 134151224066068) (lf 876611) (lf 876611)) (node (lf 3277083) (lf 7453376395475658784780) (lf 3277083) (lf 3277083))) (node (node (lf 1368227) (lf 927840490224205876) (lf 127556905664586) (lf 1368227)) (node (lf 99135754527527676485877768) (lf 6862999537914772619308) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 62129722499121) (lf 17248698450) (lf 62129722499121) (lf 62129722499121)) (node (lf 3490121) (lf 1062927584767868942) (lf 3490121) (lf 3490121)))) (node (node (node (lf 9597722763) (lf 3539325) (lf 891803990382395414) (lf 9597722763)) (node (lf 3288719401) (lf 1144050653250650147) (lf 1108013059601711208) (lf 3288719401)) (node (lf 2007257) (lf 9298276008120105762874) (lf 2007257) (lf 2007257)) (node (lf 69827243630651) (lf 8559919828922833928200) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 7674638256168252833928) (lf 1143997876692082712) (lf 127553684439066) (lf 7674638256168252833928)) (node (lf 3825541145) (lf 6346391615862070296604) (lf 3825541145) (lf 3825541145)) (node (lf 999919527894007962) (lf 17248124940) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162371) (lf 74774173073416) (lf 3162371) (lf 3162371))) (node (node (lf 33537051025421) (lf 1116985074618228776) (lf 9003074047650059616292) (lf 33537051025421)) (node (lf 17114325179) (lf 6862999530218191224862) (lf 17114325179) (lf 17114325179)) (node (lf 16644964585) (lf 141302814277654) (lf 16644964585) (lf 16644964585)) (node (lf 3227941) (lf 1098956382188765198) (lf 3227941) (lf 3227941))) (node (node (lf 1324087980348203042) (lf 1144014371850010678) (lf 137454523727976) (lf 1324087980348203042)) (node (lf 14698504331) (lf 9372026947921477763116) (lf 14698504331) (lf 14698504331)) (node (lf 16577880275) (lf 108862456250418) (lf 16577880275) (lf 16577880275)) (node (lf 3359063) (lf 1098962979258581012) (lf 3359063) (lf 3359063)))) (node (node (node (lf 10537279629) (lf 734173610343907344) (lf 16778215446) (lf 10537279629)) (node (lf 11879653521) (lf 8043492064049366286352) (lf 11879653521) (lf 11879653521)) (node (lf 135804250415315) (lf 9150666037728258162766) (lf 135804250415315) (lf 135804250415315)) (node (lf 9372081034555501134042) (lf 945830694041583624) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 1253401) (lf 963859940924637212) (lf 891797395997245466) (lf 1253401)) (node (lf 34638576115739) (lf 6862963500321660567580) (lf 34638576115739) (lf 34638576115739)) (node (lf 6375989279) (lf 738668412871671822) (lf 6375989279) (lf 6375989279)) (node (lf 3383707) (lf 78074720927756) (lf 3383707) (lf 3383707))) (node (node (lf 52228882915343) (lf 963864889196724268) (lf 1098969576328544294) (lf 52228882915343)) (node (lf 1564857) (lf 1144001175227007006) (lf 1564857) (lf 1564857)) (node (lf 137454793089226) (lf 141297579835418) (lf 137454793089226) (lf 137454793089226)) (node (lf 3506477) (lf 91268994875406) (lf 3506477) (lf 3506477))) (node (node (lf 97318121824421) (lf 113254932742179) (lf 1107994367903711282) (lf 97318121824421)) (node (lf 43435743043599) (lf 1135002771931070510) (lf 43435743043599) (lf 43435743043599)) (node (lf 2023543) (lf 1157552660871446598) (lf 2023543) (lf 2023543)) (node (lf 3309923) (lf 15570108436) (lf 3309923) (lf 3309923)))) (node (node (node (lf 113809185431691) (lf 927820693310562320) (lf 1107996566926999574) (lf 113809185431691)) (node (lf 103366442524836) (lf 6715317487938654404632) (lf 103366442524836) (lf 103366442524836)) (node (lf 8120901705) (lf 9372063002007264231514) (lf 8120901705) (lf 8120901705)) (node (lf 139105067245757) (lf 9002704737087451774984) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 50029859676187) (lf 774706001822973982) (lf 747687701452734500) (lf 50029859676187)) (node (lf 4094124061) (lf 8043618171436002656284) (lf 4094124061) (lf 4094124061)) (node (lf 761937) (lf 1098956383061966862) (lf 761937) (lf 761937)) (node (lf 3178773) (lf 8707601870102859120652) (lf 3178773) (lf 3178773))) (node (node (lf 8191210140627843104910) (lf 927837185984978990) (lf 14093533234) (lf 8191210140627843104910)) (node (lf 614467) (lf 8043618178033072422952) (lf 614467) (lf 614467)) (node (lf 16980484269) (lf 1157540564095877158) (lf 16980484269) (lf 16980484269)) (node (lf 3375425) (lf 909805195020877838) (lf 3375425) (lf 3375425))) (node (node (lf 59926403915789) (lf 1080977171206242382) (lf 8560199086184591867974) (lf 59926403915789)) (node (lf 999913480378695822) (lf 9372080992216517935150) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 135805995245751) (lf 1157562556744679498) (lf 135805995245751) (lf 135805995245751)) (node (lf 3441009) (lf 1098987168514752532) (lf 3441009) (lf 3441009)))))) (node (node (node (node (node (lf 548875) (lf 3178869) (lf 111058056986644) (lf 548875)) (node (lf 97318390243469) (lf 1144027563506122787) (lf 8560235114981610897478) (lf 97318390243469)) (node (lf 5436465169) (lf 9150512901047276126260) (lf 5436465169) (lf 5436465169)) (node (lf 1144050661371592886) (lf 141301337931858) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 113810124955787) (lf 1116982327450206224) (lf 1108000964973576214) (lf 113810124955787)) (node (lf 1098981675520925860) (lf 6641539518842936737816) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14564384921) (lf 134151224172660) (lf 14564384921) (lf 14564384921)) (node (lf 1153060609606910140) (lf 7305649318299359805448) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 50029859659787) (lf 837759151492251678) (lf 11006263332) (lf 50029859659787)) (node (lf 4094009373) (lf 981870486714122268) (lf 4094009373) (lf 4094009373)) (node (lf 106390194915959185433296928) (lf 270356) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3211543) (lf 9395650572) (lf 3211543) (lf 3211543))) (node (node (lf 270361) (lf 1116988376039227438) (lf 16509747250) (lf 270361)) (node (lf 1468220762355195970) (lf 8855364989270316662824) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 69826572574767) (lf 1157562554328760358) (lf 69826572574767) (lf 69826572574767)) (node (lf 3522881) (lf 8560181040999756775438) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10201727113) (lf 3187075) (lf 1107970178647539734) (lf 10201727113)) (node (lf 11142328850567662002190) (lf 1117024659922944112) (lf 1044946171607187530) (lf 11142328850567662002190)) (node (lf 16309215443) (lf 9298086856935755857978) (lf 16309215443) (lf 16309215443)) (node (lf 136905641238713) (lf 141303753916526) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 97316511015053) (lf 927831143637172248) (lf 91269800181786) (lf 97316511015053)) (node (lf 135252279746726) (lf 8855274908481676066840) (lf 135252279746726) (lf 135252279746726)) (node (lf 122610245066955) (lf 1157559253780561928) (lf 122610245066955) (lf 122610245066955)) (node (lf 1153061709118423230) (lf 108860778528776) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 120409073901723) (lf 819747502097350696) (lf 7748524313849688014884) (lf 120409073901723)) (node (lf 4228341791) (lf 6641602572536254922782) (lf 4228341791) (lf 4228341791)) (node (lf 1990819) (lf 141304022384660) (lf 1990819) (lf 1990819)) (node (lf 3473693) (lf 7748542315054057996300) (lf 3473693) (lf 3473693))) (node (node (lf 1315079681179164706) (lf 1135006073083625524) (lf 137452510462026) (lf 1315079681179164706)) (node (lf 58829174300683) (lf 8855247897879028072492) (lf 58829174300683) (lf 58829174300683)) (node (lf 132507057856689) (lf 17248911468) (lf 132507057856689) (lf 132507057856689)) (node (lf 3260747) (lf 90162369576980) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13624369291) (lf 3473791) (lf 1107976775717404694) (lf 13624369291)) (node (lf 7583703085) (lf 7895891089861657165840) (lf 7583703085) (lf 7583703085)) (node (lf 52232641470535) (lf 1144027563506122824) (lf 52232641470535) (lf 52232641470535)) (node (lf 13946297033705294348346) (lf 7305550239107557474312) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 151734483877909) (lf 774704902311346204) (lf 137449289236506) (lf 151734483877909)) (node (lf 12416639129) (lf 711654507863588892) (lf 12416639129) (lf 12416639129)) (node (lf 6241869853) (lf 945844441829752844) (lf 6241869853) (lf 6241869853)) (node (lf 3260675) (lf 9224263824355973709832) (lf 3260675) (lf 3260675))) (node (node (lf 85837127663781805736230924) (lf 783720897659125804) (lf 115459861659686) (lf 85837127663781805736230924)) (node (lf 17114325167) (lf 8043600158137004769310) (lf 17114325167) (lf 17114325167)) (node (lf 1925227) (lf 141303753916438) (lf 1925227) (lf 1925227)) (node (lf 3211559) (lf 891790796242731022) (lf 3211559) (lf 3211559))) (node (node (lf 100067236438178) (lf 927843783054745658) (lf 16375513198) (lf 100067236438178)) (node (lf 14027415693) (lf 7600878309163263246382) (lf 14027415693) (lf 14027415693)) (node (lf 1675407239156768820) (lf 10805428274) (lf 1675407239156768820) (lf 1675407239156768820)) (node (lf 3375457) (lf 891802890870751252) (lf 3375457) (lf 3375457)))) (node (node (node (lf 17043571204107) (lf 774698305241579536) (lf 129749620244502) (lf 17043571204107)) (node (lf 1378133375302656034) (lf 6715398548333900709904) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 135804653068487) (lf 8855419057754612645974) (lf 135804653068487) (lf 135804653068487)) (node (lf 9372076526007534436538) (lf 738665108095549448) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 84628054252200188107210760) (lf 1080953531236483100) (lf 9076743924857162055706) (lf 84628054252200188107210760)) (node (lf 138001394393243) (lf 7600842270470639566876) (lf 138001394393243) (lf 138001394393243)) (node (lf 14967070879) (lf 17248141326) (lf 14967070879) (lf 14967070879)) (node (lf 3326217) (lf 76969169551372) (lf 3326217) (lf 3326217))) (node (node (lf 86440483642843358226989070) (lf 1116987276527599660) (lf 9224281855247157641254) (lf 86440483642843358226989070)) (node (lf 1548465) (lf 8855419026968287068190) (lf 1548465) (lf 1548465)) (node (lf 1639371844329750572) (lf 17248321572) (lf 1639371844329750572) (lf 1639371844329750572)) (node (lf 3195187) (lf 9529868302) (lf 3195187) (lf 3195187))) (node (node (lf 128105521160357) (lf 131952334995528) (lf 1108000964973576242) (lf 128105521160357)) (node (lf 114912858300615) (lf 9150548926545760272430) (lf 114912858300615) (lf 114912858300615)) (node (lf 1684415537923154006) (lf 945866983227408458) (lf 1684415537923154006) (lf 1684415537923154006)) (node (lf 3309929) (lf 16778215444) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1335443) (lf 3211639) (lf 1098993765584617492) (lf 1335443)) (node (lf 130304812884133) (lf 1080981569252753494) (lf 1044943972583931974) (lf 130304812884133)) (node (lf 1712335) (lf 9371927873127721943092) (lf 1712335) (lf 1712335)) (node (lf 66528306077753) (lf 1157562557281550418) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 927828394321764490) (lf 1143993478645309456) (lf 1126029657402867734) (lf 927828394321764490)) (node (lf 65424767508503) (lf 8043492068447412797464) (lf 65424767508503) (lf 65424767508503)) (node (lf 1794139) (lf 725157614459142152) (lf 1794139) (lf 1794139)) (node (lf 69827243663423) (lf 738665113061720072) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 10404368998033204142090) (lf 927828389891956766) (lf 127554355527716) (lf 10404368998033204142090)) (node (lf 12685107373) (lf 8043744272225569259548) (lf 12685107373) (lf 12685107373)) (node (lf 1826977) (lf 17247387668) (lf 1826977) (lf 1826977)) (node (lf 3375385) (lf 127552744914956) (lf 3375385) (lf 3375385))) (node (node (lf 1319065) (lf 1144009973803499566) (lf 127556637229126) (lf 1319065)) (node (lf 1753287) (lf 9371927866530652176424) (lf 1753287) (lf 1753287)) (node (lf 69826438094895) (lf 13288874054) (lf 69826438094895) (lf 69826438094895)) (node (lf 3227975) (lf 7748542316153569624078) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1138699) (lf 3309947) (lf 891802890870751254) (lf 1138699)) (node (lf 104465417232550) (lf 1135039055815114819) (lf 9076861044835752968266) (lf 104465417232550)) (node (lf 16309182611) (lf 9371909862027747311674) (lf 16309182611) (lf 16309182611)) (node (lf 9445854497302812229816) (lf 1126035157578367094) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 97316510998665) (lf 981868287690825752) (lf 7748380193164053757978) (lf 97316510998665)) (node (lf 3825655861) (lf 9371909843336049639448) (lf 3825655861) (lf 3825655861)) (node (lf 122610245001371) (lf 725157614727577612) (lf 122610245001371) (lf 122610245001371)) (node (lf 1056893) (lf 129751499767816) (lf 1056893) (lf 1056893))) (node (node (lf 8043618172539944263818) (lf 927833887449874467) (lf 7748542328248197529636) (lf 8043618172539944263818)) (node (lf 8523341879) (lf 9371720695450234617886) (lf 8523341879) (lf 8523341879)) (node (lf 66528037642281) (lf 1318934) (lf 66528037642281) (lf 66528037642281)) (node (lf 3408159) (lf 9076842996352382992396) (lf 3408159) (lf 3408159))) (node (node (lf 94569275629730) (lf 927841589735833654) (lf 134154512400466) (lf 94569275629730)) (node (lf 12175328513094792527882) (lf 8043618180232095678508) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1153054011597390000) (lf 16375881844) (lf 1153054011597390000) (lf 1153054011597390000)) (node (lf 3539279) (lf 111055640641556) (lf 3539279) (lf 3539279)))) (node (node (node (lf 24740957888523) (lf 100066497421366) (lf 13556596758) (lf 24740957888523)) (node (lf 11879702701) (lf 6420169578360718196752) (lf 11879702701) (lf 11879702701)) (node (lf 65427317907479) (lf 1144046255204073544) (lf 65427317907479) (lf 65427317907479)) (node (lf 140204713140411) (lf 9224011622776840503304) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 47830836387863) (lf 819740898585133084) (lf 1098962979258777626) (lf 47830836387863)) (node (lf 16711622837) (lf 8855148809891132719132) (lf 16711622837) (lf 16711622837)) (node (lf 6376087631) (lf 1107974028415385612) (lf 6376087631) (lf 6376087631)) (node (lf 3326211) (lf 9076707886164538376200) (lf 3326211) (lf 3326211))) (node (node (lf 846764701413228684) (lf 837764099630121004) (lf 134151559610406) (lf 846764701413228684)) (node (lf 516145) (lf 8043618172535514284062) (lf 516145) (lf 516145)) (node (lf 8255299691) (lf 17248239642) (lf 8255299691) (lf 8255299691)) (node (lf 3326247) (lf 1107963581577740302) (lf 3326247) (lf 3326247))) (node (node (lf 57727112241189) (lf 981886979388497978) (lf 137455329034356) (lf 57727112241189)) (node (lf 1941713) (lf 9297978763947629002798) (lf 1941713) (lf 1941713)) (node (lf 16980549875) (lf 141304022384690) (lf 16980549875) (lf 16980549875)) (node (lf 3490145) (lf 945847186716147732) (lf 3490145) (lf 3490145)))) (node (node (node (lf 43433863553039) (lf 819744752043212816) (lf 137447141163030) (lf 43433863553039)) (node (lf 33538661834789) (lf 927820693310603280) (lf 33538661834789) (lf 33538661834789)) (node (lf 1108004270019068102) (lf 9372026971011221946454) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 68727329366077) (lf 891787497707847688) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 118757994471560) (lf 1134996726765027356) (lf 9224416956638909235226) (lf 118757994471560)) (node (lf 1126004373065261210) (lf 7600869292068403839004) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 17114587343) (lf 909815644944941070) (lf 17114587343) (lf 17114587343)) (node (lf 3244303) (lf 909804095509020684) (lf 3244303) (lf 3244303))) (node (node (lf 105014032031887) (lf 1144008871808360492) (lf 9076843010646034153510) (lf 105014032031887)) (node (lf 1515681) (lf 9150666011339979096094) (lf 1515681) (lf 1515681)) (node (lf 132507057873069) (lf 1098968479837356068) (lf 132507057873069) (lf 132507057873069)) (node (lf 3359031) (lf 127552879132686) (lf 3359031) (lf 3359031))) (node (node (lf 6789194545579406164104) (lf 138549404860488) (lf 129749754937394) (lf 6789194545579406164104)) (node (lf 113813078204559) (lf 9298140893534214635566) (lf 113813078204559) (lf 113813078204559)) (node (lf 140204444672243) (lf 111058056986657) (lf 140204444672243) (lf 140204444672243)) (node (lf 3162479) (lf 127550328553492) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 40133852274697) (lf 3342711) (lf 747682203089190934) (lf 40133852274697)) (node (lf 1062946280693858444) (lf 1080983764853276707) (lf 9076861042636729712710) (lf 1062946280693858444)) (node (lf 1712273) (lf 1144014369366540342) (lf 1712273) (lf 1712273)) (node (lf 113643749955257345633878072) (lf 1157562558757945448) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1187857) (lf 756694357796782104) (lf 1108019656671526934) (lf 1187857)) (node (lf 65424633258007) (lf 9371720692151699734552) (lf 65424633258007) (lf 65424633258007)) (node (lf 67626072694859) (lf 141296371384328) (lf 67626072694859) (lf 67626072694859)) (node (lf 115457138711704186097745982) (lf 747672308289945608) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 120407194837147) (lf 1116982328389730334) (lf 135250937036836) (lf 120407194837147)) (node (lf 12685058205) (lf 9150566931048665137180) (lf 12685058205) (lf 12685058205)) (node (lf 2105553) (lf 141301337702420) (lf 2105553) (lf 2105553)) (node (lf 3490073) (lf 135249326424076) (lf 3490073) (lf 3490073))) (node (node (lf 319523) (lf 837768497676632116) (lf 135253218738246) (lf 319523)) (node (lf 12101532535098593321030) (lf 6641611587432091074604) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 13503584176538449985582) (lf 17248632906) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3408201) (lf 9224281842053018107918) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1812062219) (lf 3416479) (lf 1107975676205760534) (lf 1812062219)) (node (lf 104465350049934) (lf 1135043453861691427) (lf 9224471026222716846154) (lf 104465350049934)) (node (lf 1777875) (lf 9371927876426256826426) (lf 1777875) (lf 1777875)) (node (lf 69827377979483) (lf 6124949611188743929864) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 7674566190327676371080) (lf 1134996726496591896) (lf 108861986488346) (lf 7674566190327676371080)) (node (lf 3825639465) (lf 9372062965723380514840) (lf 3825639465) (lf 3825639465)) (node (lf 138003407855771) (lf 1157516373094875148) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105597) (lf 137448081276936) (lf 2105597) (lf 2105597))) (node (node (lf 15944730714125) (lf 1080956280485314600) (lf 9224317882944665042980) (lf 15944730714125)) (node (lf 12819325111) (lf 7600842271570151194654) (lf 12819325111) (lf 12819325111)) (node (lf 1621357445551554600) (lf 17247387670) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3522847) (lf 909805195020632078) (lf 3522847) (lf 3522847))) (node (node (lf 30239724216359) (lf 1080963977066709046) (lf 15570157672) (lf 30239724216359)) (node (lf 15772278987) (lf 9371909854331165917228) (lf 15772278987) (lf 15772278987)) (node (lf 16846332147) (lf 16778535034) (lf 16846332147) (lf 16846332147)) (node (lf 3277139) (lf 10334978068) (lf 3277139) (lf 3277139)))) (node (node (node (lf 9731940491) (lf 734170311808974864) (lf 901142) (lf 9731940491)) (node (lf 11879686313) (lf 6862900443329807499280) (lf 11879686313) (lf 11879686313)) (node (lf 103367511432038939215052822) (lf 9298122896727891165262) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140204578791611) (lf 9126969352) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 1252047977422454807) (lf 89620667236380) (lf 7748524308352129875994) (lf 1252047977422454807)) (node (lf 9150418326558640242840) (lf 6862945485923151052828) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 8523604055) (lf 88520215674894) (lf 8523604055) (lf 8523604055)) (node (lf 3482023) (lf 9003056017858387312648) (lf 3482023) (lf 3482023))) (node (node (lf 34636696870935) (lf 927836086473162787) (lf 945847186716246054) (lf 34636696870935)) (node (lf 1056817) (lf 9371783745845017919518) (lf 1056817) (lf 1056817)) (node (lf 16846266603) (lf 1157536165243994138) (lf 16846266603) (lf 16846266603)) (node (lf 3522857) (lf 738668407570071566) (lf 3522857) (lf 3522857))) (node (node (lf 57727112224777) (lf 1135009369000796218) (lf 1062958370958917682) (lf 57727112224777)) (node (lf 129756332376204) (lf 927837185985019950) (lf 129756332376204) (lf 129756332376204)) (node (lf 16712114357) (lf 1157536168196784198) (lf 16712114357) (lf 16712114357)) (node (lf 3195235) (lf 13288128532) (lf 3195235) (lf 3195235)))) (node (node (node (lf 43433863667727) (lf 89619861930000) (lf 1126008766681628694) (lf 43433863667727)) (node (lf 64324987297813) (lf 9372062961325334003728) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973401673) (lf 9298239996915272777818) (lf 5973401673) (lf 5973401673)) (node (lf 114852675792889672121417788) (lf 84671522357256) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1269787) (lf 1144000075715338268) (lf 9224470999834437779482) (lf 1269787)) (node (lf 1548349) (lf 8043600157037493141532) (lf 1548349) (lf 1548349)) (node (lf 778333) (lf 88520216395790) (lf 778333) (lf 778333)) (node (lf 3457297) (lf 90169349013516) (lf 3457297) (lf 3457297))) (node (node (lf 855771900802187406) (lf 95668450951214) (lf 9224480013630762303526) (lf 855771900802187406)) (node (lf 2105505) (lf 783718698971414568) (lf 2105505) (lf 2105505)) (node (lf 16980517101) (lf 141298384650278) (lf 16980517101) (lf 16980517101)) (node (lf 3506491) (lf 135249460641806) (lf 3506491) (lf 3506491))) (node (node (lf 8560118009301034123400) (lf 981897979403911246) (lf 1108019656671526962) (lf 8560118009301034123400)) (node (lf 8191291231262545068174) (lf 9372026949020989390894) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140204444672183) (lf 1157559258209747018) (lf 140204444672183) (lf 140204444672183)) (node (lf 3309935) (lf 945864778902454292) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1188989886728896521) (lf 3449251) (lf 909811792090447894) (lf 1188989886728896521)) (node (lf 1433647) (lf 1135026961187029059) (lf 1126008766681956422) (lf 1433647)) (node (lf 185823237136450) (lf 9372026953419035902006) (lf 185823237136450) (lf 185823237136450)) (node (lf 136905775456473) (lf 1157560360003092588) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 82209907429036952849072140) (lf 819744752580083736) (lf 7453223280784909303834) (lf 82209907429036952849072140)) (node (lf 135802505322663) (lf 7896017195049270280216) (lf 135802505322663) (lf 135802505322663)) (node (lf 104576584825608357357961290) (lf 1157540562082611208) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 140204578693311) (lf 747672312316477448) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 120407060603019) (lf 1144001175226966046) (lf 1044925280483164196) (lf 120407060603019)) (node (lf 16980091037) (lf 9372062967922403770396) (lf 16980091037) (lf 16980091037)) (node (lf 876579) (lf 141303619682324) (lf 876579) (lf 876579)) (node (lf 3293467) (lf 7748524300655548481548) (lf 3293467) (lf 3293467))) (node (node (lf 1351717) (lf 963869287243235380) (lf 129755928952906) (lf 1351717)) (node (lf 12101532535098593320968) (lf 810742495758942252) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 111225898279995991999184976) (lf 15570575464) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3539273) (lf 9224434964440348983310) (lf 3539273) (lf 3539273)))) (node (node (node (lf 10403029131) (lf 3359103) (lf 945847186716147734) (lf 10403029131)) (node (lf 3288719377) (lf 1144050655733727352) (lf 1126029657402884204) (lf 3288719377)) (node (lf 16376332498) (lf 9372062984415078187066) (lf 16376332498) (lf 16376332498)) (node (lf 69827243499579) (lf 8707493781512778776584) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 14161240211) (lf 734173611149213724) (lf 129752707727386) (lf 14161240211)) (node (lf 8120639529) (lf 6420178592157042720796) (lf 8120639529) (lf 8120639529)) (node (lf 1126021967331868826) (lf 141296639819788) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3195139) (lf 1098953083654127624) (lf 3195139) (lf 3195139))) (node (node (lf 51129237069837) (lf 1134999476013858856) (lf 1107975676206366756) (lf 51129237069837)) (node (lf 12819292335) (lf 7896017198347805163550) (lf 12819292335) (lf 12819292335)) (node (lf 136355549880488) (lf 129753177489430) (lf 136355549880488) (lf 136355549880488)) (node (lf 3260709) (lf 693632409685639182) (lf 3260709) (lf 3260709))) (node (node (lf 100617059377319) (lf 1144014369366499382) (lf 15838593132) (lf 100617059377319)) (node (lf 15772246155) (lf 9298276000423524368428) (lf 15772246155) (lf 15772246155)) (node (lf 16846315731) (lf 111061479538738) (lf 16846315731) (lf 16846315731)) (node (lf 3424599) (lf 1107970178647539732) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11611021453) (lf 711647910458277904) (lf 108856349179926) (lf 11611021453)) (node (lf 16174686377) (lf 9371657637358869921808) (lf 16174686377) (lf 16174686377)) (node (lf 135804250415303) (lf 9298239990318203011150) (lf 135804250415303) (lf 135804250415303)) (node (lf 9372081034555501134010) (lf 1044909887320129544) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 13745439023113) (lf 963856087936163868) (lf 9002902905366661087258) (lf 13745439023113)) (node (lf 67624193450011) (lf 8043555121041219354652) (lf 67624193450011) (lf 67624193450011)) (node (lf 8523603999) (lf 747686058359308302) (lf 8523603999) (lf 8523603999)) (node (lf 3178761) (lf 639588120282644492) (lf 3178761) (lf 3178761))) (node (node (lf 52231030431771) (lf 981879287706239020) (lf 1107976775717503014) (lf 52231030431771)) (node (lf 1564849) (lf 7896134291938117009438) (lf 1564849) (lf 1564849)) (node (lf 1941613) (lf 1107974029354909722) (lf 1941613) (lf 1941613)) (node (lf 3359023) (lf 747675606824828942) (lf 3359023) (lf 3359023))) (node (node (lf 101716168335525) (lf 113260637044808) (lf 1044946171204288562) (lf 101716168335525)) (node (lf 61028197556239) (lf 1144009971320029230) (lf 61028197556239) (lf 61028197556239)) (node (lf 69827109511255) (lf 1062958374515998790) (lf 69827109511255) (lf 69827109511255)) (node (lf 3342691) (lf 15838576660) (lf 3342691) (lf 3342691)))) (node (node (node (lf 96217938927759) (lf 963859940119330832) (lf 1126010965704917014) (lf 96217938927759)) (node (lf 1098981675520925860) (lf 6862891440528599253016) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 5973286937) (lf 9298276037806919712880) (lf 5973286937) (lf 5973286937)) (node (lf 139105067180221) (lf 9076491713382424199176) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 32437539397643) (lf 783715955963707422) (lf 7748380198661611896868) (lf 32437539397643)) (node (lf 8389107771) (lf 8855274910680699322396) (lf 8389107771) (lf 8389107771)) (node (lf 1056861) (lf 1107974028549603342) (lf 1056861) (lf 1056861)) (node (lf 3277077) (lf 9002749775282748817420) (lf 3277077) (lf 3277077))) (node (node (lf 999903581619609742) (lf 963865988708352046) (lf 15570108466) (lf 999903581619609742)) (node (lf 680003) (lf 9297996775047603634216) (lf 680003) (lf 680003)) (node (lf 1135039063399415980) (lf 1157552658723962918) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3408193) (lf 945833992576712718) (lf 3408193) (lf 3408193))) (node (node (lf 59927477723149) (lf 1117005965339246627) (lf 8707773038774536716358) (lf 59927477723149)) (node (lf 999912930287337614) (lf 7896026217641687826484) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 140204310192311) (lf 1157552661676752978) (lf 140204310192311) (lf 140204310192311)) (node (lf 3457393) (lf 1107994367903711252) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 141841429446666) (lf 3277173) (lf 1098989367538040852) (lf 141841429446666)) (node (lf 130304007577765) (lf 1144027565989544014) (lf 945864780781600838) (lf 130304007577765)) (node (lf 7583965257) (lf 9371909858729212428340) (lf 7583965257) (lf 7583965257)) (node (lf 1144050111280234678) (lf 1157559258746617938) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 113811198697611) (lf 1116971880478695440) (lf 127550731649046) (lf 113811198697611)) (node (lf 1499191) (lf 6862900447727854010392) (lf 1499191) (lf 1499191)) (node (lf 2040025) (lf 137449759055994) (lf 2040025) (lf 2040025)) (node (lf 1153060609204256956) (lf 7453223270889304653832) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 50031738740763) (lf 837756396606275614) (lf 108862657576996) (lf 50031738740763)) (node (lf 8389107757) (lf 1144000075715379228) (lf 8389107757) (lf 8389107757)) (node (lf 1827033) (lf 1318932) (lf 1827033) (lf 1827033)) (node (lf 3277079) (lf 108861046964236) (lf 3277079) (lf 3277079))) (node (node (lf 270353) (lf 1135002774548742190) (lf 16778215474) (lf 270353)) (node (lf 1468220762757849154) (lf 9150512894450206359592) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 62129856700463) (lf 1318962) (lf 62129856700463) (lf 62129856700463)) (node (lf 3547567) (lf 891790798927478798) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11275468937) (lf 3219847) (lf 747687700647411734) (lf 11275468937)) (node (lf 97318524477583) (lf 1117024657037197379) (lf 9003056054142271029322) (lf 97318524477583)) (node (lf 14430134419) (lf 9371873833230728282170) (lf 14430134419) (lf 14430134419)) (node (lf 136905641107641) (lf 137449758998638) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 114908697059469) (lf 927825091357073432) (lf 747682203894595610) (lf 114908697059469)) (node (lf 1107989974287311014) (lf 9371783742546483036184) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 138003676356819) (lf 1107974028146950152) (lf 138003676356819) (lf 138003676356819)) (node (lf 1153061708849987774) (lf 111059801817096) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 6862900449933387776138) (lf 837761900606865448) (lf 8560181053094384680996) (lf 6862900449933387776138)) (node (lf 8523341883) (lf 6862963501421172195358) (lf 8523341883) (lf 8523341883)) (node (lf 16242262178) (lf 141297579147286) (lf 16242262178) (lf 16242262178)) (node (lf 3490077) (lf 8707773006888699510796) (lf 3490077) (lf 3490077))) (node (node (lf 1315079681447600162) (lf 1144013272338382900) (lf 127557442535506) (lf 1315079681447600162)) (node (lf 58829979607051) (lf 9150395803058917769260) (lf 58829979607051) (lf 58829979607051)) (node (lf 132506789224625) (lf 901153) (lf 132506789224625) (lf 132506789224625)) (node (lf 3293515) (lf 91262015422484) (lf 3293515) (lf 3293515)))) (node (node (node (lf 909811796654784651) (lf 3506559) (lf 1125991174495322134) (lf 909811796654784651)) (node (lf 3288670225) (lf 8043465042451602014224) (lf 3288670225) (lf 3288670225)) (node (lf 65426781003847) (lf 1135026961187029064) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204713140467) (lf 7453124191697502322696) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 151736094490645) (lf 783715955829489692) (lf 891797393312727066) (lf 151736094490645)) (node (lf 16711622839) (lf 7600770212876601507868) (lf 16711622839) (lf 16711622839)) (node (lf 8389369885) (lf 1157540562351046668) (lf 8389369885) (lf 8389369885)) (node (lf 3285391) (lf 8560199052099731406856) (lf 3285391) (lf 3285391))) (node (node (lf 103914386186381) (lf 810742501865848876) (lf 127554489745446) (lf 103914386186381)) (node (lf 17114325151) (lf 837756396941819934) (lf 17114325151) (lf 17114325151)) (node (lf 7449976939) (lf 137449758998550) (lf 7449976939) (lf 7449976939)) (node (lf 3227943) (lf 909805195020648462) (lf 3227943) (lf 3227943))) (node (node (lf 1384489) (lf 963872585778118714) (lf 16509747310) (lf 1384489)) (node (lf 1941707) (lf 7896026214343152943150) (lf 1941707) (lf 1941707)) (node (lf 204517216788532) (lf 134151224066098) (lf 204517216788532) (lf 204517216788532)) (node (lf 3408225) (lf 945846087204503572) (lf 3408225) (lf 3408225)))) (node (node (node (lf 43431850270731) (lf 783715955024183312) (lf 7382384662) (lf 43431850270731)) (node (lf 1378133375436873762) (lf 783705504831881232) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 9076798002144061571270) (lf 9298140915524447191126) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2072701) (lf 747672307484508168) (lf 2072701) (lf 2072701))) (node (node (lf 84628054252200188107194376) (lf 1080949679992627228) (lf 9224317877447106904090) (lf 84628054252200188107194376)) (node (lf 138001528610971) (lf 8043564128240474112028) (lf 138001528610971) (lf 138001528610971)) (node (lf 14967038159) (lf 88520215904270) (lf 14967038159) (lf 14967038159)) (node (lf 3244301) (lf 909804095509004300) (lf 3244301) (lf 3244301))) (node (node (lf 86441664369572614550798358) (lf 1135001675037114412) (lf 9076743931454231822374) (lf 86441664369572614550798358)) (node (lf 1548449) (lf 9150566932148176764958) (lf 1548449) (lf 1548449)) (node (lf 1639378441399517228) (lf 90170758414372) (lf 1639378441399517228) (lf 1639378441399517228)) (node (lf 3277107) (lf 108861181181966) (lf 3277107) (lf 3277107))) (node (node (lf 128104447385737) (lf 131948912115779) (lf 127550731649074) (lf 128104447385737)) (node (lf 114912858300559) (lf 9371909855430677545006) (lf 114912858300559) (lf 114912858300559)) (node (lf 1684415537923153974) (lf 1157540566511796298) (lf 1684415537923153974) (lf 1684415537923153974)) (node (lf 3457387) (lf 108856349179924) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 10872832138) (lf 3252619) (lf 1099005860212703252) (lf 10872832138)) (node (lf 130303739076749) (lf 1117010366271782998) (lf 9076843028238220197958) (lf 130303739076749)) (node (lf 16174948559) (lf 9372026952319524274228) (lf 16174948559) (lf 16174948559)) (node (lf 66528305946681) (lf 1157559260223012968) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 927837190414786698) (lf 1144003925214478352) (lf 134148204118038) (lf 927837190414786698)) (node (lf 34638307680295) (lf 9371657641756916432920) (lf 34638307680295) (lf 34638307680295)) (node (lf 52232909905995) (lf 88519813021704) (lf 52232909905995) (lf 52232909905995)) (node (lf 69826975227999) (lf 9002749773083725561864) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 10404369013426366930954) (lf 963859941058854942) (lf 129753378816036) (lf 10404369013426366930954)) (node (lf 12685107357) (lf 9298122869240100470812) (lf 12685107357) (lf 12685107357)) (node (lf 1777873) (lf 108862456250388) (lf 1777873) (lf 1777873)) (node (lf 3408153) (lf 129751768203276) (lf 3408153) (lf 3408153))) (node (node (lf 1319057) (lf 1144009971319988270) (lf 129755660517446) (lf 1319057)) (node (lf 14362984647) (lf 9298239969427482083368) (lf 14362984647) (lf 14362984647)) (node (lf 13503584177088541573166) (lf 17248600134) (lf 13503584177088541573166) (lf 13503584177088541573166)) (node (lf 3260743) (lf 8560199055398266290190) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1006739467) (lf 3342715) (lf 945846087204503574) (lf 1006739467)) (node (lf 96768768655502) (lf 1144046255204073507) (lf 9224434997425697816650) (lf 96768768655502)) (node (lf 120410953375891) (lf 8855419042361449857082) (lf 120410953375891) (lf 120410953375891)) (node (lf 9445854497302006923448) (lf 1157562559697469558) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 114908697043081) (lf 1080953530968047640) (lf 9076545766473557393434) (lf 114908697043081)) (node (lf 3825655849) (lf 9150666008041444212760) (lf 3825655849) (lf 3825655849)) (node (lf 138003676356763) (lf 1157503178955145228) (lf 138003676356763) (lf 138003676356763)) (node (lf 1056889) (lf 9127706632) (lf 1056889) (lf 1056889))) (node (node (lf 8043618171440365453450) (lf 927833893154439208) (lf 9224281854147646013476) (lf 8043618171440365453450)) (node (lf 4228243487) (lf 6715398556030482104350) (lf 4228243487) (lf 4228243487)) (node (lf 62129453998121) (lf 1056790) (lf 62129453998121) (lf 62129453998121)) (node (lf 3440927) (lf 1125976880844750860) (lf 3440927) (lf 3440927))) (node (node (lf 98967322140834) (lf 927841584031490102) (lf 135254024044626) (lf 98967322140834)) (node (lf 12175328519691862294538) (lf 9371783753541599313964) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1153054011328954544) (lf 17248977012) (lf 1153054011328954544) (lf 1153054011328954544)) (node (lf 3162451) (lf 129749620015124) (lf 3162451) (lf 3162451)))) (node (node (node (lf 24740957921293) (lf 102265520676922) (lf 14093533206) (lf 24740957921293)) (node (lf 11879702697) (lf 6862891436130552741904) (lf 11879702697) (lf 11879702697)) (node (lf 65426780905495) (lf 1144052852273938504) (lf 65426780905495) (lf 65426780905495)) (node (lf 139105067229403) (lf 693629111150739464) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 47832447000599) (lf 837759151358033948) (lf 1107970178647736346) (lf 47832447000599)) (node (lf 12416524441) (lf 9150296715071022415900) (lf 12416524441) (lf 12416524441)) (node (lf 8523604059) (lf 1157560353560641548) (lf 8523604059) (lf 8523604059)) (node (lf 3350935) (lf 9224281838754483224584) (lf 3350935) (lf 3350935))) (node (node (lf 103364831715468) (lf 837764093187670060) (lf 135251071254566) (lf 103364831715468)) (node (lf 499769) (lf 8855274911780210950174) (lf 499769) (lf 499769)) (node (lf 7449960523) (lf 891801247240732698) (lf 7449960523) (lf 7449960523)) (node (lf 3424553) (lf 84671925010446) (lf 3424553) (lf 3424553))) (node (node (lf 26940786663433) (lf 1080966176089964602) (lf 137455463252086) (lf 26940786663433)) (node (lf 1712269) (lf 8043618181331607306286) (lf 1712269) (lf 1712269)) (node (lf 139104664576181) (lf 909835981346619425) (lf 139104664576181) (lf 139104664576181)) (node (lf 3514795) (lf 1044926379994693652) (lf 3514795) (lf 3514795)))) (node (node (node (lf 25840603750411) (lf 837759150552727568) (lf 909835981346619414) (lf 25840603750411)) (node (lf 29140480991253) (lf 981863889644355600) (lf 29140480991253) (lf 29140480991253)) (node (lf 1108007568621101254) (lf 9372062999808240975958) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 114852675792889672658419804) (lf 1044909887320145928) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 118759605141657) (lf 1134992876326379548) (lf 9003074042152501477402) (lf 118759605141657)) (node (lf 1126004373065261210) (lf 8043591149838238384156) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14966972575) (lf 945844441963970574) (lf 14966972575) (lf 14966972575)) (node (lf 3375377) (lf 84671790792716) (lf 3375377) (lf 3375377))) (node (node (lf 122606218076303) (lf 810743601377476654) (lf 1098969576329035814) (lf 122606218076303)) (node (lf 2105529) (lf 9372026940224896368670) (lf 2105529) (lf 2105529)) (node (lf 16980484331) (lf 1107975679092113444) (lf 16980484331) (lf 16980484331)) (node (lf 3359035) (lf 129751902421006) (lf 3359035) (lf 3359035))) (node (node (lf 8560118009301034123428) (lf 138546787188803) (lf 1099008059235991602) (lf 8560118009301034123428)) (node (lf 122609439694991) (lf 9371927869829187059758) (lf 122609439694991) (lf 122609439694991)) (node (lf 136905775538391) (lf 111061479833674) (lf 136905775538391) (lf 136905775538391)) (node (lf 3211631) (lf 129749620244500) (lf 3211631) (lf 3211631))))) (node (node (node (node (lf 40134926016521) (lf 3375481) (lf 10334978070) (lf 40134926016521)) (node (lf 1062952877965025420) (lf 1080983768276009050) (lf 9224434995226674561094) (lf 1062952877965025420)) (node (lf 16174948497) (lf 7896134305132256542774) (lf 16174948497) (lf 16174948497)) (node (lf 136905775554793) (lf 141303082762348) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 9346855575561) (lf 774708756306296856) (lf 1126034055449444374) (lf 9346855575561)) (node (lf 34638307581975) (lf 7600842268271616311320) (lf 34638307581975) (lf 34638307581975)) (node (lf 50033349713947) (lf 909815644542287880) (lf 50033349713947) (lf 50033349713947)) (node (lf 115457138711701987074490430) (lf 7305658325498614562824) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 102814874558611) (lf 1134996726899245086) (lf 137449960325156) (lf 102814874558611)) (node (lf 16980091061) (lf 9298140883638609985564) (lf 16980091061) (lf 16980091061)) (node (lf 1712289) (lf 129753177489428) (lf 1712289) (lf 1712289)) (node (lf 3522841) (lf 137448349712396) (lf 3522841) (lf 3522841))) (node (node (lf 417827) (lf 837768491234181172) (lf 137452242026566) (lf 417827)) (node (lf 12101460473106039095304) (lf 9371729710346070769708) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1974385) (lf 14093533217) (lf 1974385) (lf 1974385)) (node (lf 3424585) (lf 945833994456023054) (lf 3424585) (lf 3424585)))) (node (node (node (lf 5033287691) (lf 3473789) (lf 11140382742) (lf 5033287691)) (node (lf 1450033) (lf 1135043456478969976) (lf 9224480033421971603530) (lf 1450033)) (node (lf 16443449555) (lf 9298239979323086733370) (lf 16443449555) (lf 16443449555)) (node (lf 69827377979451) (lf 76974940848136) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 7674638256168252850316) (lf 1134990677303123992) (lf 111061009776666) (lf 7674638256168252850316)) (node (lf 3825639449) (lf 9372080980121890029592) (lf 3825639449) (lf 3825639449)) (node (lf 138003407790235) (lf 9395511308) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105593) (lf 909801896485994504) (lf 2105593) (lf 2105593))) (node (node (lf 33537051025429) (lf 1080956277062393896) (lf 1044925280886259748) (lf 33537051025429)) (node (lf 12819325103) (lf 8043564129339985739806) (lf 12819325103) (lf 12819325103)) (node (lf 1621361843598065704) (lf 141301337702422) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3178789) (lf 945833992576466958) (lf 3178789) (lf 3178789))) (node (node (lf 1324083581899038754) (lf 1116992774085738550) (lf 134155988795496) (lf 1324083581899038754)) (node (lf 13893197963) (lf 9298140892434703007788) (lf 13893197963) (lf 13893197963)) (node (lf 16443662547) (lf 16778272890) (lf 16443662547) (lf 16443662547)) (node (lf 3293523) (lf 945840589646282772) (lf 3293523) (lf 3293523)))) (node (node (node (lf 11610988683) (lf 684626312694005776) (lf 16375513110) (lf 11610988683)) (node (lf 11879686289) (lf 711647910793822224) (lf 11879686289) (lf 11879686289)) (node (lf 103367511432038389123694614) (lf 9371909873022863589454) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 140204578660539) (lf 74770146295816) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1252047979033067543) (lf 927827290380066844) (lf 8560181047596826542106) (lf 1252047979033067543)) (node (lf 1531963) (lf 8043537106642709839900) (lf 1531963) (lf 1531963)) (node (lf 6376054815) (lf 725164211931660302) (lf 6376054815) (lf 6376054815)) (node (lf 3514795) (lf 9076842994153359736840) (lf 3514795) (lf 3514795))) (node (node (lf 52228882915351) (lf 927836092177694764) (lf 1044926379994791974) (lf 52228882915351)) (node (lf 96718788214909369626001440) (lf 927828389891997726) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 15906726091) (lf 1157540563290570778) (lf 15906726091) (lf 15906726091)) (node (lf 3391789) (lf 8560027918612425900046) (lf 3391789) (lf 3391789))) (node (node (lf 89464347826477860678582280) (lf 1144016570873266234) (lf 108859033698354) (lf 89464347826477860678582280)) (node (lf 1695823) (lf 1080959575597318190) (lf 1695823) (lf 1695823)) (node (lf 16980549813) (lf 945864784204152902) (lf 16980549813) (lf 16980549813)) (node (lf 3228003) (lf 13556596756) (lf 3228003) (lf 3228003)))) (node (node (node (lf 9961593105863934074890) (lf 79169669586960) (lf 1062960569982205974) (lf 9961593105863934074890)) (node (lf 134702591025317) (lf 9372080975723843518480) (lf 134702591025317) (lf 134702591025317)) (node (lf 8120901719) (lf 9372026973210245202010) (lf 8120901719) (lf 8120901719)) (node (lf 114852675792886373586534460) (lf 693629112761401352) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 17044376608779) (lf 756694358199435294) (lf 9224480007033692536858) (lf 17044376608779)) (node (lf 4094124085) (lf 837755297430192156) (lf 4094124085) (lf 4094124085)) (node (lf 778321) (lf 141296774529038) (lf 778321) (lf 778321)) (node (lf 3490065) (lf 738667308058443788) (lf 3490065) (lf 3490065))) (node (node (lf 999887088878043278) (lf 927837185984806947) (lf 13288128562) (lf 999887088878043278)) (node (lf 9445588753034933305504) (lf 8855220874082240544808) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 139104396091565) (lf 891803996489564198) (lf 139104396091565) (lf 139104396091565)) (node (lf 3522875) (lf 137448483930126) (lf 3522875) (lf 3522875))) (node (node (lf 8560118009301034107016) (lf 981897974504865859) (lf 1126035154961088562) (lf 8560118009301034107016)) (node (lf 936862535504150670) (lf 9298276001523035996206) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 136905775308983) (lf 1107996569813041226) (lf 136905775308983) (lf 136905775308983)) (node (lf 3375473) (lf 1044943972181000212) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1188989886728962057) (lf 3473785) (lf 1062934181702746134) (lf 1188989886728962057)) (node (lf 61026184060967) (lf 1144034163059310682) (lf 8707809069770579001418) (lf 61026184060967)) (node (lf 185823505571906) (lf 9372062982216054931510) (lf 185823505571906) (lf 185823505571906)) (node (lf 136905775456441) (lf 1126029660020228204) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 82209907429036952849072136) (lf 837759151089598488) (lf 7748371185964799000602) (lf 82209907429036952849072136)) (node (lf 104465954168998) (lf 7600878297068635340824) (lf 104465954168998) (lf 104465954168998)) (node (lf 104576584825608357357961242) (lf 1157552656710696968) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140204310257855) (lf 9002758780282980319240) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 120409073885339) (lf 774711505823563816) (lf 1062939679261081636) (lf 120409073885339)) (node (lf 1564735) (lf 9372080982320913285148) (lf 1564735) (lf 1564735)) (node (lf 194620672196642) (lf 135250735710228) (lf 194620672196642) (lf 194620672196642)) (node (lf 3375389) (lf 891789699415851020) (lf 3375389) (lf 3375389))) (node (node (lf 29140078370853) (lf 981883685752750132) (lf 13556891722) (lf 29140078370853)) (node (lf 1663051) (lf 7600869300864496861228) (lf 1663051) (lf 1663051)) (node (lf 111225898279995991998988336) (lf 17248878696) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3162443) (lf 1098956382189502478) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13624254603) (lf 3383707) (lf 1044926379994693654) (lf 13624254603)) (node (lf 7583703087) (lf 1144050653250650179) (lf 7583703087) (lf 7583703087)) (node (lf 1761367) (lf 9372080998813587701818) (lf 1761367) (lf 1761367)) (node (lf 67627146502203) (lf 639585915353808904) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 14094123155) (lf 711654507528044572) (lf 10335666202) (lf 14094123155)) (node (lf 8120639513) (lf 6641539521041959993372) (lf 8120639513) (lf 8120639513)) (node (lf 1126021967331803290) (lf 891801246301208588) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3219847) (lf 1107960283043086344) (lf 3219847) (lf 3219847))) (node (node (lf 85835946946058649289785356) (lf 1144006672784883747) (lf 11140481062) (lf 85835946946058649289785356)) (node (lf 12819292319) (lf 8043591150937750011934) (lf 12819292319) (lf 12819292319)) (node (lf 16108036264) (lf 10805428246) (lf 16108036264) (lf 16108036264)) (node (lf 3309861) (lf 747675606019391502) (lf 3309861) (lf 3309861))) (node (node (lf 819750800968704162) (lf 102265520717882) (lf 134156257230956) (lf 819750800968704162)) (node (lf 1053962173398212746) (lf 9372062976718496792620) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 2007157) (lf 141300800766002) (lf 2007157) (lf 2007157)) (node (lf 3359067) (lf 1125984577425457172) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11611119757) (lf 756683904920084496) (lf 111055640870934) (lf 11611119757)) (node (lf 16174686353) (lf 8855193839290336739344) (lf 16174686353) (lf 16174686353)) (node (lf 122609976631495) (lf 9372026966613175435342) (lf 122609976631495) (lf 122609976631495)) (node (lf 9372081034555501002938) (lf 1098953083653881864) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 31337759301653) (lf 981874339434151964) (lf 9076689881661633511450) (lf 31337759301653)) (node (lf 67623924949019) (lf 9297933718055750565916) (lf 67623924949019) (lf 67623924949019)) (node (lf 14967070935) (lf 1157516373229092878) (lf 14967070935) (lf 14967070935)) (node (lf 3211529) (lf 738667307118788620) (lf 3211529) (lf 3211529))) (node (node (lf 34636696838159) (lf 981879282807103532) (lf 7748524314949199642662) (lf 34636696838159)) (node (lf 1564833) (lf 8855364983772758523934) (lf 1564833) (lf 1564833)) (node (lf 68727060930667) (lf 1157562553523453978) (lf 68727060930667) (lf 68727060930667)) (node (lf 3457327) (lf 7453232281387094294542) (lf 3457327) (lf 3457327))) (node (node (lf 92919941079177) (lf 117658683621448) (lf 1062960569982206002) (lf 92919941079177)) (node (lf 61028197523471) (lf 8855364992568851546158) (lf 61028197523471) (lf 61028197523471)) (node (lf 69827109511223) (lf 108859033698337) (lf 69827109511223) (lf 69827109511223)) (node (lf 3178857) (lf 901140) (lf 3178857) (lf 3178857)))) (node (node (node (lf 113810124972175) (lf 981874338628845584) (lf 1062964968028782614) (lf 113810124972175)) (node (lf 134153036562613) (lf 8043483061248158040088) (lf 134153036562613) (lf 134153036562613)) (node (lf 8120901657) (lf 9372063014101892137072) (lf 8120901657) (lf 8120901657)) (node (lf 1153060609606975724) (lf 6125057697579801018376) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 50029725442059) (lf 783713201077731358) (lf 747687705479266340) (lf 50029725442059)) (node (lf 4094074925) (lf 9150422815860589019164) (lf 4094074925) (lf 4094074925)) (node (lf 1056857) (lf 1157562552718147598) (lf 1056857) (lf 1056857)) (node (lf 3293461) (lf 91268860657676) (lf 3293461) (lf 3293461))) (node (node (lf 1318945) (lf 981880387217866798) (lf 15838576690) (lf 1318945)) (node (lf 1630279) (lf 9371783751342576058408) (lf 1630279) (lf 1630279)) (node (lf 69826572574827) (lf 91270270533670) (lf 69826572574827) (lf 69826572574827)) (node (lf 3440961) (lf 78072707956750) (lf 3440961) (lf 3440961))) (node (node (lf 11068316686594672459788) (lf 1117005968225271886) (lf 9002920943954426413126) (lf 11068316686594672459788)) (node (lf 1712209) (lf 8043618184630142189620) (lf 1712209) (lf 1712209)) (node (lf 1144050661371822294) (lf 1062964971585765458) (lf 1144050661371822294) (lf 1144050661371822294)) (node (lf 3482023) (lf 1126008766681628692) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 1204363) (lf 3309941) (lf 1126010965704917012) (lf 1204363)) (node (lf 130304007577741) (lf 1144027563506122819) (lf 9224317901636362715206) (lf 130304007577741)) (node (lf 5436416017) (lf 9150566944242804670516) (lf 5436416017) (lf 5436416017)) (node (lf 2039929) (lf 1108000967859552338) (lf 2039929) (lf 2039929))) (node (node (lf 113811198828687) (lf 1134996725959720976) (lf 1108013059601661974) (lf 113811198828687)) (node (lf 31339772796967) (lf 7600770210677578252312) (lf 31339772796967) (lf 31339772796967)) (node (lf 1777817) (lf 630578723279699976) (lf 1777817) (lf 1777817)) (node (lf 2089087) (lf 7748371176069194350600) (lf 2089087) (lf 2089087))) (node (node (lf 50031738707979) (lf 89620801454110) (lf 111061680865316) (lf 50031738707979)) (node (lf 8389107741) (lf 8043708243428550230044) (lf 8389107741) (lf 8389107741)) (node (lf 1827025) (lf 2105364) (lf 1827025) (lf 1827025)) (node (lf 3293463) (lf 111060070252556) (lf 3293463) (lf 3293463))) (node (node (lf 1319071) (lf 1135002771931029550) (lf 111063962566726) (lf 1319071)) (node (lf 14362984647) (lf 9371909852132142661672) (lf 14362984647) (lf 14362984647)) (node (lf 69826438324271) (lf 2105394) (lf 69826438324271) (lf 69826438324271)) (node (lf 3162439) (lf 9076689875064563744782) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11275534473) (lf 3244411) (lf 11006148630) (lf 11275534473)) (node (lf 105015105872015) (lf 1135039055815114787) (lf 9224416983027188301898) (lf 105015105872015)) (node (lf 16309248211) (lf 8043744288718243676218) (lf 16309248211) (lf 16309248211)) (node (lf 9445854497302812360920) (lf 141304022384750) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 97316511015049) (lf 963859940656201752) (lf 7305658335394219212826) (lf 97316511015049)) (node (lf 135252682399910) (lf 1134990677303164952) (lf 135252682399910) (lf 135252682399910)) (node (lf 122610245066907) (lf 1125988426656464904) (lf 122610245066907) (lf 122610245066907)) (node (lf 2105473) (lf 115457848393736) (lf 2105473) (lf 2105473))) (node (node (lf 8043492070650799079562) (lf 92369916067880) (lf 9002902910864219226148) (lf 8043492070650799079562)) (node (lf 4228309039) (lf 7895981169550786134046) (lf 4228309039) (lf 4228309039)) (node (lf 1908841) (lf 141298384551958) (lf 1908841) (lf 1908841)) (node (lf 3522845) (lf 909804097925365772) (lf 3522845) (lf 3522845))) (node (node (lf 99517413531813) (lf 837769597188259894) (lf 129756465823826) (lf 99517413531813)) (node (lf 12175328519692063694914) (lf 9371756731943835041836) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1153054011597586640) (lf 1319022) (lf 1153054011597586640) (lf 1153054011597586640)) (node (lf 3342667) (lf 180244) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1155085) (lf 3539327) (lf 409622) (lf 1155085)) (node (lf 7583703081) (lf 9371630615761105649680) (lf 7583703081) (lf 7583703081)) (node (lf 47834326425623) (lf 1144034160575987784) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204713140459) (lf 8559928836122088685576) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 151736094523413) (lf 810737553593761820) (lf 945840589646479386) (lf 151736094523413)) (node (lf 12416622761) (lf 7895918118056491204636) (lf 12416622761) (lf 12416622761)) (node (lf 1826911) (lf 1062938032141598732) (lf 1826911) (lf 1826911)) (node (lf 3293443) (lf 8707773004689676255240) (lf 3293443) (lf 3293443))) (node (node (lf 87971467575436) (lf 810742495423397932) (lf 129753513033766) (lf 87971467575436)) (node (lf 9371806279240076607646) (lf 7600896314765679738910) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 8255283307) (lf 141304022384662) (lf 8255283307) (lf 8255283307)) (node (lf 3260711) (lf 945833992576483342) (lf 3260711) (lf 3260711))) (node (node (lf 26940786663461) (lf 963872580610580538) (lf 16778215534) (lf 26940786663461)) (node (lf 1663117) (lf 8855256906177794457646) (lf 1663117) (lf 1663117)) (node (lf 204517485223988) (lf 141303619682354) (lf 204517485223988) (lf 204517485223988)) (node (lf 3440993) (lf 1062939679260966932) (lf 3440993) (lf 3440993)))) (node (node (node (lf 25840603766799) (lf 783705504496336912) (lf 134148203626518) (lf 25840603766799)) (node (lf 1482805) (lf 8043618164838932889616) (lf 1482805) (lf 1482805)) (node (lf 999917878962176198) (lf 9371927891819419615318) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 68727732084845) (lf 9126985736) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 119309428007049) (lf 1116982328255512604) (lf 9003056027753991962650) (lf 119309428007049)) (node (lf 104466222637210) (lf 9371729701549977747484) (lf 104466222637210) (lf 104466222637210)) (node (lf 17114587351) (lf 78073983025166) (lf 17114587351) (lf 17114587351)) (node (lf 3293453) (lf 1098955282677137420) (lf 3293453) (lf 3293453))) (node (node (lf 86441664369572614550798350) (lf 1135001672419401772) (lf 9224317884044176670758) (lf 86441664369572614550798350)) (node (lf 2105533) (lf 9298140884738121613342) (lf 2105533) (lf 2105533)) (node (lf 139104396091627) (lf 141298250432548) (lf 139104396091627) (lf 139104396091627)) (node (lf 3309875) (lf 111060204470286) (lf 3309875) (lf 3309875))) (node (node (lf 128104984289417) (lf 136350381572168) (lf 1099005860212703282) (lf 128104984289417)) (node (lf 114912858267791) (lf 8855419035764380090414) (lf 114912858267791) (lf 114912858267791)) (node (lf 1684412239320891446) (lf 1157552661139882058) (lf 1684412239320891446) (lf 1684412239320891446)) (node (lf 3178861) (lf 111055640870932) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 1122313) (lf 3277175) (lf 1099008059235991572) (lf 1122313)) (node (lf 846773498580074636) (lf 1135024764781297750) (lf 9224416980828165046342) (lf 846773498580074636)) (node (lf 14027448465) (lf 8043618185729653817398) (lf 14027448465) (lf 14027448465)) (node (lf 113643749955258445950812216) (lf 1157560359734657128) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 927837191354318991) (lf 734172511369134104) (lf 135247849963542) (lf 927837191354318991)) (node (lf 30239992635415) (lf 6641602569237720039448) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232909905947) (lf 10805641224) (lf 52232909905947) (lf 52232909905947)) (node (lf 115457138711704186634747966) (lf 9076536749378697986056) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 87421711769747) (lf 981874339568369694) (lf 11006754852) (lf 87421711769747)) (node (lf 16980091067) (lf 9371909845535072895004) (lf 16980091067) (lf 16980091067)) (node (lf 2105561) (lf 111061479538708) (lf 2105561) (lf 2105561)) (node (lf 3424537) (lf 9396142092) (lf 3424537) (lf 3424537))) (node (node (lf 1335331) (lf 819754099167117364) (lf 13288456262) (lf 1335331)) (node (lf 57730333745223) (lf 9372026945722454507560) (lf 57730333745223) (lf 57730333745223)) (node (lf 13503521126143666798638) (lf 13556596769) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 3293511) (lf 9002920913168100835342) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1812045835) (lf 3375485) (lf 1044925280483049494) (lf 1812045835)) (node (lf 104465417232526) (lf 1144046257687216240) (lf 1098989367538335818) (lf 104465417232526)) (node (lf 133605361344659) (lf 9150566947541339553850) (lf 133605361344659) (lf 133605361344659)) (node (lf 9445854496202495295672) (lf 630578715964833800) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 114910844559497) (lf 1116982327987077144) (lf 9224119719063502241818) (lf 114910844559497)) (node (lf 3825655833) (lf 9298239960631389061144) (lf 3825655833) (lf 3825655833)) (node (lf 138003407855819) (lf 76974471151628) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056881) (lf 134149546344456) (lf 1056881) (lf 1056881))) (node (node (lf 8043618172539877081226) (lf 963862690173468712) (lf 9002956954059747770404) (lf 8043618172539877081226)) (node (lf 8523341871) (lf 6862972508620426952734) (lf 8523341871) (lf 8523341871)) (node (lf 66527500509225) (lf 2105366) (lf 66527500509225) (lf 66527500509225)) (node (lf 3473695) (lf 9529622542) (lf 3473695) (lf 3473695))) (node (node (lf 98967590576290) (lf 963870386754863158) (lf 137453047332946) (lf 98967590576290)) (node (lf 99740291233317385788735498) (lf 1144008871808401452) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9445818463007429755056) (lf 16510099574) (lf 9445818463007429755056) (lf 9445818463007429755056)) (node (lf 3195219) (lf 7382155284) (lf 3195219) (lf 3195219)))) (node (node (node (lf 1206988890464952330) (lf 117658683621443) (lf 15570108438) (lf 1206988890464952330)) (node (lf 11879702673) (lf 8043483056850111528976) (lf 11879702673) (lf 11879702673)) (node (lf 103367511432038939215151174) (lf 8043744299713359953998) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 139105067163867) (lf 738665108095533064) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 47832447049751) (lf 837755297094647836) (lf 1125984577425653786) (lf 47832447049751)) (node (lf 16711622825) (lf 9297870667660967264284) (lf 16711622825) (lf 16711622825)) (node (lf 6376087583) (lf 1125988426924900364) (lf 6376087583) (lf 6376087583)) (node (lf 3416479) (lf 8560235080896750436360) (lf 3416479) (lf 3416479))) (node (node (lf 1302559) (lf 94562832187427) (lf 137450094542886) (lf 1302559)) (node (lf 499761) (lf 9150422816960100646942) (lf 499761) (lf 499761)) (node (lf 8255266891) (lf 891797397272313882) (lf 8255266891) (lf 8255266891)) (node (lf 3457321) (lf 6125057700878335901710) (lf 3457321) (lf 3457321))) (node (node (lf 57727112241161) (lf 1116994970222878778) (lf 909835981346619442) (lf 57727112241161)) (node (lf 15906513037) (lf 9297996778346138517550) (lf 15906513037) (lf 15906513037)) (node (lf 16980582645) (lf 909835987185123398) (lf 16980582645) (lf 16980582645)) (node (lf 3539297) (lf 1107976775717404692) (lf 3539297) (lf 3539297)))) (node (node (node (lf 43432789794827) (lf 837748700024881168) (lf 1044943972181000214) (lf 43432789794827)) (node (lf 64324987412517) (lf 1143993478645612560) (lf 64324987412517) (lf 64324987412517)) (node (lf 1108007568553951430) (lf 9372081014206750490710) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 114852675792889672658419772) (lf 1098953083653898248) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 972878685320454280) (lf 1144000075715076124) (lf 1125984577426145306) (lf 972878685320454280)) (node (lf 137451571470490) (lf 6863008536317934354460) (lf 137451571470490) (lf 137451571470490)) (node (lf 17114587295) (lf 1044923633766301710) (lf 17114587295) (lf 17114587295)) (node (lf 3408145) (lf 693631311784656908) (lf 3408145) (lf 3408145))) (node (node (lf 122608365592731) (lf 819750800632234030) (lf 1107976775717994534) (lf 122608365592731)) (node (lf 1450145) (lf 6641602578033813061672) (lf 1450145) (lf 1450145)) (node (lf 139104127639725) (lf 11141390374) (lf 139104127639725) (lf 139104127639725)) (node (lf 3391803) (lf 9530359822) (lf 3391803) (lf 3391803))) (node (node (lf 8560081976655523119240) (lf 139648916504648) (lf 135247849963570) (lf 8560081976655523119240)) (node (lf 122609439662223) (lf 9150666020136072118318) (lf 122609439662223) (lf 122609439662223)) (node (lf 136905775538359) (lf 111059332350026) (lf 136905775538359) (lf 136905775538359)) (node (lf 3244399) (lf 135247849472020) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 40134926082057) (lf 3408249) (lf 84665750994966) (lf 40134926082057)) (node (lf 1062952877763625100) (lf 1080983764853276739) (lf 1098987168515080262) (lf 1062952877763625100)) (node (lf 1728595) (lf 9298140897932261146678) (lf 1728595) (lf 1728595)) (node (lf 136905775554777) (lf 1157559260491448428) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 26939175854093) (lf 783715955561054232) (lf 1126035154961088534) (lf 26939175854093)) (node (lf 65424633159703) (lf 6715425574329711493144) (lf 65424633159703) (lf 65424633159703)) (node (lf 67626072694811) (lf 1157536164036034568) (lf 67626072694811) (lf 67626072694811)) (node (lf 140204578889951) (lf 7453232278088559411208) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 120407060603027) (lf 1134993975838007326) (lf 891802890870865956) (lf 120407060603027)) (node (lf 12684992669) (lf 9371927859933582409756) (lf 12684992669) (lf 12684992669)) (node (lf 1153043564894748832) (lf 17247879188) (lf 1153043564894748832) (lf 1153043564894748832)) (node (lf 3244315) (lf 1098955282677383180) (lf 3244315) (lf 3244315))) (node (node (lf 1351843) (lf 98966985834548) (lf 115462277578826) (lf 1351843)) (node (lf 12101532535098123534344) (lf 6715425585324827770924) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 62129856946281) (lf 14094180434) (lf 62129856946281) (lf 62129856946281)) (node (lf 3457353) (lf 1044913186258354190) (lf 3457353) (lf 3457353)))) (node (node (node (lf 5033385995) (lf 3506557) (lf 91262820859926) (lf 5033385995)) (node (lf 3288719405) (lf 1135043453861691459) (lf 1108000964973805650) (lf 3288719405)) (node (lf 2007251) (lf 9372026955618059157562) (lf 2007251) (lf 2007251)) (node (lf 68727731871803) (lf 630578717978099720) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 7674638256168252850312) (lf 1144003925751349272) (lf 115459056353306) (lf 7674638256168252850312)) (node (lf 8120639541) (lf 6198817663272125448220) (lf 8120639541) (lf 8120639541)) (node (lf 1126021967331868874) (lf 10805673996) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2105585) (lf 1044909887320375304) (lf 2105585) (lf 2105585))) (node (node (lf 51129237069845) (lf 1116985077504344104) (lf 9076843009546522525732) (lf 51129237069845)) (node (lf 12819325087) (lf 6715425577628246376478) (lf 12819325087) (lf 12819325087)) (node (lf 136905372803241) (lf 127554154201110) (lf 136905372803241) (lf 136905372803241)) (node (lf 3195173) (lf 78072707710990) (lf 3195173) (lf 3195173))) (node (node (lf 1324087979945549858) (lf 1135007172595253302) (lf 135255500439656) (lf 1324087979945549858)) (node (lf 15772377291) (lf 9371927868729675431980) (lf 15772377291) (lf 15772377291)) (node (lf 16846348531) (lf 17249026170) (lf 16846348531) (lf 16846348531)) (node (lf 3342675) (lf 84669777526804) (lf 3342675) (lf 3342675)))) (node (node (node (lf 95118293082253) (lf 734172510832263184) (lf 16509747222) (lf 95118293082253)) (node (lf 16174686381) (lf 7895918111459421437968) (lf 16174686381) (lf 16174686381)) (node (lf 119311441748167) (lf 9371927887421373104206) (lf 119311441748167) (lf 119311441748167)) (node (lf 138004481663163) (lf 909801896485748744) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 1252047979033116695) (lf 927831143905607708) (lf 8707755000186771390490) (lf 1252047979033116695)) (node (lf 33539064487963) (lf 6641602571436743295004) (lf 33539064487963) (lf 33539064487963)) (node (lf 8523604047) (lf 1157509776159227918) (lf 8523604047) (lf 8523604047)) (node (lf 3547567) (lf 1107960283043577864) (lf 3547567) (lf 3547567))) (node (node (lf 34636696870927) (lf 927836086473351212) (lf 91266847490086) (lf 34636696870927)) (node (lf 1564861) (lf 981871586225750046) (lf 1564861) (lf 1564861)) (node (lf 16846250187) (lf 1062938033081122842) (lf 16846250187) (lf 16846250187)) (node (lf 3457325) (lf 738668411596603406) (lf 3457325) (lf 3457325))) (node (node (lf 89464347826477860678565896) (lf 1144016568389754938) (lf 1098987168514752562) (lf 89464347826477860678565896)) (node (lf 61028197556295) (lf 1116988373153153070) (lf 61028197556295) (lf 61028197556295)) (node (lf 1135043461982863540) (lf 1157540566243360838) (lf 1135043461982863540) (lf 1135043461982863540)) (node (lf 3260771) (lf 14093533204) (lf 3260771) (lf 3260771)))) (node (node (node (lf 9961593105864873598986) (lf 927831143100301328) (lf 1098989367538040854) (lf 9961593105864873598986)) (node (lf 134702859460773) (lf 5829873772398985314328) (lf 134702859460773) (lf 134702859460773)) (node (lf 5973401625) (lf 9298276025712291807322) (lf 5973401625) (lf 5973401625)) (node (lf 139105067245805) (lf 8559982879317617229832) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 32437673631771) (lf 774708756708950046) (lf 91270471270436) (lf 32437673631771)) (node (lf 4094124077) (lf 7896044218846057807900) (lf 4094124077) (lf 4094124077)) (node (lf 761945) (lf 1098966829294845966) (lf 761945) (lf 761945)) (node (lf 3522833) (lf 8560027917512914272268) (lf 3522833) (lf 3522833))) (node (node (lf 999903581619609754) (lf 927837191689322542) (lf 13556596786) (lf 999903581619609754)) (node (lf 581699) (lf 9150368779262130241576) (lf 581699) (lf 581699)) (node (lf 16175177901) (lf 1157536166049300518) (lf 16175177901) (lf 16175177901)) (node (lf 3350935) (lf 891790796242960398) (lf 3350935) (lf 3350935))) (node (node (lf 1417261) (lf 1080977167783411747) (lf 7748542346939895201862) (lf 1417261)) (node (lf 999913480378728590) (lf 9372062977818008420398) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 140204310421719) (lf 1157560357721391178) (lf 140204310421719) (lf 140204310421719)) (node (lf 3408241) (lf 108859033698324) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 92919001391241) (lf 3506553) (lf 84669777526806) (lf 92919001391241)) (node (lf 34637770711055) (lf 1144034160575987779) (lf 9076743951245441122378) (lf 34637770711055)) (node (lf 1522266157846519874) (lf 981886979388538938) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 136905775325369) (lf 141303619682414) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 82209907429036952849055752) (lf 89620398800920) (lf 9076536759274302636058) (lf 82209907429036952849055752)) (node (lf 1107989974287311014) (lf 7896026202248525037592) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 104576584825608357357895706) (lf 88519813742600) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153061709118619870) (lf 9076545756577952743432) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 102815008776339) (lf 783718705078321192) (lf 1107975676205875236) (lf 102815008776339)) (node (lf 4228341815) (lf 6862945487022662680606) (lf 4228341815) (lf 4228341815)) (node (lf 1990891) (lf 141303753916436) (lf 1990891) (lf 1990891)) (node (lf 3391773) (lf 9002902897670079692812) (lf 3391773) (lf 3391773))) (node (node (lf 10773132750418941878306) (lf 1080962877555081268) (lf 134153975529546) (lf 10773132750418941878306)) (node (lf 58829979639883) (lf 7896017206044386557996) (lf 58829979639883) (lf 58829979639883)) (node (lf 111225898279995991730552880) (lf 15838576673) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3195211) (lf 1107963581578461198) (lf 3195211) (lf 3195211)))) (node (node (node (lf 10403045515) (lf 3408255) (lf 91266847391766) (lf 10403045515)) (node (lf 3288703017) (lf 1144052854756982908) (lf 3288703017) (lf 3288703017)) (node (lf 48934106587207) (lf 1080977167783411784) (lf 48934106587207) (lf 48934106587207)) (node (lf 13946306041455445885018) (lf 6124958618387998687240) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 29139004497941) (lf 756694358065217564) (lf 134150754304026) (lf 29139004497941)) (node (lf 12416639157) (lf 6715326497336932417564) (lf 12416639157) (lf 12416639157)) (node (lf 1126020317460381850) (lf 909815644810723340) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3227907) (lf 7453376393276635529224) (lf 3227907) (lf 3227907))) (node (node (lf 85837127663781805736280084) (lf 1144006675268616232) (lf 108862791794726) (lf 85837127663781805736280084)) (node (lf 17114325175) (lf 6863008537417445982238) (lf 17114325175) (lf 17114325175)) (node (lf 16644907176) (lf 134151224066070) (lf 16644907176) (lf 16644907176)) (node (lf 3326245) (lf 9529638926) (lf 3326245) (lf 3326245))) (node (node (lf 95668787273890) (lf 102259413770298) (lf 135255768875116) (lf 95668787273890)) (node (lf 1712331) (lf 9372080991117006307372) (lf 1712331) (lf 1712331)) (node (lf 68727597867061) (lf 141301337702450) (lf 68727597867061) (lf 68727597867061)) (node (lf 3490139) (lf 747687700647411732) (lf 3490139) (lf 3490139)))) (node (node (node (lf 774704907479523466) (lf 756694357259911184) (lf 115454224252950) (lf 774704907479523466)) (node (lf 32439284441139) (lf 6641602564839673528336) (lf 32439284441139) (lf 32439284441139)) (node (lf 135804653068499) (lf 9372062995410194464846) (lf 135804653068499) (lf 135804653068499)) (node (lf 9372081034554964132026) (lf 1107960283042840584) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 48932092846101) (lf 981870486714081308) (lf 9224263834251578359834) (lf 48932092846101)) (node (lf 94905178124558541550665754) (lf 9371720694350722990108) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14967070927) (lf 10805690382) (lf 14967070927) (lf 14967070927)) (node (lf 3260681) (lf 747674506507747340) (lf 3260681) (lf 3260681))) (node (node (lf 52228882882575) (lf 1080958476085461027) (lf 9076689888258703278118) (lf 52228882882575)) (node (lf 2105535) (lf 9371873817837565493278) (lf 2105535) (lf 2105535)) (node (lf 68727060930605) (lf 747687708901818404) (lf 68727060930605) (lf 68727060930605)) (node (lf 3506479) (lf 8560036925811680657422) (lf 3506479) (lf 3506479))) (node (node (lf 128104447402149) (lf 119857706909768) (lf 111058056986674) (lf 128104447402149)) (node (lf 100948774286038799349235726) (lf 9150512897748741242926) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 66528440148023) (lf 108862456578118) (lf 66528440148023) (lf 66528440148023)) (node (lf 3211625) (lf 16375513108) (lf 3211625) (lf 3211625)))) (node (node (node (lf 113811198713999) (lf 1080953530431176720) (lf 115456103563286) (lf 113811198713999)) (node (lf 134152768102564) (lf 9371648634557661675544) (lf 134152768102564) (lf 134152768102564)) (node (lf 1777879) (lf 9372081028500401651824) (lf 1777879) (lf 1777879)) (node (lf 9445872513900345131196) (lf 90169080578056) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 50031738724379) (lf 810737553727979550) (lf 9002758795676143108132) (lf 50031738724379)) (node (lf 4094074909) (lf 9297996768450533867548) (lf 4094074909) (lf 4094074909)) (node (lf 729121) (lf 17247158292) (lf 729121) (lf 729121)) (node (lf 3326229) (lf 8560036924712169029644) (lf 3326229) (lf 3326229))) (node (node (lf 270367) (lf 1080959575597105187) (lf 901170) (lf 270367)) (node (lf 47834058006599) (lf 927833887450136616) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129856929839) (lf 1157559255793827878) (lf 62129856929839) (lf 62129856929839)) (node (lf 3473729) (lf 7453376396575170412558) (lf 3473729) (lf 3473729))) (node (node (lf 11068532865974057410572) (lf 1135020366734786638) (lf 9076707920249398837318) (lf 11068532865974057410572)) (node (lf 5436465225) (lf 8043708256622689763380) (lf 5436465225) (lf 5436465225)) (node (lf 1144050661371822262) (lf 1157554860700041298) (lf 1144050661371822262) (lf 1144050661371822262)) (node (lf 3506545) (lf 945866977925742612) (lf 3506545) (lf 3506545)))))))
set_option maxRecDepth 524288 in
private def p38712 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1adc63f850906ce0d7c01c803b007a337493082ed097a33f461b863718e94c3669786b10d6e4dc4558850906e60db41af806102f62db4064829d18251d56986835483fb1b3c3aa81fca6f7060c072809f26f31c3c40d86f0a6ef31ac0668c12a6eb0bb461b476b907a1daa9b9c5bd0b7e09f4606537186e60db428780eca6df4b340a0536d903e1c4e3e68712a6d701040064143860e050a9a7cdc71afe0db41af8d41053a4d3a379c70f10361f1a369c6d30de54da63fa9367907a1ca29b2c5e926c71d8c405c82510154d8616e92729acf06440ca8d66a6bf07740d64261832a1ad435986b10b6217f42ff85d7087a0a14133841b253209829aec03b26154d6e1b6835f05394a1e0c99286a6b31ad435985230bad06b60cb81aca6af2acc2ef8aaaa6ab14a40098c9ca6a7177c6355351857a4cb25c7c6b70d6a15043588c7d15622e3c625852f002e3272942cdc9250a36029a7c28f18254d3636b86f6a6971adc35a81df0a754d2614f829118251f463e8851ca68f00c4927c51d249e0eaa9a2c36d06ce09e2386c71f10661c323fdc6d30ff54d0e23e932ca6830dc41b38210a67f1ad435885fea67b02ec006533b903a1e5e3fe87968ff308342bd46d18ff21b443ca839aa6731e5440d87f8a66f066c14147538dae1d4a99ac1a70421387e2cb8e1ea667010c006533180aa0032997c24908121682996c307098a184c33a932b902e4ca64198830a64f144c1b9837100b602e2992c1a70505307636b87149837384c6f384931bf5304e35886b5183a1adc60d8c130a724c8e2948d9ca64303fc98fc6371ab94c7695f8816a637208c3e8531986f200d41d547b3807e04ba3c4c2e9025d1b0e20f80050f661fc436146db90461b6a3a5c74b0f120e0a98bc0bb007e003298ac27303494c4e35884eb0a2d4c4629b862ea5df4bb49774add84a6069c0f54ad995b20bec17b8adc95b32b641828afea61f0d54308930d90321df2985c35f0a1205e2984c119022a0032983c313260b06240a453018a064c0434853038a064b0c980c83b0f854bfe0c48117029149061b4835924812a06035806915014bf62d985248257092c10a41298256001c09452fb8a12142c1ba52f98b6e0a822d7c6b70b5d4bde543806715294bd63bd8354a5e7112454f52f18b2e163a5aac3b107a52cc65aa806b00d22cc25aacb5500ce2f4a977c1c303d54b7e96f8354a5db065c0cc81eaa5d716c42ff4fcf851e3f3a974c03b00bd4b9e2db85fca5cb1b5c3e7529383760a72381d2930e0520663688818a59b140c38f88330f8904f6966813c8f9720cc3aa46d58daa1f2c2815131a252111c89852e385561784970c35525864b7e3bc883b907a20ea96ec3b1097144ce4128702a25b44cc24a912c8e2f203438b52db8d3217fa96cc2530622069c10752d7831603bc2878374a5ab16dc29252d3834e4b46188827a81d3062c0744173830e05ca967c5530a494b3639283550daa1e02965cd871b0a0dd26b8cd6f1ae20dd2964c33305cd4b1e2a48fda81df062c07747b18f421ec2960c30725811d163a292c5901a1baa3b6c83d0ed91a5635484d70d294b0e3548694a5831aac262835502861dec95fc8330e3d4af6357859f25770d543fd87fd0efd209e40688268f7320f43dc52b98fea1ea641e87a88fcf208c3f347d38fa6147295bc0d1256b1d1c382c7f10e094ace35b86b30d6231842c18c5aa56314241b9835f024205da947c5b9251d1e3e3e0878ea55f175c21d46cd8d9a1d2a953c74b070a1e2636687908d7b1af41bb878907094a2e1bd92a68dd3209437441b983264a2c0dc52ad8d6e1ad429c47658f1e1f043a446c58eca1b14955c6c300094aa61bd8445254f0e1420f92958f1220943d747a1901a1e82930c6b30d620d9c1af9261252a0b9c32f46b98d720012941c19325054a962a2851c8e7f1b3439f441d86f61072951c36d06ce09f292fc00524be069237cc8230df10436017813302194a5e0c99296a5430dec2df8263253210723dac7c10f691f5e3eb851ca53f147420e87d78fae4a763f887b2a52b4a546cc8509097236a41bd819309164a7436287d70a3a0f14923529d86f61ecc20e47438a3a1d0c41287d2a5370dec20f826525331ed43e08766a52f08840dc5295a4c21acc35885bb24d2196a949c8250ec54a460c9829124e714749398264a51f1ad4358836d06be4a3614e85fea5171d0c35e876304c94a2609980c6a50f09843b186bd0e8606da942c28f1a854a0e1488264a5031f5c28e527f8ec249f64118734a4f749e4939851ca4f309bc131524fa49e1e8293bc27124eb147413192738fae49c63f887648d7f203435f526f814200e4046526d8bc22fda935d253075d49a61b3835f05cd1e963e087a48d830eb43d086c124cf1afc0025253a4a61e823cfd2550f3d499635a86b108c217f2931c3790a39495e92b8742a4c3155c6c992611a951b2628e87d90d8f1b243638004a4c300dc1bc8543032614743ec86c90d8e064c002525f8e6a208c35c40518266014292ec0390019496e1c292598f12495e35e86bb8d76001292ac8250f11494e36092518faa1472927c80d0fa9493601180a107a5492e4128742a4930ddc1bc8dd2a48f15146d15245832606e2921c19504c110661bd8418a4830664114523f880a091c296859ea47b0dc41b681bb03d9) (ReplayFast.packedGroup 6 0x2df42ad8553097a0bb41c4807901062b9c5ca8cb901e300f435a86b30d621a9c287837306da2e3c078804d14e629d45378a470a5211e49a84b958d661ac45df8b2b176e350c5d64b8f8a1e0dcc1b680ed00452df60208b6d8a260f4a58cc0410a260f4c35b86b30af51c3624f86b70d660dc41af870d008a0ee41da83bb045e2c642bd8da296330d9c1b9814b007a1acc3588b19163a157c56f4b1986e64c2c2898371016a00f435986b11632157c53a8bf918c201340358cac963300f43588bb1172a2cac5db858501f23562573c03d0d6a1acc35886a716362c745288adf15b21024124855f15ce20c436787f70b4214a45824ae78d661ac458e86a70a1219d433784c10c6212f458b4ab1a5761682538c03d0d6a1ac461d852b16f91c7e07f80f716d11c3624f837106ce01141e282148caf1ac432b8ae68db318dc71346578d661ac45fc8bed26422f4224fc043007e144c284844b87ee0e2204ccd7b1c1e0a446e0403d8d6e1ac41b98367007a02640a68b188287154c32f40998d621ad435b8c7d06e20d7c1b3836d093e4b5c558851306e600f405c8a710d6631fc04c81430b7e30346258b8f0026322402693251771050e04c86b10d6e0dc41af836706da34bc24f92d719462ac204cc513007a050c1e9855b0d621ad435b8c7d06e20d7c1b3836d1a5e127c96b8ab1057a11f41b980b914e21acc63f8307098a0604353850f0a1216f421b867510621b3c3e288170c1e17642348c6b0892112c6628c9b0132140a24fc1431a5e1acc35886b718fe0c1c262803d0d6a31f435385130a1e14249b88ab108fa0af424f85bd07a6156c21b867510621b3c40b860f0bb211a46358449089a0e2c6eb449f8d661ac435b8c7f098a0c1c007865726e22ac435a8c7d08fa0af424f80bf2546303224fc181093d195e0a186b70d62143c284837306da0d7c079817716da03dc07c8c3718ea12f432b8cdc893f0394386813e8287050c35b86b1093e31d40218d2f0e3e1adc35886d88e3f1adc3588a2f0a1e0dcc1b6835f256203b45b68ab10192032c6098c6b054217e41db85248db328bc00644f58a1e1424250c38908cd127e35b86b1093e1324635850f0a12132c62e835f06e6133c5b6817b07d6119c20b86b318fe13140a180f3073a13d4030807d14e2021c5f9823b0e3e1b643de84a10c62122c05d8043026204b41b382e88e3f34bc35986b10d6e31fc18384c503020dc41b6836706be1bb438e809d027e003c06d92d71561127e35986b10d6e31fc38f8c370c6e127a38fc71f0e514986107857a8e530d9c1af82e8893f050c079839d0d661ac435b8c7f060e131435a8c7d0d4e0db41b3849f0f7a1b6441793730ce11c7e2458d2f0d661ac435b850f0a120dcc1b6835f0aae19642db85bb054211a46098c6b019a1ca20a1cd2f0d6e1acc358850906e60db41af817716da050c63a80f926e22ac40648c130e3e35742ab92f90cb11c7e35986b10d6e31fc1b3835f0c6218dc9ba41438d621adc287837306da1ca435886b706be1424697837302ee2db4359850f019603246358c130286108425d84690aae17e432d414382861c7a66ec71f0e5303b4558471f8d621adc1af85091a5e0dcc0bb8b6d145e143c06580c918d6304c21084690bf214920a4c307098a19c4995860e82870d9c1af855705d9045e0498024807b1acc35886b718fe1ad463e804726e22ac40c1847d057a00f4606814324c2050c35886b719ba2db49b88ab1030628bc1b98367029203cc01d93090e3e003461b882f022e0c8c36c8c750e52133c0b2471f8d661ac435b8c7f0d6a31f401e8c0d0b7e0c0451786a700764c240068c37022e31d426086370ce1050e35986b10d6e31fc35a8c7d007a30342df8cdd16da4dc455882bd08fa011c51786a706da0d7c06580c918d6304c15085d90bf2183c40b86cf0e3e050c58c92eb0076003405d85d719f9050e0c184c5017e050a975c37306ce05226a1c0f9263d00f601e8d428e9f1ff43a74d43a6e2009c5c741fd88c20a8201ec6b10d6e33745b6937115620db41b3827904fa066c0d38bb9007a304c064843703fa1dee35a86b125d507f635886b50d6e31f428785091a8611a49a9403d8d661ac435b8c7f060a33745b6803d0d6a31f49b88ab1057a060c02386a703762fcc196823706aa07f43bd533f8076003298ec35501c61df4387c81b0e1d4c36289837306e201fc05b4cdd86da0d7c66e82a10d621adc517850906e60d7c0bd925d0d621adc1af850906e605dc07985d90d6a31f49b88ab1057a11f40c180470d6631fc35382a501762c6467e84c5060e16f40a0931d0c1d337635886b519ba17fc2d885b919fb143c21d4cdd982633f435886b7145e337400652619632131405f81430e1a038268dc77d06a9328e65180db1a35337635886b50d6e31f4287850906e60d7c66e85df18d611a405d817699fb0dcc01c935c99bb1ac435b93711562143c2848cfd0176350c2348cdc99fb14241b9835f02ed0a961b98367021e052201ec6b10d6e4dc45588a2f06da0d9c697930d007a003467e827d0d6e1ac4287850906da0d7c152829d182603346358425267e11a267ec6b70d6a1acc3588c0d19fa1acc35886b718fe1ad463e85bf269d33f62eb82a58d6e1ac4287850906da0d7c2d885b5054a11a49bb4cdd819a31aa01ec6b30d62)) (q (ReplayFast.packedGroup 6 0x30446c146bf80661afa620c6090bcd2dd635b8b75188214bc2958c3e98831adc35a8c590a5a31025eac4b107792dfe35986b1095e19625bbc5e70f1a203e3f8880e834b06440d248298fe220a25b9c6b516e52dd635b86b516fd2dce5ba8bd516ee14a45b94c539b3211146c64c4f8cce07f2132c19504c931361bb83808e6b147498d873497171ad4358803d18f214ac5c54c178a1212f405d84b697c72f8c5da86b318262f8c31a8c1698971adc359803d18e618d46164c498a8a4a0261ec377070a30de2c787ef0f1530ce24d86910f7e1f3442247d58a96199c9528643104e1f52615c377254e4912613c6b30d62314c62a8633189d2fce35986b117e62ed4615863318511fbe40687ee97e71acc3588bf3184d30960ca927296eb1adc35a8b749823372c1478d46981b06549b041b98c6a06e23afc2230e621f343af4c0598be2f7c2c18c5897bb2f746939285052635ca5ebc68917052e3635b86b50d662e325eac52b0a5a2f5a5bacbef16ea14bc5ea4be586ee496a20fc7d7083d2f769428291052e34ca5c2c743036d2e0e6d8837106be0db41b38d7126924b2a5bfcb83170a14a45bf4bd38d12164a5cac6b50d622e525e2c6b70d6a2f7c5ee852917a52e565ca8be50bba176c5e24be58d621ad45ca8c130bbe2f923f6c8250fd902661b6835f053e02646094bf99c5210dc7044bf398ca18d463347db8fb614725c6cc7b171a14bc6244be38d66304c607863318212ed631d863703f92d7e5d5863517692d762c58585007929ae3ea92628f371adc3588b5f16ba160c59946eb966229aa35fc15100ee001435f86ea8e2b1e6c38a4bbf80260904026937a8b97172c2924bbd8d5e091c29685a09773095405a4bb18a9a163c1d587a50fe52e565e4926d17c52e3e20a825d016d167e357859e970f17543404b7d8d660b2c2e8862a829b06240a64b1d84aa085258dc3070ce52c669b3870a961316dc9674b0185862aaa573c50707a52ad60c082f901fe04fa559c26f04e63f92379c2bd08fa140c37980e09557120c0764aa58b6e196a3a5c74b036d07f695681fc94df0aec0eb4a698b72499237bc47d081209240c285290026027c1cd86f70f371e143cd4831817610ea399c7ff0deb1f3437a46d98492102404d46cf8b6217f227acdd91a72111c6fd41fd8d621acc35a8c8103fa00f21b9c03b267907f69918c4c81e3148c006408186da0d9c0cb827926b101e635a86b106da0d7c0408c13086e4d6c15081990b6217f429284f5076601e46608cc514de32ea03cc51300f20d9c1b9814d086e0204609836d06be0a842d8935b0332149435a86b10bfa1acc27a83b307a6156c1b885d7268a06ac0ee80b90d6e14e4399850f01da16f40fe80f10db201343678013175d1b6601e86b50d622c6c9aa8b0481e31ac453080f114a11b3e03c836706e605340408c13007a1ad4358836d177a2b7c05f8ba7175e14a464e827926964d6a0feca9314fe01345234081886e2a9203cc08100f216f435a86b30d621a9c287850906e60dc41b68367042a083c2ad8197029a003405d8a6901da1b6453f8ab3156a1314183867510621b3c40b8ae718261dec1588469155607f423a860e95cf0db41b38371041e065c10a835f054216c42b8852494d3020403c836706e2083c0cb800d01760db41af8d331a6a0dec5348aa58a1e1424142877b14e711a41c546d981b20d9c1b8820f00f202040cb800d01761ccc1b9814d042a156c2de803d0d6a1acc35886a70a1e142406d8a7318261dec066846918de31b458786d9017e14ac60292d9170d29ce1b38371041e065c10a86b50d660db41af82a10b62175c29292d90aaa009c64b8c9b192629be1bc82608e670db41af8d0b19fe344c1bd873314d3304c13082a08e670a14149877b1a3d1c960c182bd08fa03849b686128e3f20dc386c7cd0e491b6615e93428caf16c429241fd8d6a1ac49ab4081a4d202020a1c143162e2c040828ad082871c7c5a980f91865020628480810286020403c86b30d6214242d9865b0a42155c25c84290019050e21b84ba8103020435986b10b661972040c36706e6052c358851306e20d7c04080831866050c05a930b14d22d4c07c8cd700ce08bc32b41438d62020c619836706e6052c040850f0a120db41af81431aba127c6a984931aaa03b40bb8d25154a2d4c06480cb182607f4615449f87d60e220a1c6b1186614241b9835f01f205dc5a940839a9636dc16e8d8681031acc3588b1d162e2c0431b8db680f316f4358837306e20d9c1af849f02961c340208079042a0b9c53a814301061b6432b80810e662c5c5808ad1020a352a399c36706e208541af82e714ea050c539843714dd1b661b3835f05ce0dcc0a5803d0d621b645738c250b0a33243998d5895cf0d9c1b9814b06be0b9c36c86b1007a352c07f8c570b0a3324399c1331a2d1b66358803d0d662c745848b171602161436c408386ce0d7c173804114ea050c03086b30d62020c04286570e662c745688b17160218dc0828d5c82871acc358814294eb1acc3588509097a12e42a985bb0cb51cce1b3835f05ce156c53981810d661ac43538c3d18662d4c26283070cea133c19680f91072059c36bc6d70e6529ce358871f1a9529be3588c3316a603e46a98d550926357203cc70d00820d9c1b9849f029616f4284835f1632) (q (ReplayFast.packedGroup 6 0x9442d553a18b2e4b5c2b1539f85860a7a9cec09101164e6e12780b8a7331ed420c4cd78436335a9cbc3d707554e562228384a7270364013539189d60fc269bcd391a6e0dd29c7c671271b4ca497a538b8892106a9c4c28503814e1e14881b6a70b0cdc1735383850a30929c0c24b03554dfe25980bb25a53d0614b8f40a6fb07dc6ec537786c60da413e537584a608529b9c29304c93316188824b06e9330e6628cc306e94d861f092b90b3d4d762d985d50cc14d6e1489242a6b318242e1535784b616a29aac48701d94d4e12b85aaa6a3099c0d6534f85224ace0db81c5256606b29a4c41300494d0e0a780d6a67b19ac2608782a65f11141c1532d881a0e22995c1df037d4b7e96f8692a64710f41c641e383c609d613a81aca643104c5dc4d598892356298fc43d07154c6e27386a4a62b198c32c830f0d094c4618a8684a6170b1431542a787b20eaa151c2a706b20a8a97cc2911cd14bde245843d25a54bae29e8539059e18aa972c1cb1c7112962528516a5c7198434283570d494b5e3f387d0a5a716ec21840a38146017a960c3d925771e3c1c252b384ce490a535c3ab0f4229aa958c4110b554a9e20685aaa54b0ebc3d8c7b1083949e693c83aaa547165c29952a1824e062428b529385263f92942c24f0455197e15e87828cbb197c28f865ca4ff07240d052798f464a7420d527787ae0e12939d13301ad49b63988354a4d3206442047738e621dca932c47f0a2d498e29e8539059e496e240862aa47f122c20c4fe584de490a70ac5e70a5e06da704c0a1004937c61c883829bb307140d54dd7850a07140e041a983ba06a2419c8330a391e7e1ec83ab0f3e0e126c1d2950835357606d80d50e0a4aaa6acc293197535563638d538ece490a699c2e31a65351e13a81db0359350e13892429a670b941ba4d278c8a1492692c31b0299205e40b93290ce1347e0ec81be9a2f02540274d1387b22f92685c26704c533fe2228449205533760e981a099af0a140e14823892a0e241c583d5087a0ebc3d8882299931ed439e4cc186321a12649c26d192532ee1388cad8836328e94c9242993b0f541c44c9b812a499c372804e992f09bc649d243191349fc0d24c81838a31fe10d81be97ab1f4c5dfc80b0bcd2ec6185821496371b544224a818c12171241ec37b000920ce3da841a904b49541c14703a4861c0c06a4823892a106240dc3d90709203619592e2827b060409e4805832a49da401c407177d1ff61bc8bb082931aac0a446f383061bca3f8c6ab265909861bd82608fd3065495047e595024bda3efc18125811f360218bd48e4b1ab439247c18d562c6a3dfc6b526211e1616092928c271ab430946118d5a18420a0c181028104fe0c0813e8d231aa434846938d521a4a347c6a90d1d183e356860e8cdf1aac33741a1832206821c1c3770705068e0c881a2833f06440cf409f830a027a04dc1850135166e357859a8b431abc2d040e583060392070c18301c1038e0c180e28ce31aac33846758d5619d2336c6ab0cd919ce355867287570de41d543ad86f20eb21d4c37907510e9e1bc83a6875f0de41d7459d8d5e16723bac7850ee91c9e3c287268f331f343df47778f9a1e62398c7cd0e6100163bb80048ed31ddc3b447098eee1c2237fc7770dfd1b8e3bb86e28e371f0438d47078f821c1a37ec7c10df91b9e3e086e68dc31f0437045518ffa15423aec7fd0eb91d5e3fe87568f77206c3dd479590361e523b7c8330edd1ef641e87bc8fbb1fc440247198fe21c6237dc7f10df51f6640687e88dcb203437247cf904a1f7a36ec8250db91f2641188028f8f208c3ee45518fca154228ec7d90a39140e3e785028f8b1f2428147c38f8e140a3c0c7c50a051dfe3e1850286ab1e041aa46cb8efe0d52002c6cb000930ce35584cd0c661304619441b86f6106a0b2c17f02c9059e0bf816682c705fc0b1409d830a027263ec19524f1098e0ca8262836f064c0db41b5832606d21c2c377070905a60bf816887eb152c1fa4c578aae315a5dec40517792e1e3598b86977306345dc4aab83162aaa36cc1850db12ad62618ab498eb1abc9974c7383224c5256ec2c715b931be16392d298db2d7495940b9831a02e2059c18d016502c60c680b0816f063405b40b5831a02d20a3c189028d052e0c4814a82f7061c0bd4177830e05da2d6c6b70b5916ae35b85aa8b531adc2d445a78d6e169a635c6af247d03ae0c580ea81db062c07641bf833206fa342c6b30d0918be35a862e838306640e041c38332070a0dec19903791a9635886a48c5b1ad4316462b8d6a18aa314c6b50c51189e35a86268357065c0d541a9832e06a20d7c197035d05d60c3817482f3061c0bc46a38d621a8a350c6b10d411a7e358869e8d071acc34146818d661a0233fc6b30cfd19f6359867c971f06345c74b0183162c023bec1d506aa1df43a6c81b0e991e0e1aa850325ca1e0a3bcc77906a9319e1aa87850f050fee2a7854723350fd62a291c084670fec28383f4845b08b41ad823298cb08841ee86be97a7152c5e9474b86ee1d2a3adc83d0eb51d2e0c9874a98bf065494d4c438d6a1ac401e8c5f0a52310a62dc54b0a9e37c2552c6b30d622a92610c03d0d6e1acc610863518b53186344803c98bb151c2a58e1498af1acc35884b50b6e19621c0d2590701315622683849823) (ReplayFast.packedGroup 6 0xc45ba8da903ba15346b1819114d51fe61e285130a120fc23f4cbe901311dee13981a281030f5c6d440798d6a1adc29c8d9d078a364c03c877b14ea2fcc55280810a4e026435b86b317ee2f8c6028db7127a06ec91e928f0ff215ec96c87e8980b2fcc55280810d6e1ad435986b10bfe16e42bd8db7127a31bc3f4cdad1b321ad435984930fd230bc2df8c3097c72fdc03c877b14ea2fcc55280810d6e1ad435986b11b5a30142ff85b90af636dc5da8be31b32097c3f48c6f12791fa635a86b30d62301c60487e91815301604c835f0f0a29d403c877b17e62a945fb893d1b6d2fde03c877b14ea2fcc55283c50a1212dc2dc928f17eb06642924bf3832a1ad435986b106ce0d7c16a82e905ce16dc32c85fd0bfe122c259843d050a4a6c6cc4a7586e20db41b3835f25951dee03c83c501321ad4358850906e20d9c1af851f0a42154c2ff822f045606ec1748db7127a12dc98b8a7481030f1404c86b50d620dc41b3835f0b621dec2fe80810aa608ac0dd82e917e624f46e58261086e382a5f9c509084212da040c5b101012e2e6cc82611b0d01e671480791b622e2c5e9c54d1b512e2e1bc86b30d620f4465c80311b0e06543ed86c10ed2122c32e82d526e634ba03cc0791b6d1b061bc86c0810302042924b89838a4d42538c37b06f2379421b8df2927b24f45384b7b86e20d7c0cc822a94e329c45da8b8a927b1adc35a86b3127a2ed43198c35187214ac5bd493d8d66312c2f2852b171218d45bc45e58d6a1acc63b8635185d01e631883c50132086c358837106be364c6d883790a9e17946d6822f045636a40cc93ad007a2fd403c8039001a305c3948bf717e60e341ea8bd30fde300429585df24a2304c0dd893c98031ad43588c79176a30ea5fbc4250a1e14242344bf58c62144c28785091b1a0fc421b83d7096e11946298c268bcb0f146c9854f0bca1a246d44a39832a361a2f2c609078a364c1bc80990d6a1ac451c92810fa6203c3e785e50a6a0a140e2837106be070411547f98d6e1acc3fc4befa75a36a25f6c6b30d62307c623863518892fae6c1838497d30dc41af822a97cf0d9c1af8aa518ae0b9a5bfc5bb16fd2f7e0a8807697b71e3c6264099878a02625ecc22103692f5e01986c6979724cc49f8583123d2f1e4c5858113012f060cb852483731acc625858303722f325b9d3290f01108e63a87330db1107e29c8d9c8373160c2114099883e02645e082851b521a240dc8dad16e60f4403c4bc1838636a420f80990bb22f5a04cc099180214942a98db68373107c2ec81b8883f026460085250aa6107c6db4b95832a147220fcdb116e6026460085250a861ad4358837106da0d9c1af8a690bfa10f49658d931b32065420f4b5da55a367251ecbef0d6e1ad43588c04883f0de4249841e8373026460085250aa6150c95686b50d6236745ae8df71bf218243448a3d03712d7604c8c010a4a154c2a18db706f206e46d845e38b022fc20dcc6b50d62182434485e51472203c940409981322e545b9409987a20f146d481b916ba02642db8bc10bc632cc6b98d77006206545354bc18a9a316c6fc45e3878a178c6c940998d6e0f445b992ad078a2f046d481b916ba1ad41b6835f053e02642c18587178e2f2c6de8d771bce0a443048c18979736a45b981b917820f1495683d101322d742c383790bc632cc6b98031032a493a2f1c37907a236a40dc8b5d032614743d283ab006232e204ccb5d007a02642bf85e3178f36046fb8ccd03260de49a345e38d6a1ac43048a39147a4a04407931f0bc52f066d68b730b6216cc6d483d1275a01e20dccb7303722e565e081c283732dcc0dc8b95179629a43588509078a4ab425b8bed18361ad43588bf7178e00f25e5c6b50d6206e45fb803d255a02645e3c52917b506e60dc8b958b6e16ec1b6835f053e143c2848db108d22e520dccb7303722f069d7838a884718d45f541b99b521acc35b8b730d6a1ac428481b914d216c43018423178e30445e08bf10c662f9c1e284b69783304421e86b70d6a1acc5e08bf50a722f642948d7b1a720a3c6e04bc18b021ad4284863317822fa45ef8bc9876212da5e3cdc71a820a3c6bf4bc18c662f046df8d7306f610640c987b50af92f0631987e91a6a0a3c6bc44238d6e1ad43598bc9178e2f2c29c8bc10a52384c6fd8e0d1b8218cc3f441b98d66143c2848bdd179606e45ca842308d106e65ee8e2d1b9206e46c041498c6605229d8c28f1849345e0168d16a75f17e49d54c9b805a326a9d6cdb70d1236c22bec57d0a394d2e6d88d9d0d124d2c5c147e98c6a1fa29d5c36d06be0a8239bc737249606da930d257036d2dce9568b729c530f146c946e38dc61e425b9c3c516e6364a600c3d118012dce5b98da898871fec4214c2187ae3632600c6b70d660dc41b381970a4249825e2c1dd037d2dce1e285130a120fc46c683d716e62f146ce4b739b3a144c28483c507e231b46c683d706ce0d7c5b98c430b0630046db82e91841300635a86b718b227e4359850f0a12154c2bd92fd0a4a0f442dd85b725b211946008c510b7e176c7144bef96ba1adc35a86b117de16045fb4b7396e62d745ba468b86e20db41b3835f1ae1182e0e78c908b3b09242048307098a060441b87ff0ce619d42ce85a10c161a2c1aa53a9858a18b29d3c30d02954e9618b8214a747)))) (q (q (ReplayFast.packedGroup 6 0xf4c02381fd007a15241bc86b10d4e092420486f700d20eac3d3888b0f060c1c477800491171314582466b808e2cac02d8a5b0dee2d620b0c8230c1601e42898a7507a6011c01e81fd0abe1ac40b08b2b15a2016c18384c514b6050436c86d30e45058623e82bd0306144c03c8a7507a6011c01e81fd0d4e0db41af80c90196304c530805b1116092420486d90de21b4c40c81610c1e176415041618cd619a436581610f89222e53a8d930a9217941bc86b111164eac534883317092986289807914ea0f4c023803d03fa157c04086b10a1e25a456f8bb3060e13140a087230e1a1b4c41b86d90ce229842de8053001a109421d48238a2601e453a83d3008e00f40fe855f0d62017402c8a9314c21bdc5d7460b94ea00f441184370c162d743048e1e8c171794534841714ea4ab401e8e0f0b2e182a411cb851b2600dc53a8549104617925c2ca75255a00f46fd85971c05020695680809467167c3fd881c8e53064c5c2408180f2368c0408bd30e5114d62cb8c60810317943948a691b3a02046c9854f06f21ad435986671b62182451987d325021f3c3ee853526b2071413381ad00f21ad4359837106ce08446b1819d17751ca66ce80810c62142425b8d931b32124c3948bec8bcb17945ae4bf9851e490a5f9cc3101ee2c525efc03317bd2f8e374807497c3199c6d1473583221cd40d14bd5806e0eba5b8d253074d2d4e40c87c2954b4a04538d2712485297629681a094434bfc00645e383fa1adc35985e317c1284e93e81a48ffb199c6d647eb96922cfc0668a848f4718cc5a946cf9b6e2fbc6278dac8d17144c2a4850907ee1adc01a8b5d0b2e2fe2305ce2314d2380a2f2c5130a120fc46c98a7501021792152c2a524b917966c686b71b5207d62cb83d7187d02060fa837106be0204289850907e236a451e822b045e066403c924724921adc35a85e51bd2374c6de8597032a3164940837f07a64a7420d8c6924ba10946f245e5984201e435b86b518b2165c6d141f59b52364c53a80810d6a1adc2cb8a21193a0de43d192510fa61fbc3e792f10a62086c0e281bf0d160714287836d0c1603b4013408585262f52040c08117c614a4367852f0bca36dc24586b50d661ac41b6835f0cba02142db928c810b149c1b3835f05ce2a94289850f0a120e241fb838b262e11a2040cbe30a5200f436784cd08f214bc29380790d6e1a9c289850906e20db41b3838917e602140fa8211010206fc5b884c1261a302452e8047030a101c1208503269a026c03083f6810b2f8c1c485130a120fdc2f28db71b261acc367848b0d62197429385290a5e2a9404285430a92284c292408594e22f8c1c4808517e64c3410d83d50a4e14a42978aa500f2144c6d18da90b1e1fac1e987e70ffa158c01b81f71a964c2402f4a7197c60e24289850907ee2f8c0e186cf0916149c294852f154a179435986b106da0d9c6db865d275629a4538803f001a047c0448c05035e2e2c13e4c05a64e2fce5f98be30712144c284802316da02841fb4b6d80f22db25fbc5d90d212fce5f1838b17e62fdc0e0801f06ce0dc403c82110d9e122c29385290a5e2a942f28513180e301498492e907a530266d18d6303f232e2602c6b30d623012603c3670d661ac41af82e7180b19746db4bf797c62c041c54bf39722077458081c097c71ad4358850f0a122f8c5f985b70bfa2fdc600c43708cd2fde287843b17c61ac435a8bf30b6e17f42128d8d0a2614245f986b10d661b3c2458be30b6e19641f886b50bfa10f42a1852f0a52149c6c98aa500f2144c1e98bf7005600325fbc6b70f3e2fdc1eb8bf993ee29aa5fbd25d19e92fce2f28db697c73634294803d1b62176c30485130a120fc435b850f1b2636a46d683d7086e11946284815902a20ec3484b9183ba009a5c6c14d024929c635986b10a120d9c5384aa58d6e0dc41b68197033207b44994a7189724b2432e46cf8d9e29d2509c0790b6616dc70b86091c351b3e29486b70d661e8c5c686cf0f4715246c946cf8a52364c1bc86cf0fb64a043e886ff253a1f9c2b18305142613143d14a139b260de4294803d08f21a9c36786c10fb64a0428e80370dfe4a743d283a709ae284c3d1c41d1b3210dc6d68d070b7e031a367c36d06ce065400083ad0f3a1e8c3f3929d0ac610740fb8d671b7e06bc21b827c8bcb18c42f2803d14ea151c55286330cce1b3c5c84a1383021b041d3803107fe4dba367cbe31b5a29c435b8a1325024a7421b86cf087a2fa620c8d988d9f00f435b86b50d62318c2ed86cf083a2fe25f1c6310a1212dc5e9c4371b592e4603c86b70d6a144c2848c711446305c25e933f07a52e365158561944e15825bac1650dae140a552c6b30d6e17945138a2b14ea151c2b0c7d10fce15822f2caa500f2368c294866716ea18cc6d6863106ce0d7c17486310a1217945bdc437096d2dd6318850906ce0d7c6d6843705d212dc6004aa59b2614a431886b50d66142455284b718ee124c6cc4aa58d661ad4519854f06f210dc3e887c90b8236b253ac0791b4524f696b8564813306ec0d54079878a364c1e8809900f22dec5e9838b087a0e2428983c50a120fdc04283d519720034212803124f236623fcc1cb0369020635a86b3171a14b42948b9080f3363404080788fd307740d540798fd21fe495680791b3a0f441c88cb91922) (q (ReplayFast.packedGroup 6 0x456040803d0aae2f9a041c7e903ba016c012403d9b5228e4306837b1b6e01e462e851d0f6a29d40dc803d03fa157c2cb836706be020c27a82e90b6218346db80790d620dc49a58211083a2eb4245811489eb36b46db81b903fa01e45f041b980f2368c51c860d06f636dc03c8c5d0fae18340418bef0b6236dc0dc85090cce371c319863506f601e462e86b50d62106421e93830c0506e651c8da90c1a0dec6db851309ea06e45da850f0af9144e0418bef0b621ff46db450f887a4e62284c60d06f636dc03c8c5d0d6e1acc2b041b989ea36dc5da8da90c1a0dec03c8c5d0d6e1acc0dc8d9d0b2e289c94f41b997de1ac435a860306be0db414e86b50d6e14ec5f786b10c0613d46db8bb51b520d9c1af82e9010206ec28983b1037113d66d4836706be020c5f782e90c1a105c04086b70d6a1acc1b88c350b0616042cb8bcf184608ac11783eb0a1217e40dd8c290a7613d2284c6b50d62143c28484670c05183630680831b3216e45f7460d810636dc03c81fd0c1a16c42dc8e050cce37fa306cd9900f2368c04185b50d9d17965f98b668bc703e457f4535805a1b1a041c0790106368a20fcbcf17a218cc5e641158d622ed431a8bb6810736a46db8083083e18cc08a803c883f36dc0418bb50d6e1acc1b3835f03fa107c2c182e91869107e35b86b50d660dc41af85350456107c5f8453583fa2fbc6db8083176a151c35b86b50d661ac41b3835f0bfe0a141748bcf186a274c0dd85970a7630946e0451398da178a041cdb70d6a1ac41b8836d06ce0d7c17485130cce07f45f792cb0bfa065429a80830bca10f40ca8db70a8e020428e87b5022a312c2588be8883f165c20f45e581021acc1bd8a1b0962366229ac6670d66274c3ea45138d6a1ac428985fd1b6e020403c86b106e20d9c5f78db1007a07f45c185350abe06649a5852504220edc5db451386ce36dc35a86b306da144c6d685d71b6214d49a582788a2736b42898a691715144e287850918011236299937d0ac510b60ee81c084c307140d6415f927624cc2af891c81030204697415d89b60cc4980411f86621a4a08cc7ef0fc102066d48a75010204562cb8b5c8103144c03c8119032e0f4c130811524ba020408f838b0bc9047e35986b10a120d9c1af848d085a183208ac1150a2614241b8835f07ee08bc51e4081807a1ad408c819704c201e428983d3023e1adc08a8b6b0662136c53a80811b26143c284836d01e60dcc0768aad019631a423485d90d222114398816700c20f6c345411f8a120d7c0bd8177023e4972090c70501a104660408db716da04842f286b50d66143c284838b0712046421284690b6e4d1495741198a26142408c41218012002c0af4119a4ba0fda08ac121022a0464130815f02ba182c214860c82bf1ad435986b106da0d7c0af800d0332148c14e89b70bfe2f720aec15d0d4e098237bc7d30f9e4a8a353c36d1b2629d42a4837906e20d9c1af8d991a0e4b2c0ca86a71b62176c41946a786be0d9c1b683712596366435a86b10b6e2e2c2ff85fd1b5a0a1421e8cba8cd720ec349460d8d661ac41b3835f05ce1972305c0bb0966049a08cc11916d9166655c8b2901fe2c92246c2e70972197208cc1191b51046e21084b8823300e41b8835f045e144c28483f70076048408c879b19c605446a541199b260f6c671411586ce098408a811902364c1208cc6b30d620d9c32e81192609045613086b30d62123432e8599022a00322ccc6b30d6214842918658822b0d9c08a9304891b0d9c51086b30d620d9c1af85210a46196c08e82e6824314241af817702f600fc090811f001a1acc35881618a42148c32c81230cb504860408d230a120d7c0bd81210a1e0db4076816101b632a403c851324990a96050802282c34ab40408e1314ea1adc3598aaf0b2e389a090c50906be05dc0bd803f010204841838160824314241af817702f600fc040812102c305840af4261810236da0b0c50906be05dc08780bb023e382c6e5816104c233f20b0cdcb1c16143c284836d06be0a842348e2d05261124578415f94ea1adc35a86b106da0d7c00681610332148c14e85ff17ba25242af89b2824301e4289815f07a5047e35986b10242047c32e415f898a04c4284835f02ee03cc040804702821c3441b86710b7a14241af817702f600fc2f2815f00be01f41c4415f8a120d7c0bb815f02f5058603c81610019057e0af807924ba05860cb934082bf143c418415d8a120d7c0fe937102ba05ec0bb815f060e05820afc0790a2629d41e98061008e00f40fe855f0102364c35986b10d4e0a9402e8a7f02be29440c1847d0242047c05d84090dee1b6458b865d11164d34705848d0a050a963588969054a2b7a0b0c0790a260f4c0798061008e07f401e80810bca04c426281410e461c3436988370db219c42de816100b601f49918a6082c31ac4287888d06e610ea0afc8f126622b7a0aec0790a2629d41e98047007a07f42af80810d621a9c305882302c22a3453f8a9302fe0c1c262814100b61c8c38692bf148e1b4c41b824908121b64338815d02be0d54306878082c3208c30580790a2629d41e98047007a07f42af86b10d4e060c15e847d02c219ac0ae815f11de294418384c502821c3495f83550b321e02528cadf00b62942477c15f02ba364c01a847d057a060c289807914ea) (ReplayFast.packedGroup 6 0x24ae041897f14c2208c11382250f3a24ac4fbc8d5037124ae4bf8083044e1e744f0819522f63a844af878b22fe45d453083c522ee0f5c4fb892b0a5627ec16581ac8f3b25fc54981bb0f392abe020818f12ea02441a284ef0d461a94510c55725a927860ca917b22fe45f42cb8ea112be1e2c041917513b227841eb85a922ee094412e804101191e2e0ca8a2122fa0f548bf808322ea31343c3878b0f8e1fbc4bf8a61032a2abc8bd81df265606ac0d688d50382089c1258b58955f25fc28d92a319024bc2510c3d5032a45fc750897f22ea298428d8a210b2a10344af8c4d0f161fbc2c7821b2656347c2d6495f92fe020c0ca917514c2208c1c8888b22f6257c46a8aae94430654750917514420e44445853d22f528861ea819522ea31343c587a114412abe0ef932b131206ac113824b037128861ea8001032a146c1e28aae92a725fc0ca828516d60a6c8c1904712a628825b5ca61032a2a4c0d581ad040a2d6615f92ca952725fc530819503b2076c9654851817645e23f3c4810c4d1236223841a81330afc0e04083832a3d8c8ba897f14c245fc1ee8099010612343f38bb90fd202ca3f3c40f13b112364bf8a6110460654246885122f512364bf8a61032a0e4475093210fd1020e4bf8a6110460654428917b091a0e440418ea0891b208c530897f10a2024c0ca8f6322fe0f7462687870db61f1c3f3848d041a1fa40d58ea1038a006a428c1df16d62e3c29e448d832a45f4530917f0a3645ec2cb848c813306544bf80991d422d64530409990a206548ba8a93013225fc5308195072245ec0ef853d07a2046620893a28133086c0ca8f6322fe0f744bf8a61189a1e1c36d8099041a080c8be822f02322db204cca6112fe02644bf81c1032a071400e8953208d2dfe982805e952706547b1917522fe0f745bf9047032a45ec1c88c4d0f0e1b6c4bf8195152606fa5bfca61265625fa428c1951ec645d44288f02944311345104b6d867607025b5c1dd265606b43f48b5d83820cec15f803c90a325fc530819510a23a845acc1dd004921464bf8a61032a003c04a8871072245ec0ef895f094a2142595c2c3038128b6516885d90ba0f6c1ee91ce90bb477c1ec91d4885b0d142778178835306a415f842c90a302544288871002e2172594c5bf20cd28b67be8f7707ae3de24c4c1df058a07024bfc195032644f24bac98912ea25fc2c589f692eb160c2c089749407138432a86a09313280c516858513112c961a18a50962f197433185b30d092c1620980b895e3165c2b14adf8cce171a556c49325492aa6249841c951b06bc16381aa94ff0f148bb479d832a29840c9913d0f3a0f541b1917f155245f41058a8d155a2b7c8bb83d714fd2b7e2aa857b078216b2556c19515522ab48be4ab983ba2352554c55b032a064c89e917f06c6298446a81df111645ec2d48a758b2e27823cec195032644f40e0888b032a1e7453a917c911706540c9913d14c2077c8bd81dd1d42208c4454a75832a29840c9913d0386086c08c917e92a7036c7e848d583560c440d6479d832a064c89e81c1032a29840c9913d04162a348bd87e91d42208c0e2879d11170e448ba83890716102c359479d955229d4530820b11161e745568001032a146c55c488b832a29841058193227a1fa475086db00360f440d78f030626222c4a9804d11a92b46530820b0002065428d878b0f422ab455cc57b0aaa2abe1d59176955b29841058315035d2aa60ca8193038644f2549c1c5147a3f4253ac19514c2064c89e8a8d14ea070a0dec1c503792a360ef81c094eb0654530820b032644f43f48ea122f61e6c53a839114ff0e248ba4a758f3627623abc7570ee129a620583f694c306440ca910294b713ac3514a5189d61a92523c391147b036c00e4a3989be13942184a27895e4b4a510c3850d6a035250dd3a90bde14924a7c14d025123be19e88e189d205ea468c253061606e208cc1950a3607140ef917b25e20464951488b832a099c13b8315230223bc1ea819512be45ec3cd888b11c214a4468804d129d257e0ef853e91df06548c083d50c0e23843cd81df0355238600081950a3615ec2aa917707561e743e485c491172384026895e90631bfc3db4823832a36123fec18d0316077401047e1888e4a2a3ebc2e902491f560c6818703162aa4521806915111e6e20682510b591c8e20885ac8d9f13a40ba46b781ae0e1435ac7090f211ace23f86b189ca09fa353c33709c6048c0bb468b8a9e12641d7460d86f249aa301c193051e49822fcd30b0bde4b3a2b0c5f52615145e240862c89ff11fc210846889fb13dc27e84ff0c6a0c949c74513863e0aac97a450f856e16fc307450989ce0cfc2fd86a089eb0c642bc8682894b122416880ee86eb097405c4371891203b21b6d2fd0d090d9e244862e807b00f4662435f807a4992178c03d25410bbe01e84a4850300f4699427f807a145a0dcc03d06e90456177835705e10206140836104fd01e602182e6807b020401e855716fe01e435986b106e20db41b3835f1b320dec08a8db1259606e4245865d05aa0b9c02183bd09ea36341f58da9045e491c6129291050a070c6b844f5810200f42ab81b909160d9c1af86b30d6219741738043077a0f545bf8d99022a36c40fec44517d506e603c803d0102155c5bf8d9914720dec6d49247253d))) (q (ReplayFast.packedGroup 6 0xc8418f8b351686315e0dd8c5386de0d741154c5192be1a12627c66901ee06340c38a590a2a0dbc62782491605313e33480f7162a06340c38a5905f22a2c0be8d1b06aa1c3c37a8b571897004c2038c4781ca30fe099809e962b061c35786ad16c6306c5b24b038b562d8a334c18906ca19a458a86850b9e2c0a589c011048a27640724b0383120dbc28a8669162a2a2c58982bd08fa2c0c2d78b111877369c6cd85971b412c0e0c48b130d5a0d9434285bd030e2b24191818d149e05f428a836f0a4e184c2d588211622092463382f705ea2b6c57693350a75257e285835d0c8e195c3524669830e06245648323031a293c545851505f6257c58986690a4e30fc23e82bd0d5606241b5817d06ca319c41086130b7a16fc13e8aec8cd3199415e847d0cd219743558189031a293c285817d0a2a0dbc1ae85af162209246338821160618442ec86a4960706241b785150b5e2c0a334c6ab0312063452781871592107c285817d0a2a0dbc1ae8e1d18761a840a184db0cd2149c2d78b110492165c96f4669830e062456484db0d560634527817d188a2c44124840918ce1e0c41086690c25311628a836f0b5530ee3558189031a293c0be85150bb230ec29386111042319c61fc24104922b6c9a98b109877107c0c4851506de16bc7088b03962214a4581495f8cca2a2c4af865d083e06240c68a4f186e329c61cc013160530de0c6818b0045257e285835d0d4a061c0c48ac9151617cc4af8af2986b142c1ae86a2985306340c38a5304922d32613c18703122d3c07c8afc8bc7061c0c485e294f7061c0c4818b14f603e4542441f8c62142c1ae86a3083d308e36c813301c1308658980f716c92d7e07b84c516cd2a2e0c3818903162a2c07b8a7c96a71ab415e847d16a6184220fc3650c621a0c0c68187031214540a18c111816299c20f8c21048209245af9353185930860c48af906ca18c43418c31098a0c1c0c38b4b09b60cc40c58aa1031a299c354817d1842307c203847b0f0530860c38b4b09b6062c550818d14ce1aa4288817d05720af415a8b79185e2ff460d8c2d08122fbc293859f183e1ffc23d86d4983714541b78c198a6e16ba20fc3650c621a0c0c38189028630446058af918620c1c5a584db0662063453386a90a2a0dbc2d58c2d0b060924204841f03162a840c68a67030e2d2c0be836f06ba08ac11780611826303c0dd8b7900220ae404e8c178da61b2a609c0c9055e49b40b44c11830e062431d86350bc9302e0c381890c66178e2f18b509813111420d4c07841209fa085c717021530162748176980311cc268850297e3009c05b4bef8596174c3174bed84aa02e25f4c03300092f9e21c827e97c3064c0024bb78a9a00d45db4bdd82a203425e9c5b70aa6198a5e8c40b07792f3e2a985b30cee19825e6c40d0b592eee0638bb981fe098a5dbc37907b649aa5dac7a7075d1f3627786a08a3f02ec3e684b10a3e10c25d9c55726292ebe20586b325a52e2e230838c96db15143e847efa4a21fbc97849fb86f64a7a3b9c32305c21dcc0b347b1891627ec5b68b8b000600ac0c683d1030e36446d0854901160f543d883a6975b077c29e4b8b94c22db61d88b6c8d7b1af43d74b8783f206825c2cb85005a00cc6584b85995600bc66a4b838a8a4e82543c18703162a1c0668b5a96e3023c66f4b6d878e00ac0c6818701162dae65b802d19bd2d66223828f19752b460e2853e955f06340c3808a952706340c383eb87d6022a4fdc9fb1b2e12c46a48a75805e0f1c65b4a619b2200d466f4a4384da49d24fdc18703120d941ae802b13f6365c3ebc0bb0c161f5a4fdcd91006e35224fbc6150bad27861478d74800732dc0188d9080030004001854f16e124f6333893c93b31c3c68d498989b60cc40b3497f860e19c24bac6150a7d257e0648d2a8d8b1b141324099858e0262106c20d035d046e26e811a842f295c0648a428427084c1b1821692570afc0d648718a9a4e5a3cec2490812167a237c2bd08fa038c9bc809c88d711bc282846a8a37019c196816883e70b0412681bb03e50dd6277817a8417125c20e420988fe0e2a102c20b040a06e2101c203041206e2041c97f010606fc530938106e9020e28d897f0106208c0ca917f10e21e740e1892b071a25d44a9c33f09ce17ec352492b87ce1acc1c5479d90e21e744bf4871832a29844bf81dd1d4207647b1892b1e0602c404a887092570f44495488b862a2e1a438c88b10e124ae530897f111606548bf81df22f6146c53a917c8f3b089c3ce451b92fe020c530851b03b2077c3c5d32d0b59146e4bf81bf04a20dd64bf81bf03820cec530819511aa2d640d641a98b5a046620a8024810729844bf8119010606a41138bc4835306a4530811912fe077455c8b6b038106a6530897f0232020c1ba81a9044a2f120d4ca6112fe04640ee80830352089c0df41a994c225fc08c81dd0106065496581a9042a0284595802086eb29844bf8ab9023325fc0418a6110460dd40ef932b044e089408c853b131227da08cc97f14c20dd4995821b032a3a844af917f22ea146c2ca8119078a45dc1eb8c3718990dd60ca8ea112be1e2c8bf808322ea278449589d907ae45dc02083c9078216b41ba8251011924ae4f081951d42257c3c5917f12fe020c8ba892b155e45dc1eb89fb12a6070a4fdcad11899) (q (ReplayFast.packedGroup 6 0x157c2cc83d30422011c0d3809f00222ada24dc0fd030e04ec08280ff03120d943428acf05f613040a9818d14923114565840904921abc0c58a770a1605f41ae82b509361a942ec84c90f861e0c40c831f0a1e2afc62c8acc899306240c3818b14ee11dc23e8ac716062b3224dc13b01fa04140c3818b031203fc53b82b506ca1a1456782fb0982054c0c68a49188a2b2c20482490d5e22f4083841f104605f40a1865d064a387471283550f0615742c0879908ee20cc535849a8923054c0c4813b01fa04140c6818701fe29246228acb08120924357818b14ee107c0be85bd09222b3c26082fb0ce220dc36a847708fa2b1c56685d316062af40a182b509f912462ea83650d06054c0c4813b01fa04140c6818701fe29246228acb04921abc0c58a77083e05f428a836f06ba2af417a82b50922050c58b83250aae0d5463386f5108e1a4c2c18abb045e018436c804707a512460c4818706ca1a0c2d988bb0433191c2924153827603f40828189030e03fc45d850b06ba13242668491091e132c56381430bee2b1207ec18d030e14541b7815314a603f420485ab169903f628a836f0b5604ec53d8219184e11f40be81870312054c56084c30e2219a40a184cd0daa1ffc07e818d14a624144118b4d0d8e16742be879c8b3b061c0c6815314a604ec53d818915820864613847d0e22130c0be8669028613345a686d501fa241420f882306ca16743418b170a861b222cec1870312050c2f1865d0b3a165c7124669827629ec10c8c2708fa0af438881870312054c56080fd0986241420f88230a1605f41b2851506de0d7433486d5103e20dc2d586a5169a176430785bd0d0a178c3e0855d0d911bce60e934d188d19a609d818702a61324248848f09962d245a381871206142c1ae85f78d4a1a8c2fb86690aae1492334c50b0a2a0fc42308de284331c440c381530276062433486f3043213242668b491606050a388c18702a6240c20f818906ca1aa43558c85028631445a846f3830e054c09d8a7b08f62d12334c187031a294c1b6c4071689086609d81870312054c56084c3031a294c53d817d0daa140c41b934d183a08645a68c1b163e2d1412282b91895086609d81870312054c56084c3031a294c53d841f0a220dac1b2859504920db42de86850c5e178c3e0855f0b32086459c82b518962d1210cc187031a294c1b583650432011c04f80110506069c58f421986ca0dbc10c81a70a790db60c3818915820d944bf8b510697173c342415382760d940a986850696173c613434b831204ec07c8c4515f630ec303853882a704ec07c815314f6107c32e818d0312293461b8ca702bb004c57a4153831204ec07c851506de054c2d58afa82a7054c09d80f90a1606241ae86a50d4617641a58c2706da130457f864702b90db609d8a7b08fa0af40c6818901f2293420482490d5e054c267817d06ca0dbc5a987830daa14ac40f8ad30c1e16f434285e315b20c0499a8ae88697142c1ae86a5031a062407c8a4d0812092435784cf14f60dac0be836506de31645818aef15ee03241578d3b08ee34f42cb8d370c2a1a1469f933d0bc505760c488cd06ca130457f85cb0d09054e0c68189027603e45268a7b030e0d2c198815702a60cb4194814315c22bbc6228c5915f6309c204846f0022315c569413b8cd214541b7813b0b5630b208fc4db023d056640b86128277062c3348aa102ba30bc23e82bd06da062457c818d14ce061c5a5817d06ca0dbc124840902b62fcc3418685027604dc17f8303026a04e45fe8bab26f6004499a8b78827727240c38b4b03120cc44af8142826f056420482490f060d5409b813b0dea1c4c36c815101c10566124815882b7092423e82bd060e1bcc0acc15b02b205541aa86f50e26308a379c307098a1024124847d057a1e0c281815702a64d3436c81330de505761b6866903162a840c48af9031a299c0c38b4b083e14441b5817d06ca1c4415c82af056a2de46078bfd1836316461681430812174c342862b17e6176460f84c508f605721b6c6691392061c5a5841f03120d9435486ab190a050c5f9864706d91c463348c3f16ca1c440c58aa103122be40c68a6702fa0d5458a8c1e987f061c5a5818906620ca40a18c59181d2d960c4866915f2061c5a5836505fe0c1c5fe8c5b17e52c5638986f508f6312a388c18d14ce09141248b79183630b2334c187151619a407b8711162711ec5ab4b038a160d743a7c5f10d491d3662c81428e23061c33480f7031a296417c8a8b06d605f40c48365162a2c84008824505722c0c0a18c4516c61abc2048b13063e2d0c62c8b650a561c449bd809f017e1bc459e88190e9a184c53785bd266d1c4615c82450022061c0c4836506de011c02681330b32039410c871103361d3c5374b1385720914008835516261bd461f4b0395160ae40c6818701ee2964122801105f205f428a836f0d520c94589835502661bd404f840916052c560c3866901ee063452c8a8b083e05f40c48365162a313c1a482af057a0ad45a18b65167a306c5b1840918b2050c34685d90bea2d842698691108a1b545af8c5b8ba21a12346c187031203dc62c8143031a296420482f90a220dac0be8b7d0c5a4c2c5af8b670cba149c2de8e2b0ce220d441b87fb0daa1a343ce4c598a160d742f986a4989f19a407b8187189e) (ReplayFast.packedGroup 6 0x13cc57c82fb0d56056c5648323031629f40c68a4f02fa01a41a6cc1315e631643cc82bd0d961b4c61c809c83e717940f981378c62142c1ae8187031204ec2f280f5026e2be216dc5eb0a4907ce0c480f515f20bec355818715920c8c0c58a7d027603f42ad851106d605f4339882f107220ec63382af057a0ad4579879915da31640a184db0d2217642e9862a82b7062407a8af9030e2b24191818b14fa063452788dd027603f42ad851102fa140427c840914d615dc2b485730bca2b640ad86731072319c15c82af057a2b5457987990a6e286a0adc13b0a16061c0c4835d0c6204de31a81358d46050a07ac13b01ea03dc0c3818d14b22a2c0ad834d026e0d2407e855b05b607cc5af85e50f8204d441b41f3827603d454580f702b60d3409b818703120c8459a831f1686063452c82f901fa156c2b98a6b03e615e42cc434f837608aa0f9c409009a07fc3ac87cb0dea1fdc04f85a1001e004429381f316410d360c3813b01ea03dc07e86af0d5629ac2b98b6682b706340c3813b01ea03dc52c80fd0a1606241ae824104921664535856b0aea056c35186a5040316dc330415b831a061c09d80f501ee29641248a6b01fa062412085990aea179432e81531b6504de0c3813b01ea03dc5458b13030e04ec07a80f7151603f42ad8189026e0abc15e82b516861e6459e8c59028604e42f28b5f0cba30443e08837105e20ec0ad84d316c217d449e868d14d5056e0c68187027603d407b8a5902fa1b54204869114d6176449e413981fa14441b28b7d0ba22f4c3404137831a061c09d80f501ee296417c8a8b02fa0d5409acb1516ad03d609d80fd031a061c0be81890a2a0dbc0c58b4b1542299c07a8135027208043cc86ad08fa056c5e78c3502860cc409b834d1859056e0c58aa104021e6423e86ad027203d40c68a67030e2d2c4e4813b01fa05f40c48365069e30b40ad813718620cc434085cd8cbe050a1a7c1871696272409d80fd0a1606241ae834f0662050c1a8c6a316121a921a7c18b154208043cc847d027204d407a818d14ce03f40be851506de0d361a685270b590d36356855b0fe2184c61888210aea319c1208baa840304e409a80f5031a299c0c58aa1027603f42ad851106d605f461f8201190618bc2938ab1185a1efc5bc802900223282100c13b187e04e409a80f5031a299c0c58aa1030e2d2c07e855b02fa06245e78c3502861aa41008c2d049204dc63384f7107219d42e78c308403061c0c4813b01fa2f3c61a8905028504e60c58aa1057a0ad43cc8bfd0ba6062c55082bd0f320abc38882b916f20d444e480fd0a220dac1b287bf0bf230b434081390bc904d607e83650b7a04d461886810aa62724288843b033f16ec2924135833e1e642df8bfd03162a8415e818d14ce04d45d5804d048216f407a813b01fa156c1b583650506066c1008c1f162a1d620cfc5bd031a299c09a8bab048204e461686ab01ea062c550813b0a220dac0be8c3f0f7e2de460f82b9162a0d5209ac5bd031a299c288836b06ca04d42f2819f048a09245bc8c2d0f7e1e642df932517f9067e09a85e501fa04e42bb8c2c8273131435580f5031a299c0c58aa1030e2d2c09d80fd0ab614441b5817d0312056c20487990c5e30fc2938c7510021fec63382af0e22316460f814308f6136c3e241358af203f207ac13b030e2d2c07a818d14ce062c55080fd069a0d3c181813905fe04d41838bab17fa30c42ba8c2d0b9a00440cf8b790b7a31ba2e6c18d14ce10240c58aa101fa156c288809f26f61bd423e87ff0f3216842938bee833f2eac07e856f17fa0634533818b154227244e5882300222de436381a70e7a067c29285cd1ad52ac612484091561257e09d8a6d01fa2f3c2de855b030e062461a81430b9e061c0c48ac10662133c0c68a4d14f614441b5818b0bc6302c260866d105e20d441d87fb0d221764316852718ea2bec29b895f15a529b607e8bcf0b7a04ec2ad851106d606340c38189031603fc0828a4914ee30d40a1863b099a0c942e78acf05f619bc417883510761fec34885d90c5a149c63a8acb0a6e257c55b4a6b830e062458880f716c524f60c381890276142c1ae86a1028614441b5862d151606340c58537005229ac49e8011002e29b2535c18703122b5407b8b20920b2414288836b0c5a0634533818b154214dc5bc895f8052004449ecca7194a1a2464f49058a2a0dbc30a85ac8f3304ec3cc8c2e8bcb04ec0c381890bc9205e19286908f474a2437c86b88f33061c0c48c208e2304ec0c38189181e2cfc07c8aee8ce31f242e3466981fa154c33086630332197e2a98d268bef16e423084308b3b11f432f458d8d1217a22aec1e5035513f630a85388993185429d449b8fda1632000c0010d8112462a3893c883f0af423e930e82a7054c31b863516d1054e3d18b4a8277061c0c481291a9103f60c38189025235240a98189027603f4082818d030e03fc5248c451596102412486af031629dc20f836509221a1456784c105f6126c0a18325099211ec56144c9830e062c0c48a770a2205f43bf878310760abc15e8691157e2b342ec930a8937062409d80fd020a061c07f849b157a0d943428acf05f613040a9818d14923114565840904921abc0c58a77083e142c0be851506de0d7435286a3099216dc33087810f8a155c99486d30ce6))))) (q (q (q (ReplayFast.packedGroup 6 0x1f022b7c33b0f0903d619c80f48ad70cf46024569890a2fba2b0c041152514061a287cc86eb0d141ba436785a20d9a237c4810ac10dc6168837086db0ce45014351891610f4218434f80460d2616680ec85b7103c05a429986321a0a100c26f04da3ce20bec3dd044230aa0aec35b06d20a720aac44d0705054e1258228828708f42cf413b85ea0aac36541398b0a167a09bc24d067604e209ac36906c609e207ec32f08ee03342f081b301c60a643b5870a81eb195427086a281cb0af430840298a16061c0c4835d01fa04ec014814301ca1a8c3528553040103960c38189027600a40a180f501ca041407f80fd1176197c61a4029805204ec07a80e501fe061c0c58189020a29dc15e847d031a292435680fd0ab605f431d84cd064a04d456784c105f619cc41b88390daa319c2048241026e2b2a09ac0e5064a03d4014813b01fe061c0c58189020a29dc15e818d14921ab407e855b02fa15cc2bc8acb0b320bdc55885291585039607a813b01ca03e453d815301fa04ec07a80e501f206240c68a4d026a2bec014855b02ba0184033815515c105760c68189149a1024124809d0dea1ffc63a852915e9054e0c6818902ba293209ac18901ea04ec07280f9099e00a453d847d0d5a03f4285818702fa0d740a982db0daa20dc2b98349026a178a1a4c1530ab606242bb857315b219cc2f142db81ea04ec07280f9031206342808a4c826b18c4319813483771c3c0714153898215cc2f140e5830e0634529813b01fa06240728c29048204de2bb859881cb03d40c381891582130c0c68a53005204ec53d82bd08fa1ab40be80e5028613345a28013080e1bcc28140e5830e240c07e850b06ba0d42014c0f5027603f42ad851106d606340c3817d0312062c01480f9098603fc5298a85169e039409b862f0f7e2d14293836d169a30a423d86af18ea1ffc58a86d5055e13343a68710826f039407a813b005203e40c380ff169e14541b78137185214dc2d641378b7a00a409d80f501fe03e40c38b4f0b9e178c18384c301fa156c33a88350ff620bc41d8189179e30d40a18c0b099a03940c68a530a220dac09b83490d22176431685270a6e0db42d08b4c826f16f4014813b01ea03fc07c8187169e173c2f18307098603f42ad8675107206245e78c3502861aa4072817d18ce04dc1958710826f1aa40c3817d06de0d74633832f069e2cba072c0f5027600a407c818701fe2d3c0c58a8501fa062458f80e5179e30d42e781431816174c59c80bf1a41039609d80f5005203fc0c5818701f22a140c68a53002209145a7890301fa14441b581890c560db4072809f009a16642bc85710a4a178c2f585ef0bda16dc0a987eb1a8903960c3818d14a60dac288862f06da149c0c58a8500221bc43ca82db168900a607a813b031a06240dd895f026e039453d8a4d005211bc280c40715e911be0c68189149a2b4c008824508de0272014c18d031229345698011030e2b040a8818d031600a4646446f831a06245268ad300220dac288862f0a4e1bc43ca8af505b711ec1cd40e586d6144407a895f0c5e149c09d818d030e06241b2818b020a292453b8ab70572091400880291586327c650847b080e0b6c3a881d703aa066c1a6809d0de21c3c072827305062af21a6c1b1030e06241b7835d00c208841188aba85b706240c681871492101c0c58a7708f6142c28a86f50eee02741cc806106fa0f741fc8ac483e718ec40b4137827603d40dd836b0a22257c317852701fa156c09b82db031a062453d8a4d15f607cc57a42db86d6144407a895f0c5e149c09d80fd0ab606340c38189031604145248a7715962b0c0f9c40918ea11ec00986d08377061c0c48c27020a2b3209bc0f50a220dac0c4813715fa257c3df413781ea04ec288836b030e06240828acd14da1efa07ac0f5026e06240c68a4f04822b6c07e813b15f209242bb8a6a826f061c0c480f5026e0184564818d149e019c0aa8ae482b711f415e931c82ab0dbc1ae822e827306ec1184137831203d457c813b030e2b2408088df104604dc3188c35028618e436441378316062407a8a7d031a293c61c813702b6062407a8af9030e2b24191818d149e03f4288836b02fa027437a813902aa1e6431581f316fa2f3c5768c8505ea0d520aac189031a03d4527815b030e2b240c58a7d06d60d7423780c905422bca09cc189031a03d4527815b013a1bb441d86f515f2061c5648323031629f409d85d902721e6423780c9019605545798b0b0d2217ec0a14139826e062407a8af9030e2b2419188dd01fa05f40f9834d06aa0bdc17a8adb15da15bc16d8138869b062407a88dd027603f40c386a90b9a32120f9c18b031203d453e82af056a2bcc5768c59027104de0ad818901ea2be409d818715920c8c0c68a4f03e613cc09b834d028614042b5809d0dda15a441d8bf68ad7062c0c48a7d031a30e45274569826e062407a8af90bca0bec355818715920c8c0c58a7d01fa156c288836b02fa1bbc37a932906aa19bc15e85bd0c561e62280c187031203d4564818d149e03f4285851500c201a458383c507ed0d360c4818701ea2b240c68a4f0a160d742808b07069a019c5728a5118a61a8c2db8668869b03d40c485e503e6061c2798af905f61aac0ad8ac90646062c53e818d149e05f41a64501831203d42f281f3030e) (ReplayFast.packedGroup 6 0x34de0188eec9a6b096405b4d3389ce1a7a697c54d20a5349e2a6917e9a47071429e4d2184ce07149434d138a9a46a2683c2c1053d33f61a286a499eb009c011825903d9338e1498449195931962a58c648b1f16542c74ccd801633162a992fc98b319dc62c8bce99730a4494b4cb3a4ae4a5a658c02d1dd132ae2a68fdc9953036c06a420b85ba082c94c9282994f12e401448319062106a652d1af0a9646a2650c03700663e2a64fd1970a9e46ba64ed1a30a964672648cc910a9e153491d4c91a45a152c91446c5832a1b12646c2dd238131ce2a6854b21c12c260ca8c728e23002c58442eb86ba0d941758710990b12548b14c83a0a615348254c81857e175a3aac1c515f5183e3aa860e98f340d4149914c98ef151485e4c4b8526312a39dc73b15f531ce41787da98e3402405d8fb698d300cc0a88c69255531b68d185b3233d2fbe5f785fc98d31c1406b4c65a502203c2c64c638aae0ef2630c449149e4dca04cc7fd0131317e2a391c698bb18542fe4c5b8c2a0a660d782990bad2f160ef8b5d038206b40d588d506ba14541b5827d26a61324150409995722f140ee87e9038206b4125833b013206e25aed32b03be06b45ae81aa98a309c456f426184c206da01ec09900791d0e0ca874318a1316632c8c5786721a9262ac0351ed1314e0e286070a61314614786f1171206da627c5492345312e811828f2159311e16e9114833f155c0cf4c4584e2449a608c19103963042620c0bb209930fe1a18a5a9877407c05d907e98730a3c6aa4c35861209f2618c2971fdd1b1614786c4985f184499d8398985b09c43784c29879e09fa613c54d0fb5308e06d80c4984300dc8bb4c1f9816466a60ec0372335306e1b080ec96ef15245bb4b4f969e0692609c1910d8e2ba2608d25717b1303e1f783e704fd0d3e1a78024981b0d6c1084c0b8a9a46ea602c54d0a3916463438590980315247ea4bfd87aa01da5fdc33b04512fe6147929697ef15148a44bf385ba46525f7c601067e296a5ebc1f919352ed601b83d915b62ed25e9c0f301792eae19b817696fb417c05d901696f306441d0c44706ee14743c787b5152e10641d086c895c31abc356853084cb2b841324b778a8a46722e1c6ab0d5a170a5b4c0e526da038a5b3c0bb1f892d9683e80bb20392d8e8d380bb21752d8607d826296bf1ed440b4b4396863eca5abc37724b22a0a5a9c3770cbe0f643d3931896a31e9c4384b4f8dce1cf25a6c26d1fa92d2e1388262960f05445834b4996ee05525a3c4ed02ed1d0656681cb0e8249f457d4b458176428a5a1c0bb1fad2cfe7e882732301158e0fc8562967b09cc8f647a3805e064413987a2967707e46394b398df21d8259bc25905b52cd612b85ae965f09b47734b2184de205a58fcc6b03ab07543a98800962f09bc1368fde962b451c0fc8efc96271d9c1314b1184e22fe239bc73715f52c2e1bb8c64960f113406b4b038e92491257fc5450d912bf625a83bc95f709b40d14af983921cdc0d14af7857e09e257ad0c30a8e42ea579c1c5022d2bbe2a38c0c95db0ddc5eb47c1888a1f02574c26d102d2b961818140959b072c56647c1a6b61d8c3e0876695c349cc3b14adb86ee2fa256cd1b10a8a46ca56ac0a100bd2b4e1ea8a96959f07149c34acd851e06da565c7910f6e1efa55fc447157e2a0a564c0d901892b1e8be8ac58a8a45fa561d11b039e43e2080c7af18be44cc08080d695830a4c9b24abfa52a106255ec26d0de120b63b4882c8fd717e43f54abb8e7e1dea1a4c0a106912ade1ab835b156308445bf4349854a0d240124a7b94f60082552c545234d2a8634286609537463452ec545231d158e52e8562952f111c1c24a93a0a6151482846bd888e1af42464a8b868205da542c4950f9a1edc20c4a83888e0e0a3e0d2550f8129ee01280e894ef137c25e4a71806e3d32536c3bd14d7137425d4a67859618ba52cc189031a017a529c30904f51ce67b385491ed915960d285650fb21ce2528d35b149f4a6420d4a4da6c63102524c7910705286e19981b894070f0c13f49cb85263cfa0f0c1e103810216304808492ff0c34982495f9ece15347b746b1877a2f44358493d97f62cdc0658a969257138c0ba49059ece3d941eb8f6e907320e459d80c9153522ee2a2854b1f3520e606780cd150520de0d1873b94e21cea419c3430d4520be39f87691019208e137880c902f1cf43b3880d834607149c492429007078401347f7859e18ba3f7c4450da11fae39e81a28f9b00dc00247cb84de4d6a3e0c7b50f7f0e143cfc3d5247e0ef23ccc4af175e0ef23c2c26f17f11dde13781a28ed717b43ed47598926153c4fd47518c3617f23a6c6870c091c4625d80288def3dd42a38f6c8deb094411442a7806a0a9a2cec1830b391bce0c18c128de3065455246ef8a8a1fba042c19501091b461bd88328d871aa4406415b8306056a346c1851561107e0c1841e8d1706543614675806a344a339c19124f50bc62a286f6807700ec178413b863e04ea07ec2ad01f919be0c18b528cd30ffc600465f832a2fa2289c2f50a2519760c88c488bf3064436345f5806a1e7a2f7c47b100504e611e81388bdb0ddc5f045eb858224aa2f2c37718a9039623e80e483e313144bf41ef83e20da40f743eb80820faa2f1c2c301d913fe26e84fe8b9b00dc3454599898a)) (q (ReplayFast.packedGroup 6 0x2bde70b818f0916158c0cc8d6f227a148c5218af709c210dc8a1841d0f6e1da492182850c0a318257bc563033235bc5f34a4388fe137413f482b881e0e2231fc2851945063e0cc8523001638942189143031e31821d3c33d053d063e0cc852300163894218914306f6158c0cb90f7031e0e9c2fe8615228a18fc8a09149078a0f1c8a38efd03f22e0a31fc1990ac6148c71283a70c0a0a1489e800b0862450c1bd85210c7e198c32c867705aa451c2a48c248c7f158c2918e25074e17f463c8199001610c48a1913d032e43dc8a7849314321744713899c874f31e40cc85230016389421891431ade0024290868714862bdc70e91411c56453c31f84930a9e20ac3d283a707aa0e3470f913e9c57158c0cc8d6f0cee1a5c8a3914904fe1044205838b09fa44fc8a283d70b2e27e231fc4930a9e18fa57bc5051c4a148c2b186170c020cfc0cc800b0862450c1bd913d14860a1470b924324e22bdc3514e17833244f40cb8e2721ed2bde2b18199032e43dc33b91470cba4522521cc790332148c71285631ade065c71589d11486453c34b8e1704fe185c2eb860106122bda70bca0f0332102c1c589eb1c2e27fa715cc7914320664291800b1c4a10c48a185631ade0024290819705aa19848a78e2b092632048a086171c3b2f4498983bc98f338942b181991ade44f4291800b001214840cb866518f20b5470e86611412453c71582dd0c6a428c50e812f0a0213bc640861704fe102c1c589df13e6385e1bf913e9903175c300831315ed31e633281990a46002c71284312286158c6b780090a4231e433089c9229e124c319914113aa2f441de8439262531e633281990a46002c71284312286158c6b780090a42290c8a786590672318463c869702ee05ec64086010c2e185430c827f228a0a04209840b0716023489f824d004a385a640c29d0be632026e4c2bf058a175a63cc5230a4219640cc800b1c4a10c48a18563206a318434b8c790bae37243004c7983324524291800b1c4a10c48a185631ade063c00485210c2e09fc5e8841308160e2c8a0808b227e30147ac8447258131860cc9035227a45341518c7918c1290e0cc8523001638942189143227a002431881151486049c18682e906720ccc302914d18f240d4630c449135d290e3188199227a148c0058e250862450c2b18d6f0a420cdc174836106120c2c2eb84851486451c2bd841104fe13bc81a829d0c0a31848a64a43833244f4291800b1c4a10c48a1837b032e43dc0c7854714863f22716c11505d20cdc0934e2b833244f4005800905aa0b7409690a29c530c2413c4e25833244f40cb90f71c4a389e1368fc89c4b066489e8e25228610f42b1800b001214847e4841b0f5a1edc37c8769018e098c09882d5025a428c16e80ff229e4d744ce4e25886e158a711c4e70cc5387616a85230332148433286370cc2453a637c2dd229d158e63781990ac644f40cb90f7229609bc6b780090a4238741af84e509ba0e244cc83bd227e450470fc3d7229138760cc8c6f0ac6065c87b914b227a09bc6b7852300160e2c4cd913f1c2638748a1844720693876218843309be09fa70dc2c7059614fa70bc5270332065c87b81ef1d220e440e989269c27265c4cc837f133531be0cb80808ac706646379145079606642b183bf2281158e0cc9147031e0de42a487db24a21cfc3ec8199228e065c87b83cd1dfa084c2b18e1183f22542637cc6f0a1a10449754c6f833231bc89f8e0f88160e22637c1992296383430e913d032e43dc13784110826102c29e8c6f132e267c4cc837f133617c44d28581229131be0e283770332065c87b914b227a09bc0c780090a4231bc13d8313062a017c2bd8efd228e07e40d188c110c249f402486b89c1b104429c4e0ba65a14e2702c12509c604b2659c1990019064e0c9802d1965380e110917e97af490c1368f2e832306445eb46f386521bca361c4d30d85309e1bc8c26980b0de46024b0b83262c2a6ffc3770d8d1f361bc87cc8d170dec345468d8d5e1a326fdc19925a937e60cc865698e70e7463947998aae1e6241ec193107937de2ab919c981715246054df383320dca538c03514e104e6200813895fb010c57e4de9859209ea6f3c26d1fa5379625583bc9b6f00cc7b54d21835e34840d5426586160b9a0cac6770cb1040e2a28f6c8203111c14781950202041c0818264832b0a3c223819525561a2c6db86c49ba706646e5c55725f9372615f829c9873065461c4dc783ca06b2416c4e50c09190e131882d0c8537060cc936a93ef16c44fb458f8b1e348a6dfc6770af536c62228db09a47492c69181b49b7b3f742a28fda8fc3111c6de83a3074a1f826dec19517ca0e7c3454afd8aae2bf26dbc705020a035a080c447020210626c0cd81220936c66d1841b0f5e1edc925876904c24d6a6d6c76d05c136a614792b284c3099c12f82609b47111452792829b3b15548be4d9988fe18026c9c1ad035e076c101429b8536089c0e14d8da31a15548c34d8780623c126c0c0991d4535fe2088d729af7070c2ff86011af3139c4194d778a7e35ce12d85aa9ad715147964d678aaa195a6b1c547231935562aa85aa9a9712548d14d45a32a153c8c34d41a32a152c8c74d3f888e124c1eb928a9a7b125c9004d3b8d1218fa639cc730a9e43ba69cc54d0a9e47c25eac49517a9) (q (ReplayFast.packedGroup 6 0x29626efc73f0fb537165e092489b57061c0c484b10086049a6b2c05525d12c661e3805482c72c640b14d318b6e1802684c36b030e0d940c582831a6237146b28d0904e620e241bc26f106d366e93e877a9aeb00bc3634d718db61ae26aec43d0fad354e1bb8cef036934361ed8bd58a9a2f521a6c34d19e7353465ecd0d026632f2677c6c70e91322e24587d786f61f5a5e2d29d19352c0e3638b0295c749543e947d78dd6106238bc10d0e2e48b203cc36506ba12bc01482e700f21f5a54ac26d2511298e01f87d6846333a46ba850b031a061c28a836f06ba377c11883f90442298a539c6c71aa501e61b2835d00f1209641287628e7709b439d444b86ee112a525c43d0ce91ff60e487ea85d71ff41754a49962e35823feca21194d0d366ba8ddf0a1606340c4851506de0d7467483f9046208841a68a4b00d22b8a375c0050f6d0bae28582ea8897001452441f5800e495a02aca73247e065c54a852503ea015492b41f5a47e112c3fe8a73178a142c28a83f11aba0dbc1ae822f26562a545e081f506de0d742858515178a0fc46ae822f247e112c3fe8c8f0dd6362a0fac51506de16b428583f119d6322c6778cf319e233a41c881f49abb29cc91f818d030e0d941b7808b007e00e492482151ab316dc5e04bc594e62f14687c46107152f162258a73247e2a549298bc1178a36441bc81f71b4e36845c18d9a952b16e42db925294e748fc0cb8a9514e6343c98b92489a1f29cc2dd8a95247e0d941b78d5914e616ec54a923f06ca0d743eb82e71a1e10a40144a73952a14442858ca7007e29cc8f84d5980724942687c19706ca0dbc92e925099a7111c2268e06982b325406d8d0e96b7142c28a83f3030e2ccc3ea8c1501922d6a2b8ccd30ae2322a5b8cd851b5e365c6d58d591a092abe2268b308dd7366c285851506fa0e441f986ea952b0dac1ae82a108960dbc1ae822f038515c66ae8cd088972abc225802b152a15c2599cb331b9e493c6ef4b3387b20f746f64a9586de0d74115850b0a2a0fc40c3818b1b22369c6c58d2b07b235c454a8b3301962cc22b8c18d030e142c28a83f106de0d741158b7080ab0d941b780550ae2085292bd2490fae494a8e0c12705cd2f0e62680050f212abe1b7850b0a2a112c1f88aaf06ba08ac8e08d90965b16ec5e04a639786298c0348b2ca4a7142c1b2835d05d212dc0144ca78a160d941ae8ca68897495c2259253007e337a3ebc18703120d941ae87d6a4af112c1b7835d045648fc285818d030e0d941738029097a12e42dd8bc1042a337c01c8088a4a70dbc1ae822b031a061c0448cdea4a308545e0c5531781112e285851500c2112a6b8c36b06ca0dbc1ae82211ae12d060a88a87830e2a1c5a0524f87ae0f6c674524d83d614f2924c50b097a2952923c37b06f2378a91fc36506de48f610883d1041d329e1738ca68a6b0ddc1bc8dce8107020c29a4d1f8106347a1c0c08307011fbe04187ee98cb020c632476b81061daa3acc0830eb1309e0418c2698d3020c6344aff81062bfa602c08318092ed60418bb48743020c1d04be981062fa291dc08324bd2bb60418aec95b7020c56d4b5781062d5a6ffc0831bfd2a160418a848f9b020c3e6449181061242364c0830d9119d60418674976f020c5db49fb810627ea5b6c08316d91bbe04186ee8c1b020c3064c4981063122178c08305e11b4604186d08d83020c3604b8381062e0a2bec0830af935760418d5c8d77020c35d46b981061ae2916c08324cd48a604192aa8fb7020c3ed4c9b81064a023e8c0830fa12f9604192508a3b020c28e47d381061f4a002c08300091afe04186be9663020c5f24a658106326a375c18d030e1baa52ac02906ca0d7417446c781061b1a375cb310dd629940398a548dd706340c386eaa3e3142c0c681870a2a0fc404551ed89160b5401451c19b160dac0c3836506de0d740c58da71ae2337c695854d07b608842fa8a9501962cca8b3c2e700510006041854f0001458e1668aaaa2c313bc352514f890e03aa8a2c5bf239111a61c5838909ca11a2896c48514cd1ad6242862c87071ad41c1512b838209340e150f7890e178a877c259017142be0bc8357260942b626b86a90492160497050ab8c021a82854c2c901d934f685490d11a7a47da854d0a9240e126486950a9892a124c86f439986fe0e62850c37f07c1310e2c0859f18861a4a84ec7531041426e0cc829ca0ff2274006507d84aa083a80fc9030019407602c814aa013104c02c83d29fdf06fc14e4c79882a31e27dbc19d1dcd3e6e18982789e73094c9d24f2d8626053270ac32d02cd286e15f8a1a9a3f0dec3634225844a347a49ec6770aa62f3c32d84e10971202e405924b24aa11141488e15265d20e641c893c97732ee420e4ee79dce428484e849321353b9e8968499092e44aa715d1312065301e60383f8990b32148b390ab09324582642cc85092e124c8544c85990a42ba713c3b1097938961c4846a968f02245a3808c8fe316fc3f84e1f85ea0aca70bc4150b590ace159877899470d8c9824c7984ba02d2630d2430ec649540aa4569867609440dc456388fe1ac21c0c3910701063e2b18437031e2bdc283850d081612820e8c1d10345063e70b8199227a158c21b9143031e122c20e87b70ed2490c1428523071644fc81a8c61088e18044cd86150ad1) (ReplayFast.packedGroup 6 0xbae0018a028543000c5f342038006080a102c00304090a2e0018bae8503000c468427f80061aca10bc00306bd07d600182ee83c3000c14041b980064c4a0c6c00304fd062600181b8830f00d4002410983c243dc401410180b62fb203cc1ab0aee14f202ac03f02da4e7201dc4950d8100a62a6860c800701e40c4818d020201e401480431b22000c2a68da6800701e4014803f19be000c1bc80050f4e0eac1ed8da6805300ec28a805507a6000c1bb86c70ece00a416a81090aa6000c6958d8526e61b146d78dfb1add00a601d8d2b030e111c00180290916085a0c3c079030e0624084860b1b2d042602a803b00060ddc00287a714aa122c9278d9080ab01e46d58d97007634ac0018377000a1e4403c844705162b4c57e403b80761454084805507a5062e2a98dfa80ab000c03c81870312122c09380bb248e1b1c3b3812905aa34ac0c5855300aa36149b986c504c6099c0d781f504da31f468041f59ada37ec6af418b80f2061c0c4848b03ea049a084c079030e062401d848b024e02ec65b800301e606340c583c50542381c6fe802307d632640848ced012a215435d8a6503221b740fb8d691bb20062150c03b09160dec52a8187031201e401d848b02520b546c580030d8e1d9c1e28cb71a5606340c3818b00460fac6c28da1191e337c9b981911b5e495c6b0428b8006322c52a42178d163612001c189005606340018b1900bd000e5b58079030e062401587b1024e02ec00581291a5606341b2836f06ba022c044800307660ba411592d51ba62dc2001c079031a06246b28002821301e405d8d2b1a22036c64c4101878e359201dc03b263e362a01dcd8b00760f1c2b08b6b0fae346403c403b820201e40c68187031200ec1b5803f0006182c92380050f4e022c1ea81090d16378c68983ae821336ec69383ae807701540808079031a062c0848379248e008c05d84b3007504260808d8b14c201e4695818d0316008c084857119ca1a2c1498ced19f611849bf41099b222edc6d3403b9a56305401d4101820204246c8403b80f21444285818d030e062428a818b007629f45228a91009a32fa084ca6106f200143d3924e8203494c531807980f249240808daf09fe362c6958d49078e01e41b2835d06ee113453a86c705da00a424583c50212085c03c8db2842f01e41b286830d8e085c38c8d14842f142c1ae810100f21a8428884ff08da06240998717161e18d45864109999e1c6466340799a92040410b810900f20104695818d078e2a740c38a8719a62cc41ea808a8213062410b83c7153a0404288850b09fe11b46958187075a05441508109051632f445e428b8202144428584ff08da085c1e38a9d075a0a844f081099a5605441e3839d06ee2b6c22681090f6e2cc42258c6907aa0a2c14183c50a6a04cc20d82ea8a6b061c0c68a5703162a241b2836f0bde085459342a1842e0f1c54e810109fe37841bb82a0875b34ac10b83c7153a0404288850b09fe11b46748cfb06ee11349148b31253a0f54141841b19d90a0e2ab8a27095e001c1de421789fe14d414183d106d6292410b8ceb19e200dc2a486c8842f292427f853502022fa43d382171bea378470c83d90a924c6210bcd2b09fe14d452480330d7644cc363876702122fa43d387910a1614541f981010a2211b410b8dcf1bb615241d680ff26e636e210bcd2b031a061c0c58b07089a055410b86750faa004c0118c94949313fc0808d2b1ab635346a88d5719aa11342a485f486d700e402a8a588543332c67d8d1d02660422141c4ff150a0dac2888101086e16ec285846d06ba2c44150836b06ca0a0c6958187031634245248838962314546e283d2950f13fc6c54a85953a13fc29a81011a562a1c6f08dd51a9a373c2248a84953b49446a44a87820234ac66984ff0a6a48a494e841b1b2d278627f8d4d19e6042467444ff86ca0d748b3810109fe0e2a3f2cb77183d0d365718a9685d70dac1b2836f06ba378c1e38cc284630f5c2e6410182021f941b5835d05d60a741b789e1046208ac91f4231869a08c24f0c5b90a160d74230860500f21a8a1a6c377078e2e1466f8cb71a92341408441018fca0dac1ae82eb053a34ac288850b0a2a0dbc115834d06ee0df4233923f19be0fe46a48b4107ba38046be81011b850d363f2834d0ac2362a118c36b06ba0a746958db913c208c21a6c3650fca0f1c1ae82e700520ec4175838906991f96653836506ba0b9c01482eb0a1606340c3851506de046c115838b07e2023c3d885350d8e1d9c1b5835d053a34ac21b811b150e336c6688ce5162233da175c19905d616e4292836506ba0b9c01483b706ca0d7417380290f62122c0cc82eb0b7214942a18d2b0a160dac0c385150316015461b8a9d14b237b401c81c31fde0fdc0e28b8b0a6a001435d87a70dba0eb46758c95182a1f9400c4a9d83320bac2dc85252492154c28a83d2950f2ccc285851507ee34ac0c58a8716b6033c0658a9ca4b30f6c60583aaa4af16dc0cb851514422f041e94d199b56365a680cd011a3a37e468c5251805e32da927c3ad0a9e36ca8f6c5450a391c662a3851c821334ac9148719021134160998d048217111c598410982a204248f6810aa47f01040c68187011147c622487d69c0f37546d58d4c82170544085922c9b5702ec6d54ded80aa0dbc1ae822f0072)))) (q (q (ReplayFast.packedGroup 6 0x3240348e3c905b398c734826f1cdd189616782d10c4a224c49380130826217a312c48505960b3c49082d111260b1449180fd0a46002c0cc8197031a18944168ac3071a24bc65e86190bc224fc2708431189e33de1488cf3a0b6111482f4ac3890a03f44168627059e0b4416282cb124218940c6889306d20d642748ac3124d331e148903e9587003c0cc8009002614f442f8c91171d20b616882c5059e03f41658921090a18940c6800f11260664004836106d20d6441684e9124e004c42f8c91016d20b6496818d0a46002c0048521071a1814497869709c213bc49382e9077a24c4218837f025e34f2312c18d0a4606e441688931246065c0c681b909da139449f8ca7125e188e2f08619a0d240cc137909281fb0b3c16282d10c4a186407e8cc70c46248c4498ac319e6063427684e5194e24bc2f0905699e7103c678c85f19d3004c4934ac3859e0b443118cc701fa323c30c8625058a2b0c674818c9587224c49184ed09ca329c49785e11ce1188e07e8c8f0c32188c31282cf058a0b446748ac299db0a4c1478e9e9587063427684e51586226c44888a7019e1d92561c18d09ca13b465387651996280e0cc8197158639b23b2c199032e1d945018ac39cc6072c73247658332065c3b28ac3204a33ae0e9903c958707245614cc781fa323c30c86230c4a0b3c16282d1198e33a4291800b033206340dc84df09da139445b89b90862329c5088ceb189e27bc00b880b052239c2675c4ed123206641b4835907de08ac05b898b111a06cc03380111c7d33a620580fc998f24fc20581b89587073c14891368ecb2b0c0e481d322a903f60cb82d106c20da43b280fd247a225265fc015113d03f6168876501fa214c167889305962264162889b191e18643118199032e06741c4889f002a32fc6634ce583963a1260ac197182a0a446728e8e982b06640cb8e7d04da3942405c19718291d9607e8c8f0c32188c0cb82cf05960b141c48437101626a44938cd3031e280c3b281cb1d01202e40580170026217a405c389031e3a843b2c19719d21d94672826d1246072c72d47659d063a3c7448e87088a202c3b24ce9832e263c4908a030522072c7474ce584da0a4472f4a038332280a66fc1cb1ca1305660a8e8099b70b747594cd5925a249c1bf892e99a7004400b887281fb10dc07e4cd189ce196260ac1991829331e0cb8e81222e0e4488d4cbf9d1e0a4473e4c159d26072c75b4a7d832e39fa105c0f7202d040648f819d128103f664786190c4a148c0048521059e0b2c16282d106c20da41ac84130202063405c80b700b229f465f838d198e138c277807b02da0ef41738663182a03f405f820b12f625dc4b9897d06fe34f2105c18f0416332c0d98ccf197a3ea2667c28f05223ec2665c923002e26a2105ce4d1caa397c72c820b1cc103f64c78921132e25b400b80fc998f323c209835906d202dc0cc80091921330e05f8fa6997f06340cc8009192929f60c68523001600242908899112622540ce8cbf09d2139c26e83bd024e22a4173866314f932fe451889b032e0e34453889f06fe44a48158293222d32f649180cd125d32de4aa837f12b1329e65389af01922432653c0cb019a240264cc8d311b20dfc46b4c9589d232461158090991f0b3c1688026991701fc9204c1f832e248c60f8fb7136103f60cc81b3190a287445480fd1411313e81c9043088a40ea61bc8930366225a614c1b3031d307e4a480571191305646088c7117e23740ce8a7c981f06646834c078d5e091c3bc4bed89aa136c5084be7888e48da3eac00b0012045419a87d4976f06640458091049e0cd41154b8ba306065c889818f1fc223445c58031006a3c4c7b98e09038a1cdc147905691a33ac40cb911323063f84136818f03320a8c82b828f01b6263c468889a975f09b47f04b8b96e22d025c2c9af06fe26a25b8c54d23892dae126822896bb02044cc4b5b8a1a085a5a0c3790d912cf6291800b08ba0e3426f8430966707246a94b27801600244e480f9203d2c6649989370a52249a588c25325d92c3e4fe837f13cd2c3618782e8960f447489c82711f8d2b4e4ea858b12e129f60058009032e3b9c53e812c953b09cc7714a91a00a09b48f04a89832e0c2c10745778aee084a543ca8704da09cc8f34a87a01a09bc7f545758632065c2ba825704212a16542826d16792a167f6826f201d29f600580091c5929d60cc824b045529965fd897c94c724ec2af8932948b291484c4a619a9646ba52cd0b5092642da52bc00915a91c7e38f81f094ab002c00483091c5929260cb8f9a82b3072c0ac4a459dda07e485d4a43832e286e1508080826b065c09a4a039d323b541488eb693c3092404e48d1859203a2415c40b0319200e00585248fab049c18682e88f630a3c3ccd245256a035a3b2c7af0835126e2cb849b0fa51c5e2228a4e8d670c6c98246b18ae23a0474682711c9d15c62b88ebb04e639522b8c26f04da39722b4ced31d1209bc75b456389ca158620582168a6b29dc21845158b764b3a288c3cd042d119623f846487f70fec6278c908a1726ac00644ff9056008a01ec1b50eca0e12001c0030079112e001856887d7000c2b143af800638721d6c0030d610eae0018a4286df000c50d436b8006301a1b2c0031b250d7e0018c2886bb000c5ae42ef8006303a176c0030f31) (q (ReplayFast.packedGroup 6 0xec41d5818d173e121c5478b9b01960af40b2872d0e1e20b4007801314be02e4029800d085212dc2cec64f0c9a149204bc319061e0c545cc832306362b5c07b83570a0e025c2618ba1082610442058b9b14be2e8c5ce852900d2059c39787fb0f3a16045d380dd8c921a8a04bc3fd06320c3c18a831b15ae1ab40c08665012e4d9c390409787fa1ab40c08097257e1c343c0409797320c8c07b816702ca0ff4356894705e6050409f802d026e1b1c54788070b3a11f406e8c8f012e207c52f841517462e6c29485c70c25114e41f83150632114c5cf847f0d2920fe18a831908a62e7c35683610756085c5d084e7174e20fc23e8aab151d20fe18c830f062a2e6431d832306362b5c07b82f306c620fc695869288a70c64187831517320c8c18d8ad701ee1ab40c083611a0a1b5c22986691735114e1b0831506320c6c56b830f173203dc1918d050e5a1eec23a835709862e8434a8505090e2a3c5cd80cb06fe114c2ec85db174e1924350469586320c5418d8ad709862e8434a818c9a0b05940659355151d20fe0c0883f108a4afc39886d50282059c201804700c2341234ac319061e0c545cc832306362b5c07b84dd09c22e7c5d385db1a7a1a54422873102ca033c0658b970bc62a3a69ec319062a0d8c695c5811a3b2e8c683c5730b551c863bf870d88f22e6a15dc5cf0c5504de5cc832301ee05fc1b082f306c605940b3806101da03a41b88aab0a1a11c45d28b9f17361ab40678b97026e297c00f80b516de011c15d852f02821c84386872710320d54334861104722e742ec85db17262c945d341378d5a01845cc832301ee05fc1798067080e2e4c3c092bf0282025c3c182bb026e2dba682c0b514bd08ee033823b0139340606482af01c533ee19b817a99db13bc0bb4cd3804a0f1c1e89008999717843484cbd89a24282647c18308fa1b52645c5f124b5307e2f8931a96ab1abc19285810c6a135c96f49e188122782560d105231a07e4782488da31646342cb918e9073102c5aa482d8196038a312c5b908be10c2311c2211ee9187e24986c085a306fc0e081ad0356000e19d8002858b10cc0c641d7852e113406a40fd95824dca008c2cf05960b14168800b0a4603f431281d70c3e141c28284df09da13ac2728431105a342429186050022329c44880cf114d00460cb8839111a004444c88b70c46229a446c197111a21ec31188689073003c0cb8369191602dc1778839039206cc819898b0bc225ea41cc199032e313c8129037208209bc4cd482d8c3e03f416281d709d6148c272860505a213b416782cb004e06640cb882d1002341441c8e64905b065c44d898f194e20b230fc2cf058a0b4430f889b19960b2c162861f131e0b4407e8197059e340230fc1d70c4a03f416782cb05a212140c6840f081a009c29e861d197a267c30f852d132d187e0cc8e991a3a06cc4b6461d99a6307a197c2931f9d075e31281991a0e0cbc30e81d7191e202c67d818d0c3e33b45014cfb865e18743128c8f1016075c07e8199032e0b2c1688a0307120a3c6828e951132384c06484e911fd3246648916c83af187468380fd0332065c16582c506d20d644c789ab03ae32fc4d9822b12de16148b690fd192309bc8ab41d785a20b144d582cb0c3a0cbc68386250332065c16782a906c20da41ac8c91004232fc4d9822b12de075c0e58585221d32fe1b485ac99230b14165898f065e33ea30ec32f01fa065c16782cb058a0b4430e8c91004e200461bc6b1131d200661b92f91ce11d4e123823f12c1075e0cb898f136625bc123813910021d4c0eb819d1292016c1074c91865e03f40cc8197059e0b2c16282d11922263c0138d049923187419782cf05a2009c6484c9592ee27e42c18a04992306647498c8599da399261bc19919da0a5c75e47df986e226a197cd070c4a0b44242818d065e1f7c60fccbf10a51f7e6838485031a0cbc66986248d87118c1c6432f86d2341c00780b70332002416782c505a20d841ac832f113632442778d4a865f0da4683800f016e34f464a8625048e02e469580fd0a46002c0cc80090a42065c16782c505520d841ac81831a9a13bc0b684e300f60b9c1de84310cc61a046a4832f0fbe27cc504897d143a161436147df990a0724773432f808e26e44b789b7183e0cbc05f87de9a9b0664004836906b232426a4c2f50602274269ec3691a0e18941688d3d1a92005c2d689e29a930da42d688ac9a7b0da4683800f016e066400482cf058a0b441b083591a92226c69e8c911a97148c005819900121484274816d09c601ec17383bd086222a461b86631909352630e83691a0e003c05b8625059e0b1400b8ccb1a92033406489dd09d2241a6a4c3890a46002c0cc80091a3a02444b984e909c606cc4ee8431189d34f60cc800906d20d642778c909a57189416582d11132005c4cb4c95833200241b483591929341e683841305a20b2c167802719f60b144c7862503320da41ac822b10d226640cc800912da02340d9806b1c7d34760cc83691a330d641154d159146005c4ed4d11a2d2074c87e4d0785a20b3c312836906b2066411582c51a12341c0c74d099996226a683cc370366005c4b94d059d263a741378e7c9a03009c3584625859e0b44013862505960b3c4908cfb81fa32f60cb86b09587217c010892d1126248c00488f50116) (ReplayFast.packedGroup 6 0x1eb48de90510f5e469c4c4914722fa1fd41388eab0132443441787b70f7928f62428d98931345f43d691bd0f5e469c828828f1fb632ec21e8b59071646323d7c7af231a10941c547af9fb61eb48de917d04e210ac212905106ee10cc3d7914713120d745fa910d0a862c224c4c377237a26246168543100526261428293271246fc3fb86008f5f0ddc7ed917d04e2105c5b1828f1a861ee43b187671d5644cc9258d75036e3c340e2841716c60d240138f6d01b22f723d6c7ad086e469a3d6d0511fb645f4386918d088e12343d787ad0f6e4954925927d0ed2297c8a38a3d131246c252fc28f1b52490c136910c947b41443fa81091d5526266f88eab1312451c04c910d04da20324c4c7411b524432375c6eb0835251e24a841d006e0dec375483f878e3c3240fc00b1b952056707818c8feb105c05e80f30fea099c136910d035a0d740e291b1102a28f436f929d0f7920561c8870d23191fd67ed8b6320a2308c37c87ad0f7b123420d931f23191ee69218b3918451e761ab836304511dfe0d7826718451dd625883c7077e010c219818d0e6613a4276851e8e6704bc093830d02991c9e12681eb06b208a2390c2bf053e0d5c13d46c18a9e126436040b184b202c238ec7bb10811c361c486e38ac60e2a36ac6e300391a560938cfb025919be2a791ca8cd30d8c1b4827a8c9f0f5c5ed8c048c9b1714322c7c90fa1178e83c846120d9172e1a28cec8b43134c665459d842a2f04107423b880e08ea2cdc3ff197915b603e837483ab2ef400a852d03a9140e200936087c310042c2813925720f82183c4cd0656177434892690c2105062628307028113ee19484d902d113e600982af08f6038a279c12b04960d5c117449d849e02d2197cccf065e3e92229c3430d4110a64c493690f39109e01b802f1e0d0e5601b84990a9e18321a9c2910e6d0b3e29c853d059e496c1c542b7861e06220f9c40708f6004c15a80bf26f504de3ce873313c104a60c084c516e6166206fc2b70c2503762e7862e812f0c6418a809701ba10445d140dd812e14341fe831b06320c5456b818106c21abc06e8ba10986104c2058a5f17362e7426580df173e11cc1bf87c30f2a19341ca40df86320c5406e8ba1012e102c5ce84cb1736104c52f830f17320c6c56b80ff09861abc286850707fa06041ab80df174a11e429486d50efe1ffc3de879d0b022e9c35186310cf204a206fc319061e0c545cc831b15ae03745d08137156a025c2058b9d0996104c52f84c30d5e14341fe818106c20bcc1ab82bb183e17645d383250b024d54856930301be2a3a09bc319062a03745d0809708162e742658b9b06362b5c26186af0a1a0ff40c0830f17320d841ab871d257e20ec3c08479174a0aec60f85d903e62e9a094c49d082e10ea06ec09706320c541878b9901ba2e9409486310c922e9c19283fd0826102c52f8b9b173a092429484d7188504a618c831501ba2e9404b850707fa0d5c209840b14be2e6c5ce824908f214a4094867d0ab60f042d084b70fea105c21087b9173e0dfc268844f0bb2176c3508ba68253025c2838b7b06320c544a283b70b95037604b8315063225142e780dd0cfa141c1e0856d096e109c29240dd86320c544a2859c812f0c5418c894506362b5c1878b9906c20d8c04b84f309f2130c5d080dd174e0c940948ba5090a173c0c682bb0c5e137c2ec8527173a341c5d185812586210c3fd859b0ab619f432792d482530c641878315173203745d3832506362b5c04b84c317420eac5cf84fb09e60bcc1b183570852176c59184e3031a121c5478137174615cc2d481290a4e18c440a80e4826f2e6c5cf85db17320c94294841f049208f452f8b9300f608ba094c573054219f206ec319062a0c6c56b809709862e841ab84e101b9025e18c831502522e9c04b894506ae0272094c319062a04a45d18097173606342428ba50a5204da10cc61b0319027604e86a2826f0c6418a8b9b02522e8c2028097042e06345cf848709a6176c3378a8e82530d8c683409d8c8a086204bc31506320c3c5cc831b15ae140c2638b9b03020bcc1b1809714be02745918323026e211c1a98453062a0c641878b9906362b5c281850517361aa45d381b909c2139c5ce8129173e0dfc1c38d4e86a714142638319061e0c545cc836108f211cc5d28b9f0576137427385d917422e9c31d8690826f0bcc1b187270dae050427b804700c202d204ec503030204da04bc31506320c3c5cc831b15ae140c5cd818106c20bcc2038695012e2a3c23d809d164604de27184ef09da13a45d08ba7173a2e7c31d86a9064a19a43ba82e0813b14142638323013a01a45ce81b909ca2e9c5cf86a901962dd204ec1670e5e4d9c369877f06a6027204bc31b06320c5456b830f17322e6c1b08695080e131c0c083630bc62c8c09b870d0e5e025c3698ba513c202745d182450ae630645b745e38a0a131c27184ef09d2178c5d08ba7173e2e5c31d86a9064a11cc58d8cca8e1b101c28284c7030201a409b8b9d26ce06e42728ba7173e1aa4239877e8d2b1414326c00f002603bc547450381ee03fc59184e3174113de1918166812f0c6418a8b9b08520c6418a831b15ae1b5c04b86ad03020d8c23c84538a06101468e442986320c5404b8453173a0c3c5cc832306362b5c07b894506c613dc2618ba109be))) (q (ReplayFast.packedGroup 6 0x3cc07c82e7061a236238fcccb1f5110165278c7c82870a4438f40e381c610145f681430332063c14882a3135d038e0a181990546038a6d6d0b3088a42da6d3cdad0ef1364e21b8cc387961a12071cbed080a063c14880e30286148c2908d9f14760044242862b0576174c32d898f071636946c9937f26aa25fc6af889b198623226d2c445089241226c9d04d089a0e2c8c4471f8e3e4092622cc4504da09bc7fc4c45988a3f0a621c197188634740cb826d18852fb62028bed1b2611348234d9f8bb6177c4dc4a3b947617844da4d93871645d26bec19920b60a5c8a84d1f806a45da670c1991e823d6a5f6c4050286066415189af031e0a5c8234405828610148c14b9586f6347c5ca4baf971641e24c4c28f031d1c3e0cc82a2880b101407181430332065c15189af20ae357c66e898f175e444a328c00b17163dcc8d08a27093e46b422391928b4307d4969440581c6050c82b8199032e0324067828f114e440466e871f1335038e0a18199032e18c448689190546240419585e10b42210438784050ca22fb44488ca708ee0abc4c480e3208640cc0e4826d11ea23fc1638e2897db050c48c8651121a066415189010bc2337447f9057121a066415189010bc2065c14791010e3f09b41974651921a066415189010bc2460a202c90d1232050c0cc82a312021784291800b0012148432d901f080a329c4488cdd11fe097c8c144058016002480f8199054624040cb906904be23fc2ea808087c306646be41438286364c973800b0b9e12141f08d3d08750f8624287f4848f15cc3424143a5ce004429186050a42050c583866282870e340cb92e71b26174429186050bb2002c00486310ca2369418e835b067602440a1901f121a246448488ff11f6134c348858b10861fec12388f5047219ac59c8ddc848f00440cc819703da149c29b81391221050e0088199032e2fb412392ed03da003c2938537192a0f8438f884110861e543fd8ce112ee276c4fc8405028533866d5897b12e611cc1ff839887c32fb45088a05131627bc517807307c1091e5f6817f032e174412389d5140a269449f898b047201cc6708e1f26ce13dc07980f70d6623c2123c17f0d521c7c41d8da71b5625b448f8d9f048e08fc4c08575128136ae039858b1edd369e4e08999125a25dc11c8e1e9b4b4b9c00885231b43426c3024d9f92e2387c48f4d9780e63dba6c9d2e70022148c30285210cb62c1e199909a823b04746c94a85832e2a145834c95992a2f1e5e3858b0b0a28ba529c19714a5364e18682e6964f2c9c07f80f7121d364635786ad1445363e2718337024605e262bc4e718ad362e0d985851ec1361620587f5037206521f0c37f07c135f6199829e9adf0d140484d6d9c7204cc73b4d698c3a280a6b2c8e31932234c46288d70b0a14b49054d6180ce3e5a6afc14f087a329c067889a8f03061423987809ab713740c64d2988920a5c4d74c8f991e34a47e04d579716487a6a9c4df25b93546838907907b23d2a072c44d23110386072847d26da0382571c3dd0a962b8c1c24c8984de07e46448c7c97372e6c253818c95e315145784d4f890e008a6a6cb2f04e209bc76e4d4b84fe0e2a69ec5b9086133761649354807700dc01d4b1f8a5a2c7a3a5c03901422d1a36dc2cd01d11b660f28078852b19dc1e94289839e0e442238a830e961e1c14a82890db649f43e3801b19ba068c29982410db20bf460b438186ee0e02695c3770d912a2e0458a8b011923861a088e09a5307240e98fcc9a3b44bc13891189a2340c481482711f45341603e817a979314145e44781880e1e02681c37f00d23e1a676c1c303d9337e171865a999709b413990668ba30c542e845678ace121400880dc958703646788ac2997b096c0f64cb5999e3ea2647ce5b19be393a630c6a925bd307e0e481cb1d5119fe1108f3e8c5317246888e9a8b9307240e58ed08acf18a433f85b70b5a0d8c2e485670d0919fe3148c1f0b6215cc33f4c439f8a402c1378fe8965f3bec5978f168acf159c292467f8b5e0d8c33f4c1984be3c0a314cc190c5217262e48c1f8a4a159c2d34c1986d215cc2d7466b8d520c943358e1e8ba30b2c2e8827a8e3f0cc434841418e3e05025eec4dd0a212f06283850d08cd2ef692a9276977710440c64abb84e62a040e58abb10112e9e0188b40974b0efc0c646278866189a5d1c4df09c602425d0c61509fa14fc12d81ea8ddf088437741958b66154c0ca434d86f60d325cfc3770a392e761f18388973710c45cbc45d031919163228a80885f10bc2924b9384da2eea3bac0bb0ee92dee27e841105412dd68f683dd25752dce208821696df11742884b4996721c346c44b3986ee060c0c08d0301861bec37e9229167232d40188d8f078a36946248d9e96730ddc1e883c71b3e363c2a4851c95af129c312483195ae20c2556c54f15592b5e56b8d89088e34a2591c48703192b5e56b838a96370f1c0a34ad7887a20c64188d0294df15841c448318306060441880c290271aec89980d281bf14bc23c80df213a29ba384c70910252ad626e84bc95570a4c6304a8f8c1211341498b48814700e40514a5f892e12648cb476f806a37fa289c24b04220f2410742df85ea097c289876f05bd262615780cd01c10dbe184836e8feb137c41547bd9ce642cc1c890b88f5f139441547ad9fb6) (q (ReplayFast.packedGroup 6 0x3cfa228c901064606642288f3f00e6146a228c90109aa01840b489a90e5a11cc1bf87bb08a103962ec819905460e2c0ac869701ca1a6e6d2904c8a3701a44b7886b0686093c11440e5871603940ac41bb8376121c28d40e59a52039234bcc4f0e56457c22391648a370e2c005815901c6148c0cc80090a42063434b84e108620ebc34d8c4f0a361cae224844d22b9146e0cc851b1aad1a6e00480e3031a148427083af0016148c21886970716056434d8baf1716355c22391fe8d37002c29180e3031a138421881b907161cac0ac870b12021a6c4d5470b85220a5c679469b8012038c0dc818d0d36280c048852109c20ebc005852308620e2c3958159145a0a444d4896f15760dfc0398d291f011ad65c58f908a37111c8af4219989e33dc82b41bb8716038c395851b043205643b281bb0e1606ec28d80e30e5608640ac87650cda1ad428d80e30e5608640ac8765001641a482d8cf3161e289c9c841bb8d6a146c29381590e561d9400580e3032e226c4da81bb25a619240fa89b7086a02044c78d110b7e332c39241bb8e56226c35a89b5057a056423b890109aa26a428d853f0a72096c0e280e30432149c3b28199032e313c55d8505106e26ac592896f0d4a0fe4196835900c24bbc0b4800f03761cb241bc19706fe416c81588370e761c9255dc18d03722aea675d0670522424a60fd0830522417a55dc9ab1202002434d8a0312de0244039867f1e91280e0cc800914051ad6071872b0a3608640ac87650016148c0cc80090a4212141c5818d0372138421883af189e2ebc679829113561ad44d44a03845608b4127808a8d6b0dfc82442198a461a5c10c86008a371cac07185230a361ad434b8a3d03191ad600886b4905b06640cb8cf48a37056439587650a4606640cb86011406146c0f78923126e1c2e2ef90568a37063c291872b0c0205643b290570e56280c28d81590eca002c07185230332065c1c58027004609640f682c70e16416c830844520be4b4c32485d720ce2aec7d4470b8522226c4da89a9131e09b413787250a52385c4d9451b801e148c30081590eca002c0718199032e40cc814902f0522240444d89b51246135423b82bd105a1824385903126ce146c12c81ed07160b1c67f85d7205a1924969451b92020664004886b0a3625bc1a18b25049a022c1144a038e5605643b281c5004e20860cc8a0319d620823b2cd5f194e2242395c15903321cac1b482a900220b0415f82c30546176429f85ad0eca009c427cc1f109d33ae0e48cea983f307c0c74bed91f6032c44b484f832e208459480cb1226213c4884b29832e22bc456884f8a56442a410c199032e280c81281cf205d1d960cb88f51126032c8138893124224dc58c906104da0382395c0e3083f0cfc84d4405983e39fc0e7910a860306640cb8301039e074c7a743018332065c7aa81c91ebd082e202818e82b7002420f40af833202bc1154159921a038c291815b04161a6484d89af0c020c040ac441f81520222202ce031ec502be057824d00490566823820b02b6038c34c909b135e05644e2890d04be266c20280f714922362202c20b02b6038c34c909b02b227144d7825f1336002c004901514920492105c199054626bc1058a0d080a107c336c18f0522415a20fc20b141a411c202c19905461caa180c0c90cd9082e0cc82a3135e05644e2890d01c6002c004820b080a1924504812f0602041462544058c0e066415189af138a148c507841f1336175c12f85bf0809107e4868199054626bc0648cdd114d082e0ad8159138a2434071800b0012107c324876510422924092820b11b1208650786070a462ca44cd476583320a8c4d789c5121a002c004825f1336292409288d901ee0be220fc199054626bc4e2890d00160024504812f0602041417cd0130522408a0adc90d02b22714191817f0a46065c1ac836906c20aa40088a0d109e229c20f899b057e0b1c4d78ca70c0224bc410815b05f20bdc17d88d912b2283c10780570aea008429d87649043066411c822b12f5056e23e86ad032e319c0ad8821001e1d9429380810b7a184a20fc84f114e004450686ad06d20d644868159138a0c8c0cc82f517da0a8c16085d9125e08ac4bd8239083e14bc4ee4bed84ce213c4538011141a05644e280e30a4626bc653860104be0c043248a0f1653175c594484f802228340ac89c501c6148c0cc82c3059226bc300899b04be0c043248a0f0bae16fc8338405a2b20d9e14b91f286032714486800b03320024504812f020a433480b82972149056620280e306721954504864b141e13042918199032e18c40c78367109e283452789af02ba0a74160836f05520b0c497899b0bae229c180911108fa0562527c18f0a460a1414782970c02460a427c01121361cae653866d86e2229a1b3c18f080a243407183390caa2824527864b141e148c2de866d135e329c1478297114e42c48c182e30c021a5c0088489094a0d9c0c4818d03ce169429e466d83320a8c0ae85f306de28342df899a880b243407183390caa282452784cf0c96283c260800b0a4610c416a8009032e18c48269047204e40540938405141e213c2918199032e415433689af054617cc640466da0aa065c8139047031e148c14283290522059482b90530e56180430a93290c0e413c33681cb0b2e2db43e38530949f) (ReplayFast.packedGroup 6 0xc640c44503832e0d5c60644d38816005428380af0012303c269808d215d134e0578015181e06641a085f2829702bc00a81bb00221434291814b0682114429e8da10c59052e057838b002a102c4838197042619442838009011a134c0268ac3181e052c1ab817889a732544b4895912c225544a8894109a6092465b806b0a05241e4838451192a3c3a483c1970426066429e8025120e3bdc71c81c91dfd303e291852102260444331471593fa14ac4fc41bb815e005429185fd0e2a303c51d8c17238a102c64a84510682066411583690a1a06ea65ec00900be235c43b89db13fa27e44aa804d0a523caa607c199067a4e7a51dcc0f14762832651c19723de44ec90c9011193309b47094c17881e259464a8c17059a28ca60bc539182e2c948d94c178a72148c2fe8c168e2b104c38a4c17927e24dc4978b190bb648e24b2c19906824a1238ac71512c9303e6cf8a110bba26ba514c33d181d11460cc834108a12596013801512ca28a4592cb25144614b44f34b258a5614bc4f14a29802a009c4b2861d0a763aa24b2c53b0a4617f449f893710be24bc4498b19124e176c0098ed481c30af407048598332065c30e85c910b20f5c74a8ec103963a0a42cc199032e3b146728e968b9306640cb8e8b0b923a6a38ac199032e14e438a48378016002441b4015882600540578345081621ec84d484f996e254241bc6490c9604b2216c8c1128a02fc44a4015815e0d14283800b00120054324864b085a04b40bb483590d6097c436478190ee0614179442d8a46213c3008015063602962e78cc2802b02bc1a280150a3610b43c080a5028d1e060cc8009081602342f9cca30455146e2918521022620da00ac523109e180420880af0c6200544b241f18332065c7808ef9039238ea00ac859038a00441c5850d07fa002420584130a7a009431785bd002a1d4c02f8651158617cc35584c503e220d499486d30a36013404f80ef0c39146e4ac878112a900560e2853d068a00240cb8a75042602346b28047085a03cc0a0851b145227fc4f589b7130a161400a4859868a0024290840b0af6104c53a88588be7065c10985f313fd25962058964963f2184009889492cb104c4b24a338332065c12c801f03d52596057838b068a104451989648f03254426887809587065c4608c99158128ce0cc8521045608b453a824d014615ec4834965815e002442c45f3832e283c4b285f313d527662978ea8920f065c497891d125a17cc493488783320944115487b868a06640048369045621660468374909f02bc2838cfc8f5306640cb87a8906f044433047a9859a1c5601181ee8ca3065c43d886110ee21cc2f9c37f1581166e51986128a37215c0a0888685e726ac4fc89c113321abc16fc31f05bd06ee01280ee802b09240d982ad002a2c7a0d4c28d182d04de0e4813682b7249c58c837f241903960cc869701ca19420acd1d9088e478a072c1971a52113438591232406072c49140e3919a231c4648c9904be4762057c19902b203940d480af0546415c1b88764815f06a400881bb0716056407186990be602bc208815b08160bca228c24d04550bce501872b08a224244bb89f90d5e08f4179851b10ed0bce4d58977064e05fc0cb825913b64bbc0c48473001e007c17988a31a020abc4ec445194061cac1fe819708a208ec12c92ef19da0624007801f0a4e0bcc2cd807312de25cc44b847307321c54680459b920223ec4888891064e08f42c28183055e4af211dc23b11f601ac42c445183323d0c79e8f4906fe19fc4b9423b80e601a4432415b835206ec07185f3015e10440ad8371004d056e25284130a7a35a420581199586224a067c0110332065c11d40af81c606a42f98699002206ec1c581590332065c3b284a5001e02bc0ad8119003e033c11dc5371979033e06788fb120e2164488840b121216141bf806b1f09033e067896f136626a4435806704761bb43d48451081626aa228c5850b35046600783fd189e046422880cf12de26cc01289a9081e11cc29689ab07324ce409c4451920230a447d41a983760e2c0ac80e30a460664592883703521a64300822d21360b04161853f17da009c22880cb11ea213c20684151212187442c890706fe01ac7214451804e14fc4498411109d06a641b8b2501ca06ec1c5850d02b2038c0cc82a30eca06a416680ef001e007c22880cf135221ac679840d1a0626aa679c9a9136a14e44d98529236d114622881991202244c48382b119e614e4488852919ea45aa679c3fd0332065c2068cbd1212149c1bf8c2e83530664151853f189e33cc0d48901122633dc47d81b322d614bc4834cf7833208b267ac28f23d106a629f80cf136a141c352835b035226cc29591b699e7143428380ef06b21a9241bc1bb0a0e20dc0714c4f9246033c47a4b258376141c0718b25106f1cac1a18836964b066411680e520ae038c29186990c02426c16082c30a7e009c410891f1577063c33f9052906f148c0cc86a504560574300472b80120224207809088a311d423989e681cb17640dd838b02b2038c00581990546039420b937f25a619542288765089a1cac41b8d7d218a24044d380f7119120de1498901134e232407b90b28e574c141b0935488a31764228818f0522411a228c1990546002448089a708a226ac592840f12de21ac044851b80ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x121c65180e30d4e19642b98c950a7211444b2882d0ad2216465e40e3871a16bc03d80af02d61ad42918199053a180451d8c0f002a057c0c68487194608d4030937f01e61484318865b01c615cc0c08c950a720bcc2288965105a03946b4815a8d6b148c29081e1031219ec32d469b815e11d46078523033216bc0b5807b053a18040308afd071a4dfc00a83d30146295c976853f01ca1a6a0acc28f02b11a6e2918601071a1a6c82b4475815e01ec2d7816b02be148c0cc829d08e9184e110818e8b5f02bc1ba801502be06342d7848525cd16be057815f00f6148c2908197074e05ec67d835706b60d0432d85af0baa09ea2d7c01502be06342428d0715390e9e0cc83a68b3712140c6415f80f60054057852303320024290850509da138c277887b077a196419b830f05ce044497d816d053a18140af82bb14750b260cc822d192a3f720afc19902be08b464a80e682bf002412e857500be15cc1e940e7971648c203dc15f00f60b3416482c300220da41ac8015015e066429f859b0b5e039c0c684ed09de05b411485ad153916be00882cd0a7e0b0c1b483591646148c3008199032e13b4277816d147608a42d68c950c5244ea2cdc38b02be4dfc291801100f60b0c30082cd002a02bc0cc8923126e24bc2ef8487031a13b40b68afd125a1a5c35a8d51051e21720afc36106b2057c057407b86c20d64057807b02bd0e6630e885f19d2224a06fc53f032e1ac44d0892113b2265a03dc01100f614fc06f8369002a0e642d6859b0b5e20da2b4c53f004e065c4498921124e2c6442f80130ad116be1e88d248b370d841b485230a4215ec1e8859c89a3148c33b85d688eb18043524399802201ec06f80af0a4606640cb85c90bfa19dc151808105a501ee9bf80df00220d6405782c1058e0e642e48677087614140bd85730a721ea403e807b15390e661608523002218041ac9161015d04e683886191c25037e1b480150b56037a094c38d03321a5c0cb870b019a41c48199069193232d206fc12906c202bc06f86850a364c1206fc12906c20d6405780df0272303c0afd38510f605da09cc01106c202bc0cc819706ea053429c82a503dd037e094836100220d64057852301be0afc300930522c2303a06fc0110a7616f40cb836106d208440af802709a22c943a98011055204e423a80df0c26282c4f189f9115a207400b83ff0f2e0e6223ac47508f2277209cc38d141a279c4578b0f002e3b0206fc13913b626644aa8d15033a037a09cc2a90c2620743fd879706d20d640cc8401027208ac4b9897b112e005c1cc44d180220aa4449892d123a24dc4998b190802090c23e859b06d20d640cc85850456247a0afc015015e13b4150412986c20054057812909da057c2e482a10d09057e0948a1b057e20e400a80af09a2057a0f8c8ad112a157c459415f86c21a14276818d08e2065c1b482110022009c29f85af02be1fc40f8861d0d611fc603e8bf082bf00441548937124222fc49d8b1902be1fc2268c0af025213b450d82bf00220d6429185d7106e05da094c361002a02bc094938509a20a8443dc5230a42138c277866289a302bc1b081290d0a172c2e441f18012017c4a288c71242267c4d18869009a157c0f8412994360afc41c819706c20da4108801106b200540578523033218c457e8c43031a11c467292e710f60dd441b822b0b56175c6c88a63150a266c4a28999118e267c4d184d10802157c0944a858a76065c5428d1102be2ca40138a878332065c35880db191d298e29d85230bae065c1e980a119e62a1c3588a6303a62472679c199032e26644b68921133e16143144a63950a06745314ce58e1e286a621c523033213bc597c5fd0545286e41c801106c20da41ac8015015e148c0cc8521032e180450d84ed09c613bc3318a3b05ce05b41148b2e943720e400882d3032e005450d4b2fa0ae16ac64a853b247247bc8b7913b0e824042561ca3b11a120e61ac80af10722b0c2768d0495870d841b480af002a0b1c160801106b2148c0cc85211586138c277866305ce05b411485ab15392b0e1c68197015e0054163883915860b0429180110c020d640bb817b26fe2bf405082a111a2305c5428b2f19ca3114621826d18021fba672c2c1165e1c7c0c782c11a5245e2597c199032e344459790f91a524462597c1971a2206646218b2f1a523efa60bc1991336263c606c70b0d2d2cbe0cc81971a3a34441388d2921fd2b0e291801105821804163836906b202e405a81e900f601f42d79161153b0e2c29186011476325465148398582148c0088601032e0d841b48211002a02bc004805f153a13b41ac852310720f4c35282a117652a76004819706c20da4108805f06b20054057852107a60ef457e84a902ed241e6a68b2f153a3bd200ac411002917ce71992e51c6117261b083590a46148432d865902460b9a0ddc1971bd1005620980148297065c88740dd8c52172487e81cf2269005605780150a1a06ec008814b0a4e148c3168605067a102c06e852303320024290865b0cb2048c6c79385011a0d8c11544d38a42134c6df414b815e00540dd80110a1a148c290814b09a615ec33b862b0c0a0cf484d44d38a4614842bc865b0cb20cdc09182648297102c00a81bb002200240a584d300be140c1408a750a7a32548d942818a46148414082530cb6) (ReplayFast.packedGroup 6 0x13a45b940e1814a0054274800906b605e40708251011a103410b40e1814a0d8c9c2801509d20d6c05781f70a46148407084d70e9e0d2c32d40e1802a148406f84670af502be052801509d20384057835b02f2158407140e1814a008c4a888c1163e04ec070891d12a2065c0408e530ba614fc4b1852f1ad904ee2168e5281bf0054290867716e615ea057c0af004600542748523033214840cb821302761674544835706c219ec0f5865b027a322c06f861d19e104f600a874f09a102be052802301ca0a2400a84e90a4606640cb86311136227c429888f015e2254109855b0276226415582ff027a167454483610cf622740f588b3063e224c3558599048a4e3209ec23504a6092c12b88930fbe0754456413b832e0c4409a820e815f227c4298407111e008c072804d015e0384449861d055a04fa070c199032e0b1c09a81ea815f214c447804d0482227c203802301ca2264179861d112602bc976835906c200440bc9385115e018444e86ad01361b4c09d40af86c64e1460c889c814b008c144801509d206640cb80e1002212040c6813d015e226c429888f11320aac17f816103ee0134179861d1126033c0f581ef049a22b41b18527112e0c9c34680a503e1058605780e1027a00542408197112a06a410981610cee07ca057c0e1027a00542408289015e06a40b085cf03e70044011862f03e615d4588853c83e7008c0cb8951128a2c7c35841a9802a13a41a2874e827b005400884e9032e174413c816106ae1d3a057c4e9090206341fe80110046039409e8997131e231c43480af055e013409fcc87035104f600880f3004604f409f88d3009a21ca09fc4e909020634205841105fa0ad41fe80e50bde11ec09f8013009a3a840c78c1511ae238c14682910be242b4478413f85fa03cc42b887f10ee02fc3578fd1106a048c43e84c309964b3409f413d85fa0ad40118199032e07cc2f782f3002e004c42f885703d602fc11a813c85e7065c7508e3104da38ba0f9c2fd056a06644d488d310e602fc120813d995e3f4476f828d0279038601182890a4606640cb84d308ea0c0c0ad81ef04b60d8416385270b3a13e40f989e7113e26a44698873132e013405f8fd101c23b7a0f9c28909a611d4181802302b60b1c0cc819703de149c291825b06c2167427c82f3115e220c47385c9134209040f942f38512008c31880f309a611d4181815b05520b1c0cc819703de149c291825b06c2167427c85ef01ca1ab423c85f30c22214c179889904820b7c44e812311520c1c45b8837074e16fc45946118026215c43480bf1fa2063c070c28f052203822f7c89b10d623244c780bf0bdd17ce0c78ea108f21ab4072857710a6223c20381a88aef0a3c1488b6889f3008c0cc81971292258c4a8842d128a225458f8e4f1ca23954137828f0e490c0e01180e5032e24dc49189271126217c45f86ad057a004c20381a90aee24720d4c19906060904026809f1c6606a471b447589a6008c0cb81c50c3a14fc23a84f90b9214bc4698873009a15dc4a845c9832e220c473804d0aee258a2d7c9b50a5e26a227cc023038a14fc30e8ea889a7008c144853909ae156c26981990046065c29c81ef1246249c449885f163224cc0098c751d323adc3ff828f0e2613e226bc1990046065c29c81ef0426135c4938893123a217c58c88bf0026013471c44d78a72008c269c61d09732c9475444758332065c2f944679986085a1d3c8b30282223a195c199068208aa144c01503320a8c2fd833d053a13a42e4836111de11fc0c682891b26119a144c3e70711095662291d71566445a0afc1970102229c4578899113e22cc45185bf06fe31148eb415b8332065c97681ef04b614e2057c00f002e004c490886904b24bb203dc391124d0056057801502be01ec5d585210a46172c32d86630016056c5138d530b96148c0bb833d0c0a0d041ad818d1a0e32548e284851475056e057807b0b96148c0af85211756198c00a818d086612e2051c9ab12de162c4dc407b8716066403d80af02b60a240b5829d002a057c0c68523147a056c05180af051201f400a815f031a121412a42898146057c00a800b00120fcc25a869484ab02bc144807b074e28ec12a802311a10bce4478895009a214a144c15f19fa02ba12ac01502be2c8a072c18501c9056e0578c0f068a01ec00a815f031a066414e83450a4628f435240e58306214a051c01502be063424280a281c7002412a824b0119028e05785af02d601ec57e801501c6039423a8c0f02b60624051829502c1056e29185210cf2337a072c523033202bc2d7816b00f60a74300815f0d4a038c2918199015e16bc0b5807b053a1804030838d26fe00240cb8a3b0502056c6c8853b09a629d4109808d192a011c050916f2432423c89d8e21246e48e41448ed681c7148c0cc80af0b5e05ac03d829d0c020e349bf819708ea28ec07192d101ca056c53a8c9524322f9c847415b8a4614842ba825703c2196a072c5230c0228ec0cb89af1336293c30c40e3833202bc2d7816b00f60a7423a8a3b181e00540af818d08e218c40718a0d135e236450889f112b21ab415881810656135c18186911082211c40c8c670c2208d412185270d6a169c50540e38b5e02bc23a8c0f00f605ac34d86b5032e19a40cc829d1476148c3008afd071a00540af818d0a42)) (q (ReplayFast.packedGroup 6 0xa7e052805b12da266447f898f128a26840bf832909b208dc3568e150e5e4d9c3ae8779060a268c111864b0b1626920f0c15302c203cc00480a50122016c0cc8a5303c2096412e8247053e3dc4179826f133e26644c78d8b12410bce0cb8f50853f250447d897712de25b448f898102fe0ca426c82ab05fa301c9b38166848f065c7a9820b020225b20a9c16115fa0024052809102a60e241034153814a09240cb815304be091a0a9c0a5049207c40b080090122016c0a988fb12ee25c419482ff06060bcc14f82a90556294c02e430380b6250411a823f0486078448f8981171e07a470b42ff92ee2bf41ee83db0712461a179c941032e0bf4123429f814a23ec26c817f002a18c4630898b18ae192c32a85f1130a25f44c189730d5613041ff84790f05054e052824902c2016c3098327053e0bcc47b823702a630a447a415380b6029447b81f1002a18c412c81e10552004416682c71226224402e86ad030611f417e87791a3620ec40c81531232315c32585d90a1e2452179c613014a09240f881610012024402d8199032e01cc4aa82f313f20bfc0f0801106060c1c29c81ee860f00444fe801f03d2276c451852901924212181c199125a14ec0d9871522d10bfe30981f10332065c12c8669125a01740d9819d21f90bce20a8b8f04ba16b40f0801103d214fa14fc2ff12050586052801502c208ec14f82f303e2105410b42ff80e62702179c009014a02447b18161001202940488f6f05e60bfc47d896f04be25b47a680f7260e231217fc1971ee23d44137830105fe16245ae4301801600241bd83791ed20bb47b342ff831e065c7a886f10fa206cc93e8afb1e5d0bce0cb884d12e227042c48f710ce63d4214fc16100120294048805b053e0bcc18383031ede0bfc18089771356097c0c7899903660b1c4964307801202940488f628607058414f82f300120294048805b032e3dbc17f8301121226ac12f8f4d133203dc13d831311ad0c066c883011222288c4b089b3130205fc26c832905620bdc11b8355031e1cc414781688603065c2c2896f04be02044b642ff939a25c42c289c085e700240528091002a004464582df992a3dba14fc0a5002a058411d81f10503104c10b42478102017211dc0150a46148426e8e2282c308ec00a816109ce091464a830f048d058611d80a5002a085c0cb84130822325419c874f05ce38340b0836306c233b211dc009014a024400a85230016148411d82ed077a19541408d5b082607c47b74281890217fc712423b801202940488015087a3dbc0f884130476091410b423b801202441c482071ede065c887830f05ce0d64529805d04de485c33a922e80bb25b44cc807311fd016e11d805b00b909961488293207d092648089ab00e625ba103ca2d041625da09dc92d00e623d202ec01508fe017209bc1f11c8102be5928b1880bb00543d780af0a4e017418c8575014a06640048197011608b40f88207192a3d5c7b08f7d0276140c1088cc106d2094c264829f1f3e0a4443589b3026e248a09dc0a503320024045822d03e201742ba8207192a3df40cb8f57015e149c11d80470ab619dc7ce826f010204ea103c0af00ba15d400a84e70a7215e4281874e815f06640cb82df015e02940d48025028106a63d7801482a7047c34789130bba2402057c05d063215d411d8047032e217c0a9824b015e08420a9c9330812092405288f50c62247c033809b0dda20ec9b381530c9619244928931099e041470a41539796047c49f40af80ba15d4499885f014a23d411d8047002a06642ad82070cee02bc48f8a75045a0d64030862f1632108a057c93310be019c2118025015e2c6202ec245031a104402e414183320024045822d01ba06a41808e4080bb09140c6823b008e029400a852303320024290863106be140c02e840b0116054c17980110e9e196c1408c9504ca009429e80f301ba18bc49d88bf0b7a0502179c40b0332065c706813f05bf094c3d481ec823b148c2908659023a196a0f9c0150906008c24081f2827f058409f42d388160fe4144c45b03190586012853b001202240d48161123e24cc2c2892c8477065c1098579048a08ea0b0cb2502c1091600a85230a421374668423b827a065c109820f879606320f9c4d10332065c29c81ef0ad20e6425c41f18476242443b806712ed0756481886d00ce25c20d4c23b02f3184c4bb40dd8332065c06e41618602391a09fc53d004a06640cb813f164a18a489a413f8a7a002404488f510be247c58c8d60827b11fc00a40a5802a13a45ad80a5002a13a4209818c814b00540529163002a120c01280ea827721a4211899e81c717c423640a5814a038c1898197260a02042ea851a822714e43d440e3814a038c18d801509d2085c661801500121484052813b02260fac27480e3042e303c1a281110512173c079831b004603940cc81970c6210442058e0d1b220e240f782d3031208d43c088591246248416f89248277029435980e3814a146c00a85230a42051c4bf8bdd0cc103861e6818c814b029400a84e90a2102be0cc81970022120405740a581c60384011801509d206640cb847f031a02941e584d7002202be926862e814b0054274847f031a038c07080af03ee02940118523033214840cb80df09ae00442e781eb0a7a145c2f8865902370efc08d40e3802a) (q (ReplayFast.packedGroup 6 0x2bea01dc5490075100e2fc873c87fb00dc5a043f786f21b1c60243cf85222be21d3c3790a921f6a1afcbb9018d0d560fc923a869700d436343318a7e35fc29c43279aee14e218cc4cd0d25093e7768f0305ba3c52125c24b049e2dfa18ac27f07110bee17d8b5485e70ddc5e14185830a42b2100c20105e5081e119820685f3312c17c431386ee2b8a183c37716e90c1601b86c08607153c30f40558a0e0152121c55304850c062a58d3a85ff0ddc8f642a986620aa217ecbc90fe90bb62d88c5c8577121415d42e789be389a171c4ef19f90aae4188d94852b2ce46c4424586ee1daa121c5b318b1090630084e70bfd08ee4ab88f900d201cc431849d128506a61c881cf0daa37c20b3c37b0dd504f65bd84fd0c2a141c6bb410181220404045413b8c0a17fc5e084e9023f12040c6411b89d2085a080c4132735037e1368f56815707e493f40a58482008a04fc2af057a26d200ac13d0029026e47b895500d2218202dc1990155005602d809f020200542088d5b031a139c12281950b4e173c29f405b8352026c030805b013e029400a81990c62037c0c684e7045a247c47d8981192a262c08f88430ff631ac4b940df8352141c06f409b802a1ebc05280150012026c06f84e704762edc08d411d866a280a08dc199045a0b7a06fc05b013e02940cc8009031a104c012853d01160504116891e81372eec02d8101014a005400485210a0e131c26e84e7048a08ec08d83ad032a4e8c2d588fb12ee262c1ad823504ba0cc4173886501e6100c0b3872f0da6026c023829481570cd437a405b835202ac04f801500b6063426e84e7048a04040ca8009014a086c04885cf0a7e169c0578f6a80b70024052821b0352024405582f3013e040402d850701be1044209853d071200940a0891d125a24cc14089050b0a0bac76d40ab813e0294055818d0816063c0a58613043607c409d8415039614f48d940ab831e052c309821b0202016c052801509ca1374273823b032a04ec0d981c904923ab405588f700e62552055c1f102c23c3c0ce805d01560dba04fc101014a005421e80090a42027c10d811d0a0e139426e84e701220eb40ca87e51ae632547b78389233a17d48c7411d813e086c0528015087a002c0048521031a1cac08e824305da0eb424584b505563dbc2bf83011ed22f1420c42ab80160024176820b002a10f430990bd235200cc345414b8c26052a121c18d0816090a140c1f91ed9090e052809f031a0054080805b01be047421e8243071208f43578595043606343958199032e10dc209846503e213f45a481ef0f522414007802303da242443b89e1160204d419686d31356266415582fd0d95090e3f2821b0e5623dc4aa80730b0a10dc3688f94823b029404f818d174a086c3958a690822104c17189f8813f005400580090a420a0404f82ed075a12a40048521075a04743fa8976823b0f54250409f814a0a0447d805b1282040400a863105fe141c26384e509ba139c4bb819513160cc46b98981192a090c200869310861b4c3fd859f0a4e06640cb81ef001e046c122850702020a54023809f10ca096402c81ed06b2047217fc281014a0634209872b14d225dc171c1f107122412140c0a50a4606640048521045a09340f0822b06860cd411d8663031a02a43fa808a848f066419a8b6a83e725240ce898e823b029400a800b00121374123411b848a0c3c11d4101802a148c290810112a6047408d83ab0cb1046e08e811b06d20d6408082c305820a040f9429f9332162c4b64281833208ac0528015001209fc0488bf0848f470411d41f382360d84342811d06d206641ac822b02020b0c160801512a60a04237805b014a00842b9853b048e13940f9818c848f0024044819703e232540a082471eae3e741378920823b046c1b4819906b208ac08082c106c2005423780a5023a1a142098573081604fa08ec0a502360d6400a81010a1a0d844a985230012148408e865b05ce182c21d411b802a04044a9819902ba0a7c290852302020624199865b0d0a198c11d833b002a11bc052811b260a053425a81990012065c2b98059079e14e404481ed07ee04fa08dc00b0012049408d83aa8553136c0b4429f82020d5c84d4281802a148c0cc8521032e19a415f872106de09ec2fd83150cb509060cc807f045907860cc8197049a34640f5416183f246ea0a9c973130614a44c04101802a158c052801503320024080822d1406022c19a823b0501040602d80a50012065c048816101e6054c08081e1128223ec4bb896f10ca05fc19484d9080609040b3872f26ce1b4c04d804d118a0bfc14f896d05fa0aac3bc8cf919ce09bc66c41e182a6058457e80a500b618c40f082d5001202441798f71041608044af830483c30024048820b01e6078214fc313037504060a9816115fa03cc00480a50122016c31881010712081c0f0c1e1031e0a3c79f41e1920225244d589a709b20bdc3b9410180120294048816115fa054c4af80f305aa0b8c0f082a90022040414f81bb05e60c0c1058f71060b0c1442586f0860b0024048820b1e7e257c0cc828f1eba0de433943038012029404882ff91f625bc44b80c91e7d040600480a50122054c0cb8f5103c200440a9816100120294048805b0402250447d897712de0c0c4c1810105fa136435682cd0de6225a100c2010415) (ReplayFast.packedGroup 6 0x257447c896712d603e431990de815b02b42728217081602b623f85c1086e17040568ba509d2139c26383bf1ab6117417180c306f20ddc33e85e722c608ec279822f00c214dc503891b1172100423283df0ade1eac4dd86d7019213ea29bc3770b06160430c897912162294839856f019226b2279ca410b02280211dc377231d08be06182e3015a170422e83bf1ab62e9422f84e70cfa179c11784e9078e0ddc2fa8537140e160c30c8979242a3e24279855f047517d6308921a8a6f02b42e0845d01860ddc232822d09e6077c5608536845f0ddc3fb85f50bf6184430c8a07143e119431b824d045e0cd44eb46198c6616044fa4611a422199c90b45fb86ee29045008a370b02486490b8609241517d690a921b0b2e483a2f3c0c305c602b433e85c1174a139c1df8d5b08ba17561bb8d73142e28ac5188633232911962c0846488bb117422b8ba48b831c3406a453785c616042c2896b1af2250a28cc253176113fe953838888cb16144c640b186b207aa056c47f016202b423282e3018610dc22c82ef071111661bc83770b3e41b2058c47f015a458c22c8465172e063422f80b088b302a401140b186f20ddc05880ad22c60a92058c5191e3102b623285e708ae2e5c8b184ff0bce119422b8b9722c6030c17184370cfa11640568379016217d42ea86110b8218642fd80db0a6e1f9c2f988b10c1248d4333922a8c3322d400989ec8b83170429bd2630a6e382a2e0c37905c63b340618ec70cce3b2c3f385c11d8918461bc888910aa17ec06d8ecd0cce3b1a2fdd0750cce41ea2fac3791f1e3b2479485f5012a21522eac3792002401c7728e571e66199c2ea45f5a0ee3b2406d90048be7489c9108667244917be1bc88b5146e22244f68a2b002614a476245e786f20ddc0568f191efe030c8fd82e324021164232843723fa19f433385191d7e02c42eac095111114661bc8377018647ec171920108ca10dc8fe86671fe214642e481e5224207e4139856488b3119417180c306f20ddc230845f08b248048fd8f7f086e47f40c6867d0cce158c2098a01111201a403585e7122d02b62ea80ac8bcf23844c3459f86ee0de475f91fb240247f4333914f0cfa167c7f845d588ca167622f845901c102b6232837906ee16742f385d5015a44841bb837923fe0714836837906ee3fc48e782930e7502b622b845d031a02b48b180228bab16742f381e50baa11922f3c46506f20ddc5b78ebe8bab2dbc2ea45e5832e06640f745d588ca10dc2e4c37706f247e48ff80c323f60b8c90087e723fa199c304867d146d17063048a368b3b119417180c306f20ddc2ce920123f63fc48b1843720da036c33e91fd0cce22d22cfc0db116916765b784648b3320442b4c70719511196232837b06f20ddc1c491f688cb0dec1bc837723ee1394537446388c629ba171c37b06f2119417191968a5714ac51289e90a5a24e2295c52b125214a449a452b8a5e14ac4f242e385c6117422b881488d30544485885b00d623f2165c2cb24b5119617185690186155c23285bb08ba11842578bb318ae4b8a232c2e3173a0a2423f84688513118c14442e381aa16ec171856901860de41bb84651766461a2c4c377230d119606a84af0af10b8e273858908ca16242738599096611fc0c683cd18ae1a941718357129d16660cf85bb0b12139c23f8421031a0f342ce82e30b3116761bb837921a23fc400a8f19028e04cc46f8105119e194c292459988fe06341e6837706f243447f88f19028e04cc45e419f802a067a07cc10501f225349d388c28b1300545108578812f025c342457986ee0de48c34569886e15a22bac0151b9515a600a8dcb041d11e600a92fc885b072c1a943ad8aaa0f046ad83ac8727005428a40c3818611fc1e5818d09ca0e22107c37906f6465a061c0c301ab0ddc21640c3878a0f2c061837706f211fc1bd843d086e063422f856901aa453a061c0c308fe083a061c0c306ee0de41bd843d08be15a483684371fe2036c75f80d5a39e0ddc1bc8ff123fa41b4149827101aa47e408486d9054602044c840d5949a350a061c37706f23fc41bb837908fe0dec21e80c30c0e0f2c0c6845f0ad241b406a8293239d035606a87090bcd030e4588437084222ac1bc837723fa37346e8837b087a0f2c10b827f1142131c22f84e70ad2229423c88b90c1241b41ff85dd072603543cb87010f8a1be426180c28ad3487c22e91fe8a7715245a0451b85fe0f745ed413b86ea04ea28bc1f91e111446251818c8a1f0f040c642819db20a047a841d983b2076c0c4450383b2076c1b28277031113e6222881a89b315142a48f2689af00cc695434b86f20d2a269c03507b20bca268c44502cd133e2228aca899b08845fc874517bd132e25985f689931aac35685c0898307e4787447b8906356a15bc335056d11de48f800c803f0b3400f80ee80e311ec23b8b8080df00fc048406d86ee01b43cc80d70d6e1c14038922880db0ddc0368791070a01cc0378b0280db1b342f6806d248912e633d857a89530f5c2f244a187da063224ec1510066036c409446d88da03a224dc54905ba199c24c8642803b35c400e44758ef6332420d446f8d9e05d4276838c88db0b3459544678a8a126a0c3c187184d0d56017835488b7408405d9080885b0dec8c4442386f200d460944038396100c57d44099bbe)))) (q (q (ReplayFast.packedGroup 6 0x252c881917d03f23c0a117c2131295083e2918199049e0e1c1d883b3041e17f41518a3b2305083e11d8507045e005410782e30ace15cc33e861505750b8e1c68015022a0b2c00a8069076e18d41718a0e876f28441bf89ee841f067400482430a4208ec27184a3071a08bc00a85230332065c1168a0301160d5c19d901d0a26181415d857b041e0edc31a8a2f0abe25a21dbc199141e26dc47589150d2e1c2c07b90cc8577004415d43b3802a0e1c1d8838d06f201a21d8c01505ce06721c3c19d002a137421084ba850714fc05281e0849f067400a84e1097610840ce84e1047700540ce84bb071601a411d8243032e0ec4141850f05d60e1c107824f042607e465b4283802a0e2c0348197086a02041418e12870f00540cb850f05d6083c12782131c210de64bb897b06fe25ca0cec243045e005408a819906f60de41c5838707662724504823b22f244f42229183076e013400a8523032e28742fe86050c7218d41428a1909ea17444ad899d033a1ca21dbc2430a4200241de83af09d60eda1d9c24306f608bc1d990b0876f0de4121852100120ef400a85230d3e0ed62428bee86f3090c004852117a208bc00a811503320ed41c3849f05120de21dac5210012090c1de843d06f60f5411790b107664a2c8bc43b3892e45e21c3c24306f608bc00a8115218a01a48e8849713910dee291800b001214841f5843086f334cc105822d06ef262c4be863b12e10c4600a8a7685c7005408a89d113d60dfc03442cb9382281431a89fe85072cfc11d4243845e005408a823b048645dc14182e305962722171c4930932431a165c23b048645dc141822f0a9e0b2c8588c2122f235740cc913d002a0e2c12280688597124c24c90b6850708bc00a85230016065c21b84311fa202041418b3f133a18ec31b89a51346139c33e83cb05890a0e1178015022a27244c9849904e6432a121c015097e12f459e843704fa090c8bb427d832e020400a811500d209544c94243845e153c0cc90b1227a3084122423b832e440a117c0152309083e8be8c8d217506560ca84eb0485055e02686c8826701345c140f984de126a078c2dd04c503561f284a08187022427683f0815b450c1108f68811f10540464053972e16845cd8535070d01362e080c301aa023c026837901e202b42308053079a1044209853d004a10dc7c78f290fce48947648095041d030e07880ad018503c61c580d4818716f406a804d06f2030c171846100a603c4208853d0fce14ac2f940f18b7a035422b8461009a2e5c33e8411082614f401287e7229e17ba047c08f0b82013421982ef0af1023e2e080d5011e0e3206ac379009a1622047c04d06f20ddc047838920d9023e1c480ad05c6030c02684370b3e4d24029404d811e03c41c6808f01e2035428f83c7028e013414183c506f60ddc07c8437022a19f42198ba5098e055c05c8213035a094c10a836100d2270c4e388cf13a626fc09981810d56131423983ff0c561f0c2ec87bb089d01a6034917482670ddc46789d3132a273c2df90db1e3e04cc7fc415786ee2574461894d12ce03fc31b90de81f303541db80f9001610ba05cd377017103e61dc83c7078a0f7a05cc311042901360fb83c506ee0f1c56081af151a06ac078808f01aa0a0c28f83bf028e10cc2888437022a19f49bb827d06ae03e411783bb1aaa4d5405c855d047643bc02640b984fa0d5c9bb811506ee2b045338157017202d45c8822b0122172c44685d484770ddc2ae8bad21de08ac43c88891102219c2c285f4845f0f1c1e280f1011e035414181f706ee2b040d783bf0a3e10cc288843701f22a349bb867d022a051c1de8007008234f405a862b2562055e29c804d045d03e61bb8f04809b03e40268156845f0ddc444820f1102157c904415786ee23b447288df0abe18dc90a40f9919e013443740f1878e0ed416583c507da13b42758505098e08bc1d983b1011e0dec1bb842b0e66051c22e80f11e363e047f990d3026622f447988db11be05440ab8105119e08ec3188459061e1a1420085cf01f110061bd837708a908ee09988bd11be041446788f306f60ddc903868904761002078c08f07620ed421580f088bb051c1bd8377240a3c747fb90d9086e289c099867d0bea23b2215c22f06f60ddc215918888ab115438e869088b304cc46d88f30cb210042db85b301f2178498588ca8857002c1d9842b0a491006099837906f622f447988df11da055c61940f181e210c21efc377001a065c560821310910c5603e8022859708bc1bd8377174a10cc8c44257851e1ee2117c08f0715083e44088750a522212095c1af151a30d207cc8db11e6176c474408f877e014a034cbf32165014e23f818d00a601a41e3808f172e083a047c37906f60ddc8fb843708be1722034c05308fe063427484e704fe0eac05682e301860ddc1e9831500d210dc3ba845f0cfa189c07c88d5035604ac59a8b1d011e14ac7c1906f08d24352034c31501a9014e13f838908fe0634274827f075602b417180c306f20dec1bb822f078e47dc90091fb086e109422c867d23fa41b470486671efe280448b806902a22224868900900a6049a117c47f031a0eac061837b06ee0f4c117918884770c3c341422f89d2139c05682e3018610dc3ba845f0cfa03e446a81ab035a085416582570a8103e61bb82131582) (q (ReplayFast.packedGroup 6 0x103c1f190bd2166152c11088fb10ca14740318dfe82f30054861818f022a002429083b7090e0ebc85e822106ed05ce00a811500e60c440b989c919ee02b47a6838703aa026c207817882e70134056819d032e063c85a909906f229c461c827c80cf01cc1888f4d070e243c4be806710f903de1c3897c8167067400a81970c7618dc84c8a3f11160de44d240ad833a01cc00a811502e602b418880b305c6272416e840b02f213b459388dd260e0eb407b4179831a0fcc241838a815b05cc0ce807305760edc05682dd164600547ba8073033213b411683bb0c2605e447d40ad80e605cc15d83b7031e005408a8199139208b44b880ad092e188c8e340ad833202b48d443b789be2c8a15dc0150012148428384bb17a105ce0398487013620aa07bc99311fe04144ce40b3833a005408a8197188e445488384991391026e291800b147101ce0ce8015032e026c05982bb00e6311c16e817307d6242407b88d7260e26641d6c26d1fc501ce15d8073032e42640ce837919ba26621bcc26d1f650aee04d8015057601a4059819d06f23d341ec90b486f3005416e91a307b23dd215dc37901662cf41c684e905750de6059809b033a00541bc83b705ba468c1d68f74876f0de4059809b1e9a42d41d6c3db07750de600a80b3097a27cc1c38015016612f40b989f301360674291800b0862430c00a800b001218ec31b8a0513fe1424445850b04be26620b9c9f30166026c082838702e62422059c0b30136067400a8cf712ee0eec30983df1ee902ce2908009077a026c0398015016611ec591838d09c201a467b83bb076e162c1bc422f833a148c302827d045e26244d7422f888e11348d640b3813600540cc83c308220f041c48069045a02cc0cb8213013625041dd83dd050102ce0cb821301360eec1ee85850502258204dc073002a04540048521032e270404d83bd19ee25c41d6842116460f0c1e080b3045d108600a81151382026c0048521077a33dc4b8800b09c2138c5698d97203d02ce0fb838d032e0f0c20983c1016619421d6c009032e11ec24183ad0786104c109886d129602ce0358280813733dc0598015097a13840058009022a108404d901e816700542108073032e10ac24180b309ce14240c68cf70d3e1a8c2f8835906b63834208841319da04fa059c015022a002c0048421203e066411680b28857005408a800b0a4610c41d84421802a04541f589c902e60e1a1f5c01509c612f20bcc18f002a430c311810512f902ce00a8115013727044b88ad31b2d01ce04d8015022a002c00480b302e605e483f89c1203e10844e483eb138a032c67b897100e63cfa1a0cf3f06824122210c00b0012005408a8173203e2704210897100e63dd47a684991ecd1086245800b0012005408a8173203e06643ce83b3134e0324210819d0016066480d82f91e760f642fb901888432c9c98288cc880300548259015093241620bcc0b302e6026c0ce8015001605e4245827d08020ecc0c7828f1356240408290b51e9a430c1ec863b00d226e459e85f708a50ece0cc83b2880309f40058523091610c40b9819d002a063c147840105ba18ec7a682490a12262c30990bc880309f40ce818f051e122c0b98015001606648d18f752186092408282a3121217dc1ec806884fb067400a901505ba41620bcc0b302e6026c13e8f3f02f20fac4f9890f19ee01cc4be43eb802a2ad20bccf3f002a06641c68069045a05e21a0c3d9209505e682983dd02f109f605981730136067400a8199068212f428384dd15ee09f40ae8bfb07720eec311822107bf0b747a643bb833a005485e82dd238d0ee65f6897a876705745fd4341816605cc00a85230016066421889f31152243c06489b102ba14245fd8a1d1b5625f20b9c523001624ac36784308167026c00a84bf031e0aec23786cf02e60cf41a08387115226c450480cd01650aee00a84bf022a0aec1d8c9c9070f00541718a5921850b8e52f801514c10aee00a84bf033a0aec16e91a3235e41647ba849502a2243a15dc18f002a12fc0ce8199216e430c80a90b51e9a124c14789f3121e26c4039815d14c908ee51d90568167005408a90530cfe25dc4b8806907ba3cfa04dc0150012148411d83bd0976141c04d80b3004609641e380b484fb329c1478765153d02ce04d80150012148411d83bd0976138c27085070332065c3938d3503e23dbc64a83c51ae5026e00a80090a4208ec1de84bb0a0e009c04d83c70165026e01380150012148411d8a6d077a12ec271838d09c2065c1cc827d0a7e14f400883c5078e084c04d8281109e390a04dc19704260e34291819903e2026c3ce844b1582063c3028801048509f61cc8027002a0024290823b077a12ec1e2852100120ef427184e10a0e06642d3822d192a07c4724423b8a4200241de84a3174a10d41c48015041e01a4286819d0a4606640cb80810476384c242825f04860a8c0ae85fd067e0a74160802717e20e643584243970a26aa11dc52100120ef42518b5a841f0e242908009077a005408a89bd138210d413e837f084227120cec20f0416067400a82e7070e067400a820f0436097425d8243093e0454004808d0476104c4de89c1138a06341bf843504f909760048ba2816306640048197168e008c058424f80120d6c12e8b46841f005408a820f0486065c1e383c50426) (ReplayFast.packedGroup 6 0x5fc64a40f780ce018c00a817501fe03dc25d897d070e054c24f806882a7018c0ba80ff002a03dc25d897d070e0354238817700ce0b6c1ea80b1031e06740a9897b185600f42418481050e072c0e488970aee260a0a9c0150a4610f422284850a72054c5f791b681ef03fc0ba806304ba0fb407b40ff80ce05d407f83bb0afe05e40ea417780ce067400a819702ed07560338015071601a416d83d50d7a09f20bcc3d5087a013403382db00c600543e9851d24aa1ed420c8387093e0e140344175809a0f5407f806700c60054291800b041e01a40ea8535087a11fc1c2817924aa172c1dd81750afe1f4a0bac04d070a1e3c07f857d131503fe00a822f01fe05d40268067002a08bc07f820f00d20f54058898100c6148c0058535087a11fc1c2817924aa172c1dd8a2f0b0e1f4a107c063002a148c005849f05de115c29a40ff845e02c4031820f016208bc03180150a4612ec50a838701aa03fc5178a5b0d3e0cfc51e40ff80ce005431d90c301fe2c6c471422f8162019c0318009012227e40b883bb02fe2f1a107c25d07da0e1c50a4177988e42620b4c29f134902c6033827d00c6023c117818d02d2019c00a824f02ee0f5410780690f160e2c29f8483016201f411c4177831e0674147806700c6002404885cb02ee0eec19e80a2841f063c0ce828f00c6023c117818d0016002413d843d090e0aa4048820f0a150aa6031824f02d20054291819917de2f34151853f04fe01f4058427b831e067414786b7029e08e6031808f02d208bc0048091042e0054291823917de1a7a11cc18d00ce148c0cc85fd090e09f4151827e845f05a40318067002a148c004850502e202440bc84eb07de026c5f780690e1e08ba0b8c067033a13a427784ed077609f4107827a82d3019c031819d00220eec0b4823902e213bc276909b04fa09ee4c480a28473018c2cd808f80121034047416980ce0eec067806300c2067400a852300160024048872b07aa12140dc8179031a0354177853504ba063c03482db045e0a1435e80f7064208741558387143a243c498841d0d520aa43db93670ed2387c92140cb99b639ca033c015022a019c0b48239134e032c0b4806700c6148c004827b04721814277869d1406024211cc23900c509ee0b4806700c6148c0bf86050473083c0be417f802a002435188331add05a60338063002a148c0b4817f0c0a30fc2758a5b068a1cac1d6818c82ff05a400a8115134e032e065866d033905a6033820f002a019c29181690e1e2fbc008909a82d3005408a8067138a002c004901f09aa032c031806103320c741ab835906b60cfc19d816912e24d9c39888450546275435489c509aa05fc00a8523032e17645f792c30b0627345e680cf05da249413d86810472264c6a482b28197005408a806700c60674291800b031e0a3c4d380cb041e05f418885350761083e0cc82a30a46172c19e85fd00220a720bec009041e0242065c015022a06740c7828f134e018c0048521019605f41de84bb09c60974107c33b140505f60cc8015022a06740c7828f134e0a8c03380630a4603545f780110912426c19e82ba8197066400a8115033a063c14789a70546019c031852301960ed406a40cb8016148c21884a300c600245458413041e0632033c19d002a0454065897102fa13942748a030676019c4d3417d802a0454065897100c620cc4ea8b5b031a15844e0817d082a02a44e681e10b02249429e80dc82fb158403180091515032e0658063043615ac23f81798012024439584e5031905ce5c591a08197005408a89a7033a019e4c4806680e7104c0464067809a067400a819720a64164813854b0ce6415421b801520b2405408a904d092e29ac4e44063802a045400581990012018c06586cf00ce41fc80f8073134e032411682e280e70664151807301961394169406784fa032c21e806700e6067400a8199031e0a3c0bc822d077608840be896f00d20a8c1f18288819701cc0b984ed05ce032c0bcc1791e990b9e0cc807302e608b42768063002a045415d82e3957625c20b9c06700e605cc0eac01502eb0b9c1bd4173809a05cc031817500e60f5400a81150976075415d806905b6111c504890d020a0e1486192550c7a1f4a16dc19d002a42dc16e91ae8577002c004837720fd07560cc807302ea019c15d818d05c60eb40ae83b3002a045413e83c705b6075479f43ad8a4628f2171c015097605cc0318175033a04540cc82a304fe09f44e489a7138a0be434b8c1f0522125c84b427f994e1d94453417380ce01cc1f1836a81970664116806304fa0eec30983b880cf0664116818f00ce01cc13f801500e6018c0338173033a0a3c18885230016066429a8387115226c450482a301960b8c276890e86ef2714065901e85c70fcc144838a82e701cc1888015022a09f420089c8816741fc4de801310d9019e059850700e60c4400a800b0466019c2fb869e816701cc206823300160c4403385f703320a8c0b9840f033a005408a818f05c609f40bc828f218602cc4d842e392e207544ea89cd0b063dba0bcc18f00e60f540ce801505ba0eec13e84cd1ee9019e0b9806300e6103c0118311033a005408a838700ce272445489df10fa004c66d41738a0e05d2056c0af1d51018e031807309da05d2031c04d015a01cc00a817319ee063c7a690c302f2))) (q (ReplayFast.packedGroup 6 0x22a056c021002a002c004868106360c3c092812d014b138c2cd409b86b60d8c174408f802a0c24174407f832e10140c7407d8332056434b407b9412148c3438605135e00540cc807b138a18ec8fa9173051e425a03dc5230d0e1814010811100c709fc82b40138026018c16680ed090e004a038c2a306e217f2031c013090e03ac0098487004a103c0c6817700ce03b2009c5630332065c031807d0026103c12c81ed00e201fc275833900f501fe03881970332018c03e801304b207ac010800b001201fc26f84ed024e0c3404782a50299023e03f84ed09be0024010800b024e004c0318059166d021e51d8bae80ff01c405885230ac61814009840f031a021c67d807e810f01c405885230ac618140cc807d00c6065c009825903d60c5403fc27f090a08ea038c19900fa018c0cb801304b207b40f5840f00e2158c0108015001600240bb818d010e026c151808f014a0c5403f40a582ee09640cc817b166e08a40a9409b8a461d42047c0870026103c0bb819900fa018c0cb825903da07ac2b1838b00420a8c04780a50a720d1c0b583f3078e31e2047c013081e05dc2cd4087802601c40108015001600242b6807f85fa04ba03dc0150a46066414e90ab02ea1a82009c07d00c6158c00a85230332008c976835b06c60574174817700261a8c302401380fa018c01192ed06b600541b182e902ee06640ae825b046a1794293807b00e2158c350807f026a004a03fc0230016002403f80cb0166097c0c79179230634a4823407f81ca25bc4d4889b134e26e443589b3080e0ad419082f50b064af2009c023131e265c44c88690026032a03ec0630ac60044160801506b2019c0bb85230c021a8451d807d03d2234203ec07f00c601f465f407f8ac60044033817700c601f41c58199032e14e40f7808707f101f6008808e80e3018c03e807f00e2023e206840f022501c603e85230ac6018c03f82c10c020b1c038800b08620084258809b0716065c1f9818d086a021c0658c36810f019c1b0802100160024082407f80fa002c2b1852308620084258809b00c60e2c0ad8023081e0fc2038c07100fb102c0bc407180c6003c2b18523002a056c1ac82c114b61804561406380e202c40bb806300fa0e6420782c480fb018c03880ad00fa021c29f807e810f00440bc909b06761caa03fc5630a4601c40cc82a3015a009c00a85fd187e058a03ec5630a4601c40cc82a3015a009c010816b010e0a74008853f02c617f2031c0710162066415180ad004e158c1c583d50042148c005807d00fe1ecc031816b053a004429f85fd011e02bc7608e6d0d7a3b3a03fc01505f901f60bb80150a460e6420783b5031901c60568061004e158c01080f30a4605c4207807d04fe05fc4108893124623d4038807f033a18141d681b8833b158c4978927071606640ce85df126e05e4606419da10e0e44838417f8ac602b40b8807d04fe103c013838b033214fc0ba820f1a1205e410c817d925e229c00b89dc82f3026c2cd41758a46181430d81b882e302b40138563073205c429f853d041e103401080150a46065c0b5816d14b606720b8c399015a158c01080150a4600240b8808902d605d452d860482eb0e6401380cb02ea248a0b8c0ad004e158c00a8523187e021c3cd860504fe032c0b88e6c815b009c0be83990ac602b4206817902fe14fc0ea820f84fe399a0eac523032e13b41ba819d831a181431080cb010230da0bfc179015a1034013817d0732158c754817f033a09fc06584ed1246166c2d7417f8732009c7334179815a10342b1838b016205e2056c02702fa158c29e80ad02fe102c1b5419d8a4618141ba827e82ff0044291850509d605dc31680b10c0905f62b1838b002a103c05b835b06c60ba40bcc3f902ef0084005800909be13b409740ad8732009c29f80ac82eb065c754818f039639fa0a9c02100160024092834702a505c64d489230a5a26ca0b1c0ad011f005404785ad06b6296a07bc53f01ee032e0cc880101963a4a0a9c1450311041618a82a5171903de4d489b513b2248a065c19910023212064cccf186232d2058c067160d01fe19480c902c6340203dc199032e17941268283002207aa031c0870042002c03187b280cf00541ac836105d1018e00a80870fa9008600a8199033a018c033818f0162086c03d83d500fe09f41478021087a30ac03482ef07ce0a2424182a3004621ac4d4889b0026032a010c18f033a019c13e828f00c602c403d807f010e0f5410d80150a46002c1c580691856111c16d853501aa121c010856f04fd01ee05881050676019c00a838900d205dc0c7909b0ade004416180270a7e032c07b81c900f504160c78067002a0e240348153098e02c410d806300c20674004852104fa0a3c4d58243087a139c26e87b113720ef44d883230c76041427b90e10e620f5c4228318804300841cc80cb80ce067400a80ca82a702c4031800902a60944443832b06b20cec04584151c2e0634242853f00ce28cc13e847f04fd054e058806700c60664004819702e205f4501808b06b20d6c0a981e103da28cc054827d031a14e4240827e82a7018c0bf806702a60eea0b8c06302fe019c1dd80b108a2054e07f818f02ee072c29e80f681ff24cc49f8581125903de033819d002a42e416e91b88163019c0318009016203dc04881710776) (q (ReplayFast.packedGroup 6 0x9c051801306b60ccc05b81410231039e009802102da047403740a58146004c19c8337066a325427880e5040e01740098523033203dc7b7860504fe092466380e681470294013805d01460294242801100160084004812f031a01ec316816d02de04b40f380230312051405a40a58012028c009805d0022029406792ed049a096404680130a4200241de8389040e0d6c0058021025e0054291819902ba0dd40bd8c9509d201ec073843104ca26e44d889a7135e090c082863b0892481a052c00b00420024051812f0a42004c1de805d0022021c00a80a5031a05bc0b684ef09d201ec84d838d01da2e3c1cc80cb137226c44d382430c763b0a076c013033208b41038c9501ce09944d5889b136e26e44d38923136625bc0c182b9047a0bea052c48500b9028e02e80a500ba166c076805d01ee0084008909b04fe148c28280e509c2129c302862b01462eba082c013068226aa051c05d0022426c29186050026280c1c680090122081c13f85d3182e06640cb8143014503b6010800900160494009835701da022c02c814c81db017407b80c9002a03b4270833f031a09fc34f861720a903b602e80f700260e340cc822d01d903de26e811e81db0d6c004800b0042049400980ed03e2016405a40ed80ba008407684ab0b3503b61ad8f6f002601740438015192a033c0138bf10732392c7218e4507ae0b2a064c05d0b7a018a03dc0c900261b0c010852300f50326010800b15ad01ee0b7816d213604ea031c01100161214031818d087618943154063804212140c684a70875017604380130042148c0cc819700ba018c19e82a3053a176416082bf0bae03240b6818d08e211fc104853f004e04e40af8c8f1042036c54389a1132e14bc03d40c983320a8c29188ef06ea17f203dc0131c2626644d08997057a0ffc617406380ba148c03184e3031a28f403d805d00c6021c00a85010756148c2eb8013071a28ec0af810502b603345068a0f013f45144cd407b80ba018c2718a4280c7017401080150a46002c004819700c6020404f818d086a11fc1048a3d0a0228ec82b807b14aa04b203dca3b00f6292403e82c71c3626d44d480271a12248c2978ed4813f0084291816f09de090404780c880c7017404385230016175c031850509d210c421d406380ba021c291801500160634076850108fe027c2188a3b00c601ea076c5231b31027e23885230bae004c00a800b0a0211fc1c684311476057c031809f141a283c50888d9133628242df814880af065c18b805720f9018e009838d0a46175c0af812902b501760438021002a148c005800901da049c09787d500ce0c3452482e90bae0ce419985ff00ba04440c6847f00c50176009800901220664089820b014604d4148805d0296184c64840ed8756046c07680f70a4618040108015001600241b684e1024a42ac1ab814c81db0084291800b0332002405882a3024a17f4076814c8237021c0108013071a148c00581990012065c08d80b10546057409285fd1902051419f808102be0624160853f004e04e44108c8f150e036c0c78a7d1c263b043a0880a8273065c0408013071a248466a825482370084009838d0a46002c004819704fe180408d812500ce0db451d90711f6241a4819826d1c52384a08dc5230c0209fc043802100260e3400a8197028a03dc27090ab06b209e42eb9049002606640cb82431c26344438f8ccb065d0416009838d032e04e207bc5230c0209fc11d40ed867e0d8414e40c983320a8c0058021001204bc2748104815b008400580091c09021e00a8087015a1a8c27784e101d901ee03d8a10815b05640568153023628ec29185ff20ae05640568153023628ec009838d002a222c29185ff010e03dc0cc8197022205a40ad81631c2603248ad910104de45c2064c19701920a3c8f98273223d05a6009838d031a10d40ad81631c26460c009838d0332065c197825f04da38ac4e24163833241c48af828f23b1056e009838d032e263c1218ffb23b209b4894415982a602b4291819902362cba0a9c0ad02a6063410b85230bfa1c3c51d848700c5054e04380ed015a148c26e85fd0e1e041651d811081ef005458640ed804200540058009024e04bc18d82e8810f02b407680f7020a063406f8086826b272c67040df8042002c00484e1067204ba043c35b06b20d5c0108523001606640048087066604bc26e8b2e810f004c01085230016066400481970482021c26e812f056e09e404881110226082c051832f05220a4c812903f04da05a2051c013001202440cb898f0146092406f41139316260c2ee896e822303940b940878a460904072827f010d041607b80ed002a0d5c340868306b60d6405680130042148c0058009032e1414104847f111610d408283c9096e04bc15b8333067202441038a3d04fe28ec819907119323ec2082c0ed01ee008423f835706b60d6405680130a46002c004814d024a0adc1998339012228f413f8a3b016a07c47a540f7867a02b41a28105147603dc00a83570d06008429185ff02d603b41ad8023016a0f240b94105804205bc10b40f7868a008419e80ad02d603b41ad8359016e065c0cc81eb0a4617fc1cc80f681db0d649aa40ad8b9e02b2075c26d1fb9037e06f8f3681cb004c01080090a423792059c0130712032c1218e6a815f004c010800902da) (ReplayFast.packedGroup 6 0x3fe02687da81ef013464d40f5809a1f42077c04d17c903b6026851c81cf01343e94005809a0012072c04d0d7d038e004865681bf013440240bf80124972006c009001902c60268c2481571fb42c7407b80124b5430a85b708c20bb430086990c8e372414e4057a146013485a80ab00f643d484f854f219a015c05f90e880af43d486690b50a9e015c871849313f5015e026852721ea42d42a7843721e209bc0588fbb00ae1f6c61682b10dfe031423e8576816301340e4873480f702ac84c80b100f642d205bc445195901ee3868759219e437c148844500f63ef2058c0ab213202dc85a80df0a9e02c206fc04d219e43cc1488fbd18e630b205bc04d216a10dc87290c70a9e02da06ec1cf00d5033e22287d6815702ac86040cb809a1ff2055d099216a032c067870d01ba037c0558549002649c43e587ef218902ae86b90c9088a02aa06fd0db21da11142a486d081bb002438692fd0a86013420b87d31b5a42cc5de90bc819f026c38683d101ba0a44067826f195a338c2229018819f436c0678ef081bb0f4438690c51dde033e01884d0819742dc85a870d0012013428a8c0b0fa6495485990bd09524052064c009259d02fe0e587db0e7e2bec7dd40b785222af47da40b5806237fa059c04d0d8d02c602687db0ed242c414890bf2162350c7d940af8b7642da056c549217502ae1378a50814b105c2d9893d05aa368a051c29700d5027e1c88b5681231124048409d8c2a16c4300843d0da1026e0048cc4812316642c6408f809a1242046c447051e32b2043c44700b501fe231838a80fb00242d88615174214fc1ac82c1058e09042ff809d13ed01ee1368cac80e701346ef80aa80e301341488a730d8e099c3a48acf03590166303805880d70134394406780121492031c04d1611017e02681c90811017602686f080b7036c0d44059a4962b440db4057809a1932011c0db03ad00860268cef252d007e0048d66802b002428a8a210b6e19dc30a84fd127a27dc29f85a306de0c2416385ff0d320622009c04d0a92326a008c5bb07a610dc2198557075e2eca005c61b0a71002602f800b00ae14f402b800b00c6149c0f080110046260400f850700260084079801500120164432808d02f61a8c47d81f1192a10a44c5400b803e10440cb819903de008c00f850d0a0e004c01080150016002402d806701ba11dc42f892d126608b402e8833011605ac492893f065629d4192836902ba2474077892305ee224c15781850732099475c4067832e06640f78023003e141c00980150016002403f8477106603fa02dc413003d008e00f80130012086c039821b00b6008c0338ead00d6018c00f8507002601c400881f100b205ea008c01f082a096429c801125d901c600f853d082a0e62035cf6f00cf016c01180630026086c00f8507002a184c79f8057192a0dd434f86a306b20d6c19f92ed04fe17c429f4063803e143407784a5059a14fa011c01f0822007c209805b003e14f40e2853900260e2410d850d0a0e005401180d900c632543098f650d3e1a8c071861506ae06ec1008e1280c7004c10d8f6f03e2053c829818f04160a3c95b81b680b7016c02fc01f0a1a104c1a7405b8436016c02b8197033207bc00f850d0a0e004c209839901de12941ac817b027d016e75686131c8101661ac835b00464bb202bc411003f007c02c805706ea2c8c2828c1b00bd015e02b852300b601641b886011476018c088818c80c7121c02c405f80420054005800901be13843c4405b80ae0164291819900e20164161841e80af007c00980590906063427384dd09d200540058021001204bc3ea805703e2049c186805f029a0f442d582de80af0164241818d003e1374274800b004200240978067024e017c05b80b51466334a00fc0590026008400a800b0012007c241818d09d2137403787d5025d007e02c837100b2148c0cc801f0c0217f4161833f0539007e00980210012015c00f816b0121007e02b833b0686007a02bc05b00ae1c3c00fca3b003d015e01080150016002428086a109c204ba00fc08700c6016400f8cdd141a148c2eb809e803f008402d8013071a01640058009032e121c0c680e5015a05b40578baf00ae42a4097801f094e313c03e81f32261018e009838d13fe283c4f589b7146a0dfc2ef816280bb017c00983350656280a02dc06726aa016602e80a300b2039c2cd4059832e066402e801100b6028c02f81eb00460084005800900c6120407b80b5031a13a402c812680c7018c009838d00ba016c06780a3048e0664008819700be07b40648339066e0ccc0528c9504fe0634310908c80c7028c02f819703320174008805b00260e340678521048e07b401080150a46002c00482e9011e0c340358123077a10c41038063054218542778a29192a044413282c9182e226c05f88c880d7004c010800b0012049c05880f504fe3254829405f802a026a02dc05d0b36009c00980a300ba0044282805f07c218b429e807b00b62e3c1cc80cb135621ac4b7806b1c8101ee051805d0022017c1f080e5004e004c1c48021002a06640b6806f0faa03dc253827f01662ebc0be8c0d1a11017e05180e700ba004403d80270146004c02f805b171e0e6409b405f80ba004403d80e5004e028c04380150012148429e80ed05d20d8c186830b016e017c2bd8ae681db))))) (q (q (q (ReplayFast.packedGroup 6 0x1f2c8cf4045809e03cc022800c839f02cc3b3827c830f0a4465c938725064d6c2f481c70cd5052e136835e809f067c0274083851e052a027c04f010644220afc391030d013e1e3815f009e2bf425a81cf01060f941f682491e120f148d381f9209a0a3c64b82a1235509260418249009d057e1e38083009e092425a8afd039e3da4784904d051e057c8d44249896a2bf48bc81cf81760a2a027c04f0106067c85b406d888e0a3c0364187839e0492041c3c7030e020c1248afd07aa443c1e2910d0a8a0d34813425b87361e54396418781060adc041824915fa0f5420583c5220a0fa40c38ba5064e12041c5424985724264041c2bd05860f1457e83d501063c347878ee90a8a0d32041c2c3057a0f141098afd07aa020c24f80410aae058c20b81b1054611ac12481f9058a096c223828f1751096e7d3825b20ad0b168238ac5069909268be91bf04923f6a161c083093e0af41e28ac115fa0f941f6918f231a151407f873f034a0a8412a42bd85720f147d990b12176291413681a524fa31dc07a408381060af41e28ed91e1a155c0b18f13088a0c1c78742bd81060af402183c5058600b47b6855702c63dcc15982ff1edd0b0e57e83d51662111422382c18aae0afe0b19056857b0ae47a6802d078a42ec0a290bc81070ae415d808315fa0af43718f04857b2bf43718f6520920a3c0af918e85771c348ba424f849e2eca041cf4d1dda020c3a490bd1972056486042b9878e013c779802f01660f14886817d221d0ade24f9104830f443c8858f51030e443215acb9f05671ed43c784450f7d0a5e57d8fd684ff02846a7424984da1f02027c3c7052e09fc124804f052e0104781855702c63c4c26782910ed2490c1368ee0855310dc8c04297852e00bc2ab8163055200448bc91ad056309b4157c29102f10aa60088fd6852f013c124802f020a1bec2ab80410bda133c0b1829723050a7e1e291be852f2a547f0428982c6460a141c7b5181109e67b5818f1e5d09960c78fdc8307154436540cb8f6e3022027c557009e097c7b1816301663dcc3b3829117ad013e124804f0aae058c12f80cb1e0638d478981c9023a0992065c249009e155c0b1825f01061d2403385b3019609e2027c55702c6097c1e2804f030609fe78480118b7600420c1c3c504fe16ec2d99179234e060c8d54011877e0f142578283000e0042027c04f09a23c4a027c0830bda044439e87b70dca30248df81f9170e2bcc0274283895e10dc513821709ce2eca13fc55700cd09f68bc91ad0f9646aa13dd179235a32e48d4419d80660672065c27b048e032c137917e84f73ab47588cb91d4109e67578f71048e470a124c70d049109963a4938684bf00bc0198ed884bb151407f42598b6e0322124c55702c609242ab8479079246448ba9193231a09bc1488a5d00b909268c7824904b1096e1488c9284b30f140a2918c84a300cc0a6402180660082127c6a506ae0ce45504249805e3c120c1c26f0305091e0e4819d833a2f62121c297029508f6018860c83ab15340ea423b8722193a11cc2f71b4d08d62a6823483730a4c0dc423587ae0862057c5b1015d08a6149805c8403111433a40af8c2a35ea056cb1700c5015e02b80af216a426410090990b6e032405640af815e015c85a9099040331cc11640af80ae42d4057870d2182426410080ad815a42c2100d0990136105c6d690b11f6642fc65d8dd708e902b60568228815f42dc85a8057213202bc21b80ad040102be05780c8845f047440b422da16208a61048fb284332cc497b860c841f20bc61341e183c249da105c0ff0e7e03dc9388822841309b40314207806a055a100c0ff0e7e03dc93890bf104642c20f8c3d7155d07be5df80e683771dbc5cf409d87ae2ab202bd0a30376027485a81f100ae426463981ef039603d493e90b1030a1ddc7dc41ef8eb243aa02bc057216a080484c85b7019202b40f74201813a42e20f9c02b02ad07c602b809d217242642d880670a8607be0e590b1030a3eca0f5c439069107a6147814283cf156403341e1a4aa039a04ec1bb216a015c04e81e0833302cc589409d8b6e03240569099013a1c348598fb301ee49c407a927d01ce42fc85890bd0ef606647f2409d8b6e032484c8fb3015a03dc938809d050a06cc85841e18eb2430a0eac3d7069906ee02b90b72132075421b90b518e606ea0ead0b50b6e03240569099216e10dc0ddc0f7202a49c485f8785216106e6136805c836709b492141a98bda2d420cec0b30e9106661eb81b30155065e0fc813a832702ac073404d809a191200ec04d00390646026849c831f0134201418d809a1faa0c3c04d0ddd06160268408830701341aa417f809a061a042c04d010905f602691ec82f701342334179809a29ca0bbc04d0e3105d60268d7481070134041400980124cca0b9c04d0fc105c60268c3882df01349d8416980124daa0b1c00925a9057e026819282bb0134632415b809a1b120acc0091441054e0268742829b0134608414b809a31a20a4c04d032105160268afe828701346164141809a2fa209fc04d15dd04ee026923a827301343d14137809a197a09ac04d16d904be02686028253013432e4127809a3122092c04d05e1048e0048372823f002498b411d809a17e208dc04d17c1046602686ba8227013435c4111809a48b2082c04d2451) (ReplayFast.packedGroup 6 0x150c0a682be82e705cc1d0427ba31241248c38ea3039208e614781b70e921b343da938b058501b67ea8ea504da017c1e7806c838f00c4774403b8076008409cc03f0019014e13680f501ee017493e9271051a0a1c57d81a504c6071c11c403b809e015c01d8053009e008409c8037046a17b41c983a7237504e67ea8221086e04e48cf40538076013c0298057230e00dc1fb918e807700ec0278057232e00dc1fb91a884cb0714704425b8cb2315c330403b809e015c4a3803b009e015c010804f04b6013c0ab854302c60b1212dc02f0441090e05f8f02844302fc78341ef817e3b82036c543051500ee0278057014a125401b806d22ea033c01d82890aa645f2036c38907aa349c30640599c123c1a010c06d00423d8c7978f3f0e823daa010c06d009e008402b81ef017601647bd8f351f163d1c1368c5502e101660368f630e1a01647b2421f805a3c1a0f7c04f00da257c0c9c15702cb00ac0064059809e00847b3805902ca0e8479f41658a86058c7b940598c6202ac0a684450522039c02c81ee829b0e941d192a881570a4405982af0e921d9c1359387248a4a0c0e3815706420b842a682230eba1dc2036c2bd0486013c0108057015601b403b80350cea10f49bf91a5029a46a203bd1991faa1d04825406d81560af4121802100da059401a83d909a60d2c33a811908e61d2422186e900ee088413291b280ef1fe403b4165809e090c15e806d209502ae027802100ae090c15e8165032602ac01a83d90cea046421e937f235a058c2a1827c8157090c02791a102c6150c6fb919704420f7405584370ec60b1a0c9c5d903260d2c33a8749087a4dfc13d4193854e32e48ce41658a4e087c0368193006a0f64269834b0cea17b408c8749087e110c1d386e900ee08848e285b7019246ea03bcb33248a01dc03a828d02ca101c12d4193a342058c2a18df704420f740c9421f888a0a0c14886310e921d9c4089387248a4d6c94185e9038e087c13586a905c22d243b68e1e857b0ac4121834b0e920af43868035000a0b0e8c985b701920e9c8c642bd99720aaa158c04f04910a9e3a39271169a4d6a0ffc2f703fe1d5c170427982e2413a128c3d11e0d091e8bb80350a7645f2121c0a51ec6086601a814b9a4e055a08bc7e5040d02960279176808b1f9407f40218042013c02280a502960b3a052c03304a202cc3a48117014a46ca022c021009e3d8c01980b30e9245dc02282bc833b125401b802987ae00a20a5c03704f1045e0c78acd1f4d020e5708778808b00dc0a683db044203948304021808a008404181171ede00dc0d44117806e045a041cf6322fe00dc2f6807b8f4e153415340458042011401b81b10106052c79f80b30ece1e140ce8f85056201ec7ce419d806e0fda0a5c70d1eed020e01b8083022f029482982191fb9029601b80050f4e0b2a041c0830e1a4752041c03702224b1411083db048e06745ef8075038a045c7344021809e01140418f670b76029416180212339029682e8b0b23bd020e7b38033016604443a492c50106090c8ce8bf920da178c1c540838066473c82e808323bd0116022804f02960b6c0528f69006e00143d38495019e0e9c16f8f9f0e223e6216fc3d717a90b6e0528f66830f1c5c9ad40a5806600143d380a5030e344c153418787b200cc00287a7030d029605291968297013c0a582d38e1a251c8c442cb87b6153498c414b82961c347bf414b806602cc00281130ece1edc37c870d23ee473c0a58ff081070e240a8822117f90116027804501060b2c7b38037046a3dba158cf9f1e6e0ac47be42cf9e663d147c687411ef10b2e0418045009e0b2c16982cf1eee3cc47c181cb15f61cfc6138f8485a700dc02983f71f090b3e6878f631ed63cbc2168f728597013c0418f6685731e3c6f842438232492c2ec8cb90595014e1c985bb1a1e10dc21982cf00a6169427f408384860ae40418044843309b40b8408380660414938808307b208642a1854d0a920b4c07183931a5e1e148de42d39fba0ac48e240838066046492582d301062fe421e838b231d0b4e01982cd9a5e055a161c03305862c2c165d2310562400a164c26d02f10b0e7d582b120f1090e02782c304850b1e8258785233d0b167ea82b12341090e022804f230e090c1c542b985720114027803322ee0f6469382188587412c585919c857b380c3fc91e485730114027870d0066461c00287a7072649648c74243887a11848258243234109f613e91a885571c348c742498e1a461a022c2491ed201140278249232e45e46898b528493011402782491ece0aac15c85b7039d0ae601b824485573d9c01b8495019e3dca124c04500662b6c3d382ab0492013c12842ab809e01140198adb0f4e0294124c3d9030f12541d4402195da1fcc019811907ba08840108b311a460a1421e85950b221812052c0a515da18c4155917723360bfc6fb828b15da20443b3874900661114067848f030d0296576876701e6154c8bb80a502c60922052c0a50b6624f433b91a105aa342c4fb42b7892a2ed213ec2210155073e2a18066808b013c0228ca1039e013c8cb853b234d073e02780450aa6328423c8163039d0116027827d008a3d9c027873907f909468cc8251233909f6027870d04f90a2e0b191a084fb00cc00287a7230e34348c7404587a20112124d1772342)) (q (ReplayFast.packedGroup 6 0x408e82510272096402b8037092a00a406791c484a30474000825900a637048d08fd504da2d7c604411d80a6370412887e5041203b405f82cf02390c5e55291a8862b46a47eb8aa504110c2675585451d590bee85e854521750006184800105f50c26000910884970c6412540018e1a0bbc1848319062a0c9c184831905de0c5c5bc800120a50c9e8ca83090632020c82c432384da3e9a184c2ef06460f14184917522fe411c18d808286130c247e98d4104110c26184854b064b020c11c4323a32a471c82c83c507ea020a05bc26d052602da0aec44902b90c860299122863b34e48bb431b8a96461218cc1871939048606d812102090c5e64e8fd5041245da18acfd3041245d2188c517234d0bee65282fa861f111c07b834d253a1e7a186c38319510c2e62f91ba861346ec62f82091fb90bf61048fd285f73f5c10491788203010408042f38e1a0bba178c59715450bbe029910481c302ec219859d1a7a129c070400187ae124c000423d892608f204ac02d01290bb61eb839482cb109430040fd889a03f2093c043096a1cca029c053221d03562dc860d06a22cc2029c0d5024e441c2a681650176015c01b805282cb441c0b2803c85d302ec02b82e5806e00f2029c05301d9025604a8be30231049e88480d5220e075481340d5a21e0f140934055974a035402a4127a20644347e08127222210dc88691090a8a0b92093c271024e4a743ee82e92212067c56f911485d3123481342e79506111c6c142e58106409a171c13d0662186c21d42df87ba4e5216dc3dd00660bca169c2091ca502461498090859f00c477042cb806238d2164cfd7058f09b411742c584123f5a161c82f10110afe2a6854923d507a601b81e8857b00c477e42b1806214ea157c66f233d0aa61fe8056854f30840ab428b8a9a3272141c11b01fd09fe017815681fb1a2407e427d8a8e054a13dc555217509e60168eec84d700b40ab426998024002128c7e5049708247ea424984da03c211cc2091f4d08de09b80fe833309b401982dd0331039666b80e4844701ac5c4805c83df0abc5c49386825f04bc0e281ad04ce05c20f4c18702ad06860d68f39035d063e06d801c830f15342a791c682db153c8e641678b72019a098c031006a3b6208bc39d022d02962d88c5a81470d8c1254077806e34da00ac19b002901be14982c880db0824797405b83ee04ca01ec053180900862a28082802b0054027803d233201b401e80150042016c03b80bb014608d48d9406d807a01b400a802100b601dc01f80bb1fb201bc051c03102cd01de01e806d002a013c02b80371fb209b413c405b807a016a037c1050e0a044c37c937f087a09b415780c7026202ec83784cb210d00f601e806f1f4d00f601e806d02ca063a01ec06f1f4e01b400a804f00ee01bc01e804f0146310402b40a380da00dc0c7406f80da0054027807700de01b40e5812f0e82008401881ee80df01b400a804f00ee01b43a081cb025e00f401b8b4280db01bc027806d0176015c610807f829645da00cc0db003101be051804f00da01bc010811f00fe015a051c243004101fe0e58fd102ea1cf43bd82a880db00f48bc405b807a00548d2403d814a061c01e8173030e00f40528015051e016c0e58741195601aa02dc05b231601fc8db405b9fb209b4671403da2fe061c00a806d014a028c027917b088e3f4402d81cb06fa001c01083d7021600f4750803104363c0c93780a10187102c06140a3a2fe02940c3806f03961534051816d22e9061e0529047030e072c7d38d2f0309061e00a904e82db01fc8c140a5830e0292041c4470da101b601080bf106207a40b681cb00da0084030808300623b840c283530a923c4c12c8f0c8107072c0c680b304d209ac39e87490fc630140d087f9036e08dc14682230eb6020a0f4c06d030f0054027807682db0054036804f233200340158b950a9a46ca0b3c0bf1e1502ae0508a7a80df00548bd406d8042013c8bb80bf1e0600c4693883d01fd014e3d2887080771c347f9401580de01b400a803b0042013c029816700ae02ec0b38b43209a0a3c39b81c503923a9c7048f09006202aa0b3c037015717b43d3887101661d9c8d490530f0a10dc8e1405380de01b400a803b0042018405581731062251c3188fa71a5a09f402940ab928e18c42f680ab02e60e9c82b871120a102a613f834880df00ec386804f00de015c05d918900761c34027806f00ae02ec0368015004241247e9823904da09ec0e2817100623824782406f802a013c0378037072601f63f2815680df0b4c00a406d80da005401d804f057601bc69380371a5501be428805680db005415d9047088e12345f586d10f6e0e8c00240599a4e1fba00ac04f00b2029400a919f2342058c8258fd50a8607a202cc07d014a00ec010804f00de016403640a7962e017203ec0a5002a013c3869187233e412c5ac8fd4802b00540278437232d01be02b80bb232d01661488fd5209609b439b8171038a00bc02c401583620054037807d014d01be02780a500de0922053c04f234101be5a68186802b008402781b1087200541a783490152029c15083d3095a05b46c28bcf00de0b9411540158562013c02b801523421114604929d02ce4674094802f04a2307200ac015027904c6098828f2686182a0f0c54d03c101b6036917684fb) (q (ReplayFast.packedGroup 6 0x46ac8cf91cb1e220abc1ec823c812b3abc057818b2356467c10091c880c7005c3ba8097078a3db4022801700c602541e280971ee209bc37b8f750cce0f1c1408564812f0f1404b826f019e20fc016822e819f025c00b8063078e0114137803d012a3c540678ee0812f0f148de8097078e3c4204bc02d03f22c5c09d40958086155c25a83c5078e02547b88f691eda3b64140826f1912025c0d282d50e7e198426785b71ee502561e283c7012a469c78491ab0a2e345c1378b4e812b0f141e38afd07aa02bc13781391e1a00b404a8179031a086c14281bc8273010c1e283c70aae18c40a4817f05fe0acc0c940af9e2205248de4063878a0f1c7578e411d5638d4137803d805a065a00bc0632162018c7b18063008a02bc00b9177086e45e40ce8adb0f2207c200bc063015e3a848bf804515da1cf4019837d07ba0b6c1198381010200f41fb91db1fce09cc3bd81c5002e14fc2528a98807b00cc01e91e0815f018c0579179006645fc0cf831b02ad02be0228adb027245fa031c0631e9a018c02280af1ece29c40a2c03d1edd02be03183c5078e3dbc7b6825f0289018e0ae843702ba0114057806280f7327c5cf406380ae04dc3d3803300f6066403182c71fc506668d181991fa901ee09b8791037201ec0f8d1a9056e13e42a180e3238901ee09b807a837306e48ce415d808a02bc0ae805683d30c640ab41e795da2ba20dcc03302ae150c2a691971bf613448d040af815e10dc0dc8045217e09bc40b80eb81d637fa0dcc0af008a10dc0ae41619fba3c3c13681610275064e78a81631e2505fe8dd81491e1d04e63c88aed05be0f1407f82ff0a8646fc6fd80b6815f02bc02240eb878e09e2057c139015e08b41e282fa815f057405780eb15da1d9c0788dd3238d057657687670e7a2c5c40640af80660f741c0815d015e3f5c0cc8dd3235d02be1ee8aed0ece04dc3c8803305be042c6e9832302f203c414291b9015e47320aec033162e08ba09cce7300660b1c7294135888e0c1a031c3d90b990116179870d22ea1c347b280450e1a018c6a28207230d033e13682c318a1018e067870d008a3f4c1e4919504da358c03140d585260572067c70d008a3c146a0826a8193151c6b540ad84e22a02022c2bb008a441405f8f51220e05fc88740458e1a3d9405683c5231a0e74022919314ba033a05fcb9d1a960e22056cfd30846461a028c02d1e1101160ac9186808300040208051033e45fc8bb82e9008200a40008051033e090c8bf91770a9a00c4022405180a2000405f80bb073a015c01485b91006150c02081b880a301048bb804100a20f1c7814051800202fc05d804100a20e7409a805680a302b401480010b7202fc40180bb008245dc6ce8fd1216207e401781110dca014205fc0010052010405f80c91e0600c469c8045808a45fa064c04102d245da056c041220501161eb80d4808300a40208053000216e40648001033e1f9421b80ac808300a400085b90082200c2a18053008a04e400080bb00ae08247ee82ed1fa904e600080410176011402b91c705ca468a022c029000216e402088030a86014c1e38045041209fc7704045817608b2020c1690632064a014c00100820e4c014813900890756082815724e234bc94991c2827300041ce87e501760aa2022c001008216ec014839d0272015c0e783fc80830114386917500520e7400080410176015c0228135806e04d20dcc0ed0f4a4614118917e82973a8411d917a826b0e7418e8d2a808b0bcc014839d00021c3402080bb00ae01146a29193019f3f4c0dc9048808b00dc09a80450ece033c1248fe0826b471c8e681f120b1011601b8dfe808300a41ce813903d2015a014c00100520e4c01483c522ee1c3401483c5049604d2014c0010e1a00a402080450176015c09a814b23ba07548ef414b8296466a022c02900821c3409a80450e7e466c7ea8b3b044101062de8001008208e400080b702d2079c8be870d01de209c07680bb230a45d48c1917f2162199c3448dff0602041c32041e78e1a0bbc05d826f016e03fc3b482091fc603c47d940298052467c000804103ce08e62dd8557095e0ef41f6824e83cf1c340f39181016e08247ef41e780a6449a0eac545054d052e8d08b771faa06e4825413580a64482067c24905ba4dcc7d340b787ea0c2a02cc5b503cd00a621b80018e1a01648bc805900520c848c48001016e062c0ac87e52352469c8cb82ff04121e945a1803710e102de00091a9235a02dc8cb8d13019e04d48d5826f045208e209ad1a7199a0002067d19705fe1e3c254904c816f207c8d5826f078a0f1c8d38517142604d202cc001016e45d4067818b078a460c02c9176819f45d4563917f019e45dc0ea9046819f155c6fd87ef230502de177814b016e463c0679186816f0004128818b064a320c0b991a1016e3f5217ecc6d17e90b161678fd484a31f94192414b85de052c8c783c5078e4634560813524fa379c0d2414b805200042ab8dfb05de0f140a58dbd078e047413687ad0a8a3c3c260802f034a1cf437380508297155c6fd82090fde3f8208ec11d05f62bf41ea86bd152504762ab800701da0c3c3da8c0920ad00a6014917900520c846e091a9232e153416240298052047405f814b00623c0a08ec0291b8245da014c0291b82461c179918f019f153417e40299b82) (ReplayFast.packedGroup 6 0x10dc028803102fd01460ab80710a86038c1e2805082ff0f140b9d197230e3f548258171851e111c2b480ce829b1e3c06740b5806202d40b8814d02b505b6088815682c3054c774415d99d60a3c1b3414d8e9209820a4d17702a6412a0a3ccb11e7d051610181aa827746342a491868273414c827823b1ccd04de0859178826b36c485b4131862e00f46d88ac68247054c8244117805e0912010c0211ec5044e8238d3f22fd01de213807721690446098821f1ecd042e823808322e904260d78103835a068428c812c81e347348ca8db1235d03ae242862e819f1d243b38da8811f06ac0fb808e8197054c82640c9a58e09a2057c2bd228101ee00090fa80830104004402980520022000c001001101d63da848c80df2e7c22682b880db1c347b24065874205348f8839f0215014e75391a9232e08ec8d2405182da4682022d0590a8e414201ed1bf0a8a4712019c44d104a4dca004c0450012014a007c0c91e19002600780091ec5003e004800f078a347c03f4021837645da007c009048e002400780450eea006e56391790106411a00bc2bf22ed003e00780570012011400b84d6801f002402283c5001d005e6939176801f2b1c0768aed01d5002600780450012006c00b8df30262051200bc00f073a01140048057006e0512007c009001e0f147b3400f803610dc004803d02063dba004c0450012006c1ce800f00ae10dc01a83f7015e470a007c035046e150c2a68187086e37ec0ea91c48013011400d8009001e02ec659802b1bfe201c07680bb196600ac21b83c50a8632746fd937f096616ec7ea91a104b609b403786650b8e41da007c04506fa005c084801b00120f2c1e28233001e06c40198057026e03fc2a18c9d1bf610dc02b815715da1d9c39e855b0c4e00849178def1bd6488c1378c7d1fca074407881a305b20b5c15681828043015c0ab81130df22bb43b3873d026e20241ee854b05b60f440408433028e00841378c7d1fca13240d281a318062bac16c82d7055a08fc29781810ef900869199005152207d45c98bfe8013011400d802101760024659802b00f9008601080570fca08da010c02101da03fc09b80ea80430bec0f38dbc803700847b4804500360084032403d84163dc2010c0450036008468981ba8043045c01a800507b21e449ca803507ee055c0c3818b2389006e00d8f69003601147b383c51eda3dbc0108f3e8037011400d803d232e0f1418a403d878e0f443f280832095006e022801b078a465c1e2821f00e9006e03d803d00f6014403d80170036002402280f31bfe046439e86e9052e0c440e281a500da09b41ee8c7080f7006c022807b00fa00b47928eeb09b2020a03dc04500f600b47868ee9026a3c3a03dc0050086055c2a18acb088e2a4a00dc045003600cc03a83c5232d01d60028157019601d41e28c9c80eb150c6fd83c5234100ce01983c500ad006e00d825f04f100f690e8f231ffe09b401e406d804a024c63f80748037055c1638dbc802f006c00b8f62803f007c8bb4047a30a151c8be4017802e01b400d80451a7206ea00bc06d008e005c0228a4b26fd01b600b804700361dd48bb40478036086400d8a7f003645e40238045003646148bf831300c7111c8234047803601148bc917d22ee45fc183844502b2460a00dc01b008e018c2da81cf00d9018e022801b00c63da4032c1731e7d018e00d8f2f003601947b7806304110196023801b1ba63d9a031c54b11760f147c9401b808e10dc022804700360e741a5806300f600d408c925509f2055c2a1854f01c64732031c03502221e841ec93190a8611e200dc04500c6006c8cb919d193a019200dc047002e006c022409581c646b200dc0cf005a006c1e38f088037025416981230036185400f8330803700b4076878f0dc2006c093c3c71e15048e01680ed0f1e0f1c78782df1e25033e0ab80958086025401683c7019d04768e68547237d033e78a8547078a3c3204bcf150a963c3a04ac2c9000a150c26780e3239a151c14f4063808a011c00b8063012a465c8ce806587ba0d34825401b83a60e4400d8065189902566e9804680c7018c2a186310b7a0bf2031c063005a2bf425a85431bf2065441f8545078e3c3a031cafd0a8612d40218bd101e60df46fc819507f20f1c2768161024e04745524047812a011c0318f711ece082c2a78f7507261ce204ac045012a005c0238097015f09bc01a80f306fa06ec1a5813b031a05e42a78767052a08fc156867518fa10f417b831f26fe04e204bc045012a005c0238063006a02ec04b834b055e2e7a04bc235238502560238063008a0254057802d1e0e048c00b409580c6467a023c0471ed2011c79f8047008a018c0b98f66808f025c023809504de005c07980cf006a0d2c09d818d02f2081c3b3823f0a9e152463e831f03fd033e04b8063008a465c825844707a2466c183919c812f02540228063002e025c13780f306fa033c01a834b027606340bc8767047e0ab463e831f05ee0a54103854f027336d46d340cf9e0e00b4057cdff1641025e318826f01e60df4057809703163c1c8cb91a1005a134204bc63104de03cc1be8097015f00d41a5813b031a05e43b38807047e0ab463e82f7063e0a54170876d0b861de204bc26f1e0e00f48cd4095812a011403183d1233e46f41a582ff238502560228063012a)))) (q (q (ReplayFast.packedGroup 6 0x8c04e80208047008402183d10fca0324021802307a21f9403e821b00ea039a011c04307a201fc010d17500860124010801307a216cc1e6803503c63a848bf83d7208e10dc8bc8447152e1e1c3c686f90e0a1dfc0118ca90406460c1428096806b15740f28dc726a600d2010d17500860f4456380210086004c1e88ac700b245f48bd917f07ae165c21b917900fa086c0318c3c80fb028401c80c324dd016602183d122fa45ec750815f22fd012602480591a8a048a024c04900b2010c1e883fb01910126021804903d6004a024c04900b201f48d7805120b101f602180590092021c03e801307a202446d8805120ae0f342d88615014a099c1508aa90c7e0902048c013209a033c38380230ab20252043c059009201f402c804307a21f940a9808680fb024475340498092010a02cd175008601248c2811322f101261e880590025011e21b80128087010c00791768087003c8ba80430092003c8bf4043801e3c0a01ac5d30a81004e3868013006a0f1c0074035806a0f1c0094035802601f4009803522f20f14023810a806b3c0c02183c52162011c13f4017984242c2009c01300b60f443f2401382921c3402d801307a202a43f2801723123d9407f8035107903260a981bb1e7d005e02d801307a2005c06480a90fca032c07b81bb253a3dd45548f68819303247e981bb1e5d02a6009805b07a202a409d8f65006a0a0a054c05b07a21f94009801700b603fc0dd82230522046c7b980e114e1005e02d83d122ea005c010401380b60f4400992c71fa201160a98fa68027004c022809d80b60f44054404580b60f44009809d0fca0114065c0cb1b62054c11180f720aa415c14287dd04e21b442e2843d0c0e34c204ec013008a016c1e8809d015304ec091409d8fca054c829815703c200dc21e937f202901fe3f281530271004e02d83d122ea004c8bc80170215004e02d90470152016c1e88ea1002e45f400980ff0e0a0272022c07f00b60f441fd8153008a415203fc05b07a245f48c28013253a2aa403f9178813b008c3e6918301c242c203fc11f060a42c203ad24b04ca06d2038c03915a9016e00791771e0600c403f402d80b606ba00fcbc1042d00460b58088801f1c3400f802d00ea150c04e8011078a2bd4007802f02ce01c408e409d805a01d404e80d1078a056409840d1878a02da04ec075005a0f1454d4075803e01d41228161005e054c80a4075805a01d4008801f1e0a42cc034802f02b6412203ac01f00ea0914782827f216501d601580bd001900b600f8077025e320c00f8077025e0914824402596e2468200fc01f004a010c1e28a9b005a033c3da848d062d00b61e28a92804b007c012802d022201d2016c11f005a01d60978c82804b461c2a6918e803f007c03a802502c203fc0a980e701de1bfc36687691f4e4124828904f0f9e1f649a7824504460a34143809d20aa09c482980c700962bc204ecd2d20a22d242de9053013a07140d588d504ea02d658e8a7a813b165c0da8125026614c410e838f03f6183a03ac3c501fe01d4088800480eb054c07f811f209217b4016c09b019e1ed42468f090062465a012c1e50aba235458e8024803f007c750801f1c6a00b403a82cb005e3a947398043878a10dc05d8042805b007c71a809d016a0b2c0168ea5093e390205ac01f00e902767538ea3012301447334075825e399a024c0310351007e3868049003e01d403ec3c5002245e4563810a80eb007c8bb8f0322ea00c40d4917e803f007c0248075033e155c03e8163013a00bc0488fd71fa636c47f0409d9e0a3c246d88f128123067c04883c5013a02d457e813107aa03445ac80ca81a341340fe9056816b04d4860409d84e2095c8244091a32247246d891aa810f414c043815f209d01f609780b30e9207bc1604075803e01f4162809100ea026a03ec12f059a412a03ac27104ad010e02184b1021202e4796812b0259012600f8049230a3f447818075078a011c8be817702ae1bf40ba802b2162411c085877f22f202e425880bb020501d618e807c8093007c03a809d078a02d400f81b1051e348405c81ad0342071436d9375036e0d5c1b087490e8e0a7437092710092350c7f1827d1fb501267ef8f1101b600640248a78816b41547d3804584e2011482c905101ea199c338409d80ea007c088842700c2024404d828f058a350c04e8769051603fa04ec28f1a86036c3b19133249632a40689245036e135419681cd0ebe385204dc1c72095024682a91911e2202d48cf407583d204bc82c812f016605dc1e29050803f1c3400f8075012215d4781917d056245da048c075003e011c21b813680fb2e9c8bb4075803e01d42ba807c810f469c7ed91b1010e414203ec43700fa05cc16780311e0a3c240b88ee880eb10dc00f80b700ea027404d85d91b6203c47e990490122463a04dc1b101c60a3c06e8d2100a2464c04d918a81c7412482b905302be04f4827409d83623f5c8c4904d051e033c06d80dd1a421c1c0eb91a5235a026e0528add12e901d68d3918d1fb605c4828405180ea033a00fc051003e154c21b8f0322ea45e404d84d10511007e0288f03086e01448c2917522f2026c268918322fe027400f409b806229fa028c09b00a1025e30a92da80a301447828097078a01dc0888ee9019e1ed4246811f1e11025e04b815680a3) (q (ReplayFast.packedGroup 6 0x41ac8328b7d20b641a481b86670d120c04048810700f9013e002806d00c610dc1e28417016e02e4043876900f202ec06180bf208a013c00940c39f420be46a140bf85ba04fc04a832e817301e41e2800500c6105c21b806d016e452c833909502ba04fc22d407980c610dc82a800500c6105c05c906521223ebc03c8c3a817301b40318005086e0f14014835d0c4e105c05b867d017241ac8349061011e199c304859726ae31ea05cc00520b201b40318005086e0f1404b8829010e1da420b80b70176199c80a82dd169602443448fb0816f422c8318b651f5a01e4844406380c602d6386904881630da41b08215151902be55c87e903ba02d2031c06d20ae018c82640ad84da0172002c0bf000a4122055c3c726be1fa42ba80b8800b155c0cf800700da4134002905680db0f1403640a398de0252036c06d208e02ec21b819f20b241547d3901500f30b7404a406d80f2028c055905100da0d7481a406d80f2028c055903501321c341e39049209e399c829839102fa37fc0928147038a0a6c112806d03810156112829b0b62351c0c482770532121402a80bc8157000481240a380f2066c03fc70d206a01048244079801e409c1e29047009e3e9c05181cb05c6413a027c04f0176021c3b490151f4e092482c40658dba019203ac00f22050046008803f00ea00e4386913e80eb00e412c8011007e01d4031914c80eb004401f8393228500fe0c5802880230044007807e80230f4400883c500f1004604c83d1044a0d741688723160a01d401f8227002101fe1e283d100fd0216226808480ef01dc04c819f015a02ac15d40ad801e0d7489e40ab829645da03bc099023e0d74386807700a202ac3c783d7015a00dc3de8c4c80ef047c0cf85bb00a2025c93880af00ee02ca057c29b06ba10dc1b28267225a490c14283cd0c02090410b40ad86ba01443d28871015701843e48437238a46cc7ee80ad2385029e020917480b30a6c02c400ba292097439f855b04da069458a800b229a029c81a4005800a0ad2054c0050375029e0028228814b00141044073800a01ca026c0050099028e0028184810b001404240a1800a05ba04fc00502850176002805c813b00143684097800a03da04ac00501bd02460028640811700142c94089800a02c2041c0050105021e00280fe80ff0014057815680fb0014122406b800a01aa037c00500dd01e6002816c80eb076c2a981d9040a12e2038c3910a6501b646a85eb0311019600280e680c700143f74061800a03d202fc00503e5014600280ec805700ac21b8f70808f001408b402b80563dd40028f6305ba037c7974045889a0a4c186404385261c0a01ec0051a5500ae015806c806700141fe402b9ede00ac00280ed03c21e9421e937f14e221c2015c19f1ecd00260ab8005801200142a682aa804746948d58051235900260118043000a153401585431a5e37ec8e280650726344a002c70d007a0c640158393001200f40028071005500961e88076801300f402f8024800b00f482591870632009401580051ab24682002c025008e00ac0048005072201148cc4005863218c400280f302aa1e344078705089a0094015917715560a4c019826701ae17a417a820d09b604440308772808b077c03c4025808a011a002c03d005600141c98318800b00f40128d45193e00143db848d2095009601e9197008e00ac0c5803d0049011e023803d22810096031802480e30f4403b8025230e13448cb4043808e010a031c4d1230d017e6ac802a807b0f14015c02b0fca02dc01e819f00b70d74000402b80561c3454d403d8fca02dc0278bf7228d00ae05b802b033e1f92015cad900120e443f28a93062e2afc245805b0056318c1ea815903fa00f202dc09f001101666a38503028901461c88a8e809f003c02740098012011e01c80228013010c023800900a20264184404780a2011c0218309093e012454d4051878a011e02180470a9a3ab438680990a9a01048c74047808e010a024c0990081011e02280991d4901163868041230d010e8a4854d0a8a45041e29146806b010c01a81bb00260e740078157006e015c08f84371e7e0a3c0534043802600d407a927d00863f5c0ab805f15f600c462a8ea7038a38247844043807200d43ac83a120b100e6007801505e500d6007854d030e0054887402381a20c62010ccc1262206ba00dc00f2209002e386913f001645247489035228e3f242a282ff04ba09b406d81570dfa1ed43b480c1091a098c8a180fb01c2428a005c19b001600847ac400b8036002c171803500f9008689f83c70fca06ec8a0400b82d2006c0508039017a008c010926f01120fb41f2810f00e24d4c00540218046028401c802104560d640b580ab01160f0c6b983ed0017002c175402382d2028401c80350112043c038802306d2094c055402384220d840114035804208ac1ac802383da02aa010c369049a02aa00dc0a10072047c00d8ab70e95006e051822b06ae2ac2009c2f3001f004c1e3800f078a004a007c00f0e1a45d4023801a8027004c1e8805a8027004c7ea80131fb600842a48013008900867e880138e1a010c1e887e50292010c1e880130086008c0f1802103620f3401a813d00923a8c8c98291209210dc06d918901d211ac15192f28093011c0248db1235241340a684a8809346b402890568047) (ReplayFast.packedGroup 6 0xbcc09e81b3002a3fec06a8ff68033001c20b800500161c3400983c50ece1ed49c5801905c63fea00cc00f000e00243b387b5083a0bcc002841b0882105c05e800b01661bf4079828f0a4e09b412b80c7072e130c3c992bf1926012c5724013800a002c3868009051e003c0098ff1224206cc13687670ec2095c37e927d1d7e1d54013401380161c340098fd2802b003c7e180151ff9004e3868005000e004c04180390e1a003c8828009000a0a3c00381b304da1d9c0bc87b500622aa479040138072003c0099105001200141478007036609b43b3834b04ae1bf43da80c51552036476182a51f11004e0038009000a02341368012802f001c20b805a8017001404180068013001c15d80830009001e003800900ea005c7e84009800e003c38682ef000e001414780ad000e0054002800900523f8a004c007000a0a3c01180bb06f20172003c023001600ac00480210066009401d804106ba001405d8049007a3aa48db80db0b720b440e2801d000e086c2b791b3005e04140c780190e0a0f541bf83d701a646640a783c7020100be020835d006e00bc0939198803337fc59887f3087a1d34045400785360b440e2835d000a001c0e18b47050a024c00c86df0dba49c408c8d43005e46d402c8f0a803b010416881c5000a036c1ae8f6b1b6e06440a8801d06fe0394090403d809201041ae8005089a3aa406d804304e210dc8da403b808200ec04c803f1d620014042803c807f01041ae809905a2076c01f85b9007a16f40758164807f0104142809f013201440438eaf02ea38d40a080591c8100f621b8eae8077010401e8267007500f600281ad038a00fa01dc00501b600f404386ff0ed22d8406040258066008c005802b0042010400480050176009402281ad04ce011c026803b010e1bfc611404d808a01040d6826701764304002844d2726010a023c04106ba0014874844d0086036406d8b911ced0116020835d000a02ec0ee80451cee43a406d844d008609c421b90e6808b01040ee81c5000a02ec01d803f80ca291a01dce7b010a10dc73c40258042008c005802b00820d742dc809900ce00fc01d863105a2071405d870d0f7a42e4739812504f642d42ac83d7004a0e0201dc023001600ac01f8021008202641ae80bb217239cc861819f007500fe01180bb217900ce01180bb00663eca01dc23b216900ce0108023001600ac01d8033008100ee01d80231fc63f74005802b0042010404c819f1ca608ec7ea403b9fba008c005802b0042010400480bb000a18c416e80fd006604547f085b900ce010404c8e53000a11b41ae8051047602243c78fd5050a37c42aa912b019a3f6c2d482f080670d747ec40219f920024011800b005600840198b4480432d1421b819f0146452a004c023001600ac89e8fd1008202640118041000a02ec01d8ea101b60e4403791830b7211b40338009086e46040cf83c51b3a46140108667154d00ee020835d22f500ae38691750e1a3f4c015870d05e602ec5968069086e02548c8402b8e1a44fc882918d013210dc1ae870d005644b48c58ea30e1a10dc8c88271000a01343dc9193050a16e42ff81c30d0e086c0bd918e80571c341ae918b035e07dc099918e8017002c015819b00821c340528fd280571c340cd80a68017002c7e4402985ba0282011c023008a00ac0149142804700ac01f9179000a0a3c05680230075011605e802b1f96003c5b34023a2f23f5c0028045051e02b40119108808b008c03d802b007f018c7e540238056003c7e5802322a500ae3869189000206c48bc8fd70047450c1ae80230132014a001c1a70382000c0df4023a28600141e383c5017a008c6a380af06ba03cc8d28b6323523a9c1c88045235a15d402a851b1ed1008e1e2835d000a00ac2ab80ab1bf6008c753402b86ba0f1403087c7078e02f407991ab016246948d78b63235202bc2cb808f1d4e071403840298026002e0318017006a02ec0cd800b005201041e2803300ad00a62ad826d01761c340cd913f005200fc2dc8069078a015c03382630ece1c6c01583d11e0900ae0868d8d09324652005c00b0e1a44fc0cd826d005609b4386918f041e461a015c437010202ec386819f078e04540348ac104262e62005c19b0082002c8a3401780c602ec0cd8017005645fc8be83c500ae0b948bb4033a28200dc01e402b8e1a474c38680bb218a0f1401991ce802f1c348ba802b22fd002600b8008805701b421980bb086e01cc0e481c50336001409486fb00ee2c2c1728047005601e41a48907004d01e671b83c71d6901de8658e7504e6009a036c0bb086e01cc03680772196366c0304077886610dc0cd8005161600ac030804724fa068c2b88349120d01b603680738336010489e406d817642c421b819b05ca0184039927d03461dec48383c71521018e8bc8035033600048a1401f8482007c300404f851e02b2013cac9004d00d61368005051e0172002d04700c600d405d84370e1a001481a904b20aa3e9c824901500fe025405482dd0056013c82c406380c6414401a80050176003c02b9047086e412c82a8039204e03e482c4035800a01b4823904b006a02d2036c005209640d4000835d209e414c3869049047602647334063800a00241e8809a809f01dc829400580da0f140028063082e1c3421b80b700f202e404b8829009e))) (q (ReplayFast.packedGroup 3 0x26004802d04ce017414285970b6e005c00380610f8e105c1688c53003d000e00b80190036001c20b80010336002c002918f02fa00b437e8fd31b02000c3bf401b8016463200cc3c507a2002c8c3800b000e361c1814017801e002c89f400f802e0014004800f0e82002c386801a801f002400b800b00261c3400780352249005e00b8009000a0a3c03540178016004c00b81cb0e1a3fd200bc00f00161c347e14015800e105c5e94013800e0014041870d0026005c89f401380260024002804f0029004e386800700260014173801a802b1c340058fd28027001c002870d00120a3c007800b00260f1400c924304aa) (q (ReplayFast.packedGroup 1 0x463c004800f0016001c20b8001227d00260058009002e00548c6800f0016062c00890a6802f002c0039213078a00448ff894721b90026004800b2325) (ReplayFast.packedGroup 0 0x17c006870d0026002c8c58007000a0004224809c8003000c00591950016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38712 : (runProg 6 (evenMask 217) (s38712,get4 s38712 0) p38712).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 44] [32] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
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
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 54] [63] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [15] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h57 h66 h67 h74 h75 h85 h89 h98 h100 h114 h115 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u102 := (R (R (R u98 (R (R Z1761 u66 66) u97 97) 98) u100 100) u114 114)
  have u106 := (R (R (R u98 (R (R Z1762 u66 66) u97 97) 98) u100 100) u114 114)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u112 (R u106 (R u102 Z2385 102) 106) 112)
  have good : Claims4 f s38712 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3832,(R Z7267 u74 74),(R u1 Z13 1)⟩,⟨Z1121,Z4643,Z7775,Z1121⟩,⟨(R u48 Z2038 48),Z5628,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z3049 u115 115),(R Z6638 u119 119),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z340,Z4035,(R Z7380 u75 75),Z340⟩,⟨(R (R Z1358 u74 74) u89 89),Z4923,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u112 Z2274 112),Z5872,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3207 u110 110),(R Z6795 u89 89),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z632,Z4206,Z7499,Z632⟩,⟨(R u32 Z1532 32),Z5147,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2468 48),(R Z6182 u74 74),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3422,Z6966,Z3422,Z3422⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4406,(R (R (R Z7640 u21 21) u85 85) u89 89),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1788 u3 3) u51 51),(R Z5376 u100 100),(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨Z2795,Z6444,Z2795,Z2795⟩,⟨Z3618,Z7138,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3864,(R Z7304 u75 75),(R (R Z188 u66 66) u67 67)⟩,⟨Z1167,Z4709,Z7803,Z1167⟩,⟨(R u106 Z2110 106),Z5728,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3092,(R Z6693 u119 119),Z3092,Z3092⟩⟩,⟨⟨Z380,(R Z4083 u100 100),Z7410,Z380⟩,⟨(R (R Z1409 u75 75) u89 89),Z5007,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2320,Z6018,Z2320,Z2320⟩,⟨Z3260,(R (R (R Z6818 u21 21) u85 85) u89 89),Z3260,Z3260⟩⟩,⟨⟨Z657,Z4262,Z7531,Z657⟩,⟨(R u32 Z1574 32),Z5203,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u113 Z2517 113),(R Z6230 u74 74),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3454,Z7008,Z3454,Z3454⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4458,(R (R Z7665 u21 21) u85 85),(R (R Z906 u2 2) u50 50)⟩,⟨Z1886,Z5438,Z1886,Z1886⟩,⟨Z2866,(R (R Z6474 u21 21) u85 85),Z2866,Z2866⟩,⟨Z3665,(R (R Z7173 u74 74) u75 75),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3883,(R Z7329 u75 75),(R u65 Z233 65)⟩,⟨(R u32 Z1215 32),Z4731,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2193,(R Z5765 u100 100),Z2193,Z2193⟩,⟨(R Z3127 u57 57),(R (R Z6736 u21 21) u85 85),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4130,(R (R Z7432 u21 21) u85 85),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1444 96),Z5062,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2351 48),Z6072,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3322,Z6850,Z3322,Z3322⟩⟩,⟨⟨Z695,Z4314,(R (R Z7570 u21 21) u85 85),Z695⟩,⟨(R u96 Z1606 96),Z5250,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R (R Z2679 u100 100) u115 115),(R Z6284 u75 75),(R (R Z2679 u100 100) u115 115),(R (R Z2679 u100 100) u115 115)⟩,⟨Z3498,(R (R Z7057 u75 75) u89 89),Z3498,Z3498⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4522,(R (R Z7681 u21 21) u85 85),(R (R Z986 u67 67) u115 115)⟩,⟨(R u102 Z1953 102),(R Z5522 u100 100),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R (R (R Z2967 u42 42) u50 50) u57 57),(R Z6512 u89 89),(R (R (R Z2967 u42 42) u50 50) u57 57),(R (R (R Z2967 u42 42) u50 50) u57 57)⟩,⟨Z3756,(R (R (R Z7203 u21 21) u74 74) u85 85),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z300,Z3990,(R (R Z7347 u75 75) u89 89),Z300⟩,⟨(R (R Z1278 u9 9) u57 57),Z4812,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨Z2229,Z5837,Z2229,Z2229⟩,⟨Z3156,(R Z6763 u74 74),Z3156,Z3156⟩⟩,⟨⟨Z588,Z4173,Z7467,Z588⟩,⟨(R Z1490 u21 21),Z5104,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u112 Z2430 112),(R (R Z6123 u21 21) u85 85),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3357,(R (R (R Z6905 u21 21) u74 74) u85 85),Z3357,Z3357⟩⟩,⟨⟨Z743,Z4354,Z7605,Z743⟩,⟨(R u96 Z1648 96),Z5298,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R (R Z2755 u38 38) u50 50),(R (R Z6354 u21 21) u85 85),(R (R Z2755 u38 38) u50 50),(R (R Z2755 u38 38) u50 50)⟩,⟨Z3553,(R Z7103 u119 119),Z3553,Z3553⟩⟩,⟨⟨Z1025,(R Z4573 u100 100),(R Z7709 u89 89),Z1025⟩,⟨Z2002,Z5564,Z2002,Z2002⟩,⟨Z3018,Z6594,Z3018,Z3018⟩,⟨Z3795,(R (R (R Z7236 u21 21) u74 74) u85 85),Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3849,(R (R Z7274 u74 74) u119 119),(R u65 Z29 65)⟩,⟨Z1138,Z4674,Z7782,Z1138⟩,⟨(R u48 Z2050 48),Z5645,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3054,Z6648,Z3054,Z3054⟩⟩,⟨⟨(R Z347 u67 67),Z4043,(R Z7389 u75 75),(R Z347 u67 67)⟩,⟨Z1368,Z4931,Z1368,Z1368⟩,⟨(R u112 Z2287 112),Z5956,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3222,Z6800,Z3222,Z3222⟩⟩,⟨⟨(R Z639 u9 9),Z4222,(R (R Z7505 u21 21) u85 85),(R Z639 u9 9)⟩,⟨(R u96 Z1546 96),Z5171,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2475 112),(R (R Z6190 u74 74) u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3430,(R (R Z6975 u21 21) u85 85),Z3430,Z3430⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4417,(R (R Z7653 u21 21) u85 85),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R (R Z1814 u67 67) u97 97) u100 100) u115 115),Z5410,(R (R (R (R Z1814 u67 67) u97 97) u100 100) u115 115),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u115 115)⟩,⟨Z2803,(R (R Z6457 u21 21) u85 85),Z2803,Z2803⟩,⟨Z3644,Z7144,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u100 100),Z3870,(R (R Z7309 u75 75) u89 89),(R (R Z192 u67 67) u100 100)⟩,⟨(R Z1195 u85 85),Z4714,(R Z7808 u119 119),(R Z1195 u85 85)⟩,⟨(R u106 Z2116 106),Z5741,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3100,Z6704,Z3100,Z3100⟩⟩,⟨⟨Z386,Z4102,Z7415,Z386⟩,⟨Z1413,Z5030,Z1413,Z1413⟩,⟨Z2335,Z6028,Z2335,Z2335⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z6823 u21 21) u85 85),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z667,(R Z4275 u100 100),Z7537,Z667⟩,⟨(R u32 Z1578 32),Z5217,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2645,(R (R (R Z6245 u21 21) u75 75) u85 85),Z2645,Z2645⟩,⟨Z3460,Z7013,Z3460,Z3460⟩⟩,⟨⟨(R Z931 u114 114),(R Z4474 u100 100),(R (R (R Z7669 u21 21) u85 85) u119 119),(R Z931 u114 114)⟩,⟨(R Z1893 u38 38),Z5448,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2888 u119 119),(R (R (R Z6480 u21 21) u85 85) u119 119),(R Z2888 u119 119),(R Z2888 u119 119)⟩,⟨Z3680,(R (R (R Z7177 u74 74) u75 75) u89 89),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z249,Z3915,(R (R (R Z7334 u21 21) u75 75) u85 85),Z249⟩,⟨(R u32 Z1221 32),Z4751,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2205,(R Z5784 u100 100),Z2205,Z2205⟩,⟨Z3134,(R Z6744 u119 119),Z3134,Z3134⟩⟩,⟨⟨Z518,Z4142,(R Z7439 u89 89),Z518⟩,⟨(R u96 Z1451 96),Z5068,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2402 48),(R Z6088 u119 119),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3326,Z6860,Z3326,Z3326⟩⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z4322,(R (R (R Z7574 u21 21) u85 85) u119 119),(R (R Z720 u74 74) u110 110)⟩,⟨(R u32 Z1628 32),Z5262,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u49 Z2687 49),(R (R Z6302 u21 21) u85 85),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3505,(R (R Z7064 u75 75) u119 119),Z3505,Z3505⟩⟩,⟨⟨Z992,Z4534,(R (R Z7685 u21 21) u85 85),Z992⟩,⟨(R u102 Z1960 102),Z5529,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2973,(R Z6528 u89 89),Z2973,Z2973⟩,⟨Z3761,(R (R (R Z7215 u21 21) u74 74) u85 85),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z309,Z3998,(R (R Z7351 u75 75) u89 89),Z309⟩,⟨Z1309,Z4858,Z1309,Z1309⟩,⟨(R Z2238 u75 75),Z5857,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3175,(R (R Z6768 u75 75) u89 89),Z3175,Z3175⟩⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z4179,Z7477,(R (R Z612 u74 74) u75 75)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5116,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2434 112),Z6134,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3384,(R (R (R Z6920 u21 21) u75 75) u85 85),Z3384,Z3384⟩⟩,⟨⟨Z749,Z4366,(R Z7619 u119 119),Z749⟩,⟨(R u96 Z1652 96),Z5306,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u102 Z2763 102),Z6374,(R u102 Z2763 102),(R u102 Z2763 102)⟩,⟨Z3561,(R (R Z7111 u21 21) u85 85),Z3561,Z3561⟩⟩,⟨⟨Z1035,(R Z4579 u100 100),(R Z7721 u89 89),Z1035⟩,⟨Z2014,Z5578,Z2014,Z2014⟩,⟨(R (R Z3025 u51 51) u57 57),Z6612,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,⟨Z3813,(R (R Z7241 u74 74) u89 89),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3856,(R (R Z7288 u74 74) u119 119),Z158⟩,⟨(R Z1143 u85 85),Z4690,(R Z7787 u119 119),(R Z1143 u85 85)⟩,⟨(R u112 (R u102 Z2070 102) 112),Z5661,(R u112 (R u102 Z2070 102) 112),(R u112 (R u102 Z2070 102) 112)⟩,⟨Z3077,Z6670,Z3077,Z3077⟩⟩,⟨⟨(R Z352 u67 67),Z4054,(R (R Z7394 u75 75) u119 119),(R Z352 u67 67)⟩,⟨Z1375,Z4961,Z1375,Z1375⟩,⟨Z2310,(R (R Z5984 u21 21) u85 85),Z2310,Z2310⟩,⟨Z3234,(R (R Z6806 u21 21) u85 85),Z3234,Z3234⟩⟩,⟨⟨Z647,Z4238,(R (R Z7509 u21 21) u85 85),Z647⟩,⟨(R u96 Z1556 96),Z5183,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2483 112),(R Z6206 u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3436,(R (R Z6979 u21 21) u85 85),Z3436,Z3436⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4423,(R (R Z7657 u21 21) u85 85),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1828,Z5415,Z1828,Z1828⟩,⟨(R Z2812 u51 51),(R (R Z6462 u21 21) u85 85),(R Z2812 u51 51),(R Z2812 u51 51)⟩,⟨Z3651,Z7150,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3874,(R Z7317 u75 75),(R u1 Z201 1)⟩,⟨(R Z1199 u119 119),Z4719,(R Z7813 u119 119),(R Z1199 u119 119)⟩,⟨(R Z2135 u97 97),Z5745,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3105,Z6717,Z3105,Z3105⟩⟩,⟨⟨Z400,Z4111,(R (R (R Z7423 u21 21) u85 85) u89 89),Z400⟩,⟨(R u32 Z1420 32),Z5053,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2339,Z6042,Z2339,Z2339⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z6827 u21 21) u85 85),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z671,Z4294,Z7550,Z671⟩,⟨(R u32 Z1582 32),(R Z5225 u100 100),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z6250 u75 75) u89 89),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3465,(R Z7044 u74 74),Z3465,Z3465⟩⟩,⟨⟨Z936,Z4494,(R (R Z7673 u21 21) u85 85),Z936⟩,⟨(R u102 Z1899 102),Z5487,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2921 113),(R (R Z6488 u21 21) u85 85),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3701,(R (R Z7186 u74 74) u75 75),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u38 38),Z3973,(R (R (R Z7338 u21 21) u75 75) u85 85),(R (R Z272 u2 2) u38 38)⟩,⟨(R u96 Z1236 96),Z4767,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2211,Z5824,Z2211,Z2211⟩,⟨Z3141,(R Z6751 u74 74),Z3141,Z3141⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),(R Z4149 u100 100),Z7453,(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1458 96),Z5072,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2406 48),(R Z6102 u74 74),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3333,(R Z6870 u119 119),Z3333,Z3333⟩⟩,⟨⟨Z735,(R Z4330 u100 100),(R Z7579 u89 89),Z735⟩,⟨(R u32 Z1636 32),Z5266,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R Z2705 u21 21),Z6318,(R Z2705 u21 21),(R Z2705 u21 21)⟩,⟨Z3514,(R (R Z7083 u21 21) u85 85),Z3514,Z3514⟩⟩,⟨⟨Z1002,Z4546,(R Z7698 u89 89),Z1002⟩,⟨(R u102 (R u98 Z1969 98) 102),Z5541,(R u102 (R u98 Z1969 98) 102),(R u102 (R u98 Z1969 98) 102)⟩,⟨Z2985,Z6571,Z2985,Z2985⟩,⟨Z3765,(R (R (R (R Z7227 u21 21) u74 74) u85 85) u89 89),Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z316,(R Z4009 u100 100),(R Z7368 u75 75),Z316⟩,⟨Z1317,Z4900,Z1317,Z1317⟩,⟨Z2242,Z5863,Z2242,Z2242⟩,⟨Z3181,(R Z6777 u75 75),Z3181,Z3181⟩⟩,⟨⟨(R Z617 u74 74),Z4186,Z7486,(R Z617 u74 74)⟩,⟨(R (R Z1518 u85 85) u89 89),Z5132,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2453,Z6150,Z2453,Z2453⟩,⟨Z3394,Z6943,Z3394,Z3394⟩⟩,⟨⟨Z770,Z4378,Z7630,Z770⟩,⟨(R u96 Z1656 96),Z5323,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u102 Z2770 102),(R (R Z6404 u21 21) u85 85),(R u102 Z2770 102),(R u102 Z2770 102)⟩,⟨Z3594,(R (R Z7115 u21 21) u85 85),Z3594,Z3594⟩⟩,⟨⟨Z1039,Z4626,(R (R Z7729 u89 89) u119 119),Z1039⟩,⟨(R Z2024 u119 119),Z5582,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z3031,(R Z6616 u119 119),Z3031,Z3031⟩,⟨Z3823,(R Z7257 u74 74),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3860,(R Z7298 u75 75),(R (R Z162 u2 2) u3 3)⟩,⟨Z1147,Z4702,(R Z7792 u119 119),Z1147⟩,⟨(R (R Z2105 u9 9) u42 42),Z5702,(R (R Z2105 u9 9) u42 42),(R (R Z2105 u9 9) u42 42)⟩,⟨Z3082,Z6682,Z3082,Z3082⟩⟩,⟨⟨Z366,Z4070,(R (R Z7399 u21 21) u85 85),Z366⟩,⟨Z1385,Z4983,Z1385,Z1385⟩,⟨Z2315,Z6002,Z2315,Z2315⟩,⟨Z3250,Z6812,Z3250,Z3250⟩⟩,⟨⟨Z652,Z4250,(R Z7515 u89 89),Z652⟩,⟨(R u96 Z1560 96),Z5189,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u49 Z2500 49),(R Z6222 u74 74),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3446,Z7001,Z3446,Z3446⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4438,(R (R Z7661 u21 21) u85 85),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1843,Z5432,Z1843,Z1843⟩,⟨Z2856,(R (R Z6468 u21 21) u85 85),Z2856,Z2856⟩,⟨Z3658,(R Z7163 u119 119),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3879,(R Z7323 u75 75),(R u65 Z221 65)⟩,⟨(R u32 Z1206 32),Z4725,(R Z7838 u119 119),(R u32 Z1206 32)⟩,⟨(R u106 (R u98 Z2176 98) 106),Z5750,(R u106 (R u98 Z2176 98) 106),(R u106 (R u98 Z2176 98) 106)⟩,⟨Z3120,Z6725,Z3120,Z3120⟩⟩,⟨⟨Z405,Z4119,(R (R Z7428 u21 21) u85 85),Z405⟩,⟨(R u32 Z1430 32),Z5058,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2343 u110 110),(R (R Z6056 u21 21) u85 85),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3317,(R (R Z6835 u89 89) u119 119),Z3317,Z3317⟩⟩,⟨⟨Z679,Z4303,Z7558,Z679⟩,⟨(R u96 Z1602 96),Z5236,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R (R (R Z2675 u100 100) u114 114) u115 115),(R Z6272 u75 75),(R (R (R Z2675 u100 100) u114 114) u115 115),(R (R (R Z2675 u100 100) u114 114) u115 115)⟩,⟨Z3491,(R Z7050 u74 74),Z3491,Z3491⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4510,(R (R Z7677 u21 21) u85 85),(R (R Z962 u3 3) u51 51)⟩,⟨(R u102 Z1906 102),Z5505,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2933 113),(R Z6498 u89 89),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3716,(R Z7199 u74 74),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u102 Z288 102),Z3982,(R (R (R Z7342 u21 21) u75 75) u85 85),(R u102 Z288 102)⟩,⟨(R u96 Z1244 96),Z4779,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2218,Z5832,Z2218,Z2218⟩,⟨Z3152,(R Z6757 u74 74),Z3152,Z3152⟩⟩,⟨⟨Z565,Z4166,(R Z7457 u119 119),Z565⟩,⟨Z1478,Z5091,Z1478,Z1478⟩,⟨(R u48 Z2410 48),Z6115,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3341,(R (R Z6889 u21 21) u85 85),Z3341,Z3341⟩⟩,⟨⟨Z739,Z4346,(R Z7585 u89 89),Z739⟩,⟨(R u96 Z1644 96),(R Z5276 u100 100),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R Z2731 u85 85) u119 119),(R Z6336 u119 119),(R (R Z2731 u85 85) u119 119),(R (R Z2731 u85 85) u119 119)⟩,⟨Z3533,(R (R Z7095 u21 21) u85 85),Z3533,Z3533⟩⟩,⟨⟨Z1016,(R Z4557 u100 100),(R Z7703 u89 89),Z1016⟩,⟨Z1990,(R Z5549 u100 100),Z1990,Z1990⟩,⟨Z2999,Z6580,Z2999,Z2999⟩,⟨Z3773,(R (R (R Z7232 u21 21) u74 74) u85 85),Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z330,Z4019,(R Z7375 u75 75),Z330⟩,⟨(R (R Z1354 u74 74) u89 89),Z4909,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u48 Z2259 48),Z5867,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3191,Z6790,Z3191,Z3191⟩⟩,⟨⟨Z622,Z4195,(R Z7490 u89 89),Z622⟩,⟨(R u32 Z1522 32),Z5143,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2462 48),Z6159,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3412,Z6954,Z3412,Z3412⟩⟩,⟨⟨Z774,Z4391,(R (R (R Z7636 u21 21) u85 85) u89 89),Z774⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5368,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u102 Z2780 102),Z6424,(R u102 Z2780 102),(R u102 Z2780 102)⟩,⟨Z3614,(R Z7120 u89 89),Z3614,Z3614⟩⟩,⟨⟨Z1114,Z4634,Z7770,Z1114⟩,⟨(R Z2028 u119 119),Z5586,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z3041,Z6628,Z3041,Z3041⟩,⟨Z3828,(R Z7262 u74 74),Z3828,Z3828⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3842,(R (R Z7268 u74 74) u119 119),(R u1 Z14 1)⟩,⟨Z1133,Z4645,Z7776,Z1133⟩,⟨(R u48 Z2039 48),Z5629,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z3050 u115 115),(R Z6640 u119 119),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z341,Z4038,(R Z7381 u75 75),Z341⟩,⟨(R Z1359 u74 74),Z4924,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u112 Z2275 112),Z5943,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3208 u110 110),Z6797,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z633,Z4210,(R (R (R Z7501 u21 21) u85 85) u89 89),Z633⟩,⟨(R u32 Z1533 32),(R Z5152 u100 100),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2471 48),(R (R (R Z6185 u21 21) u74 74) u85 85),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3424,(R (R (R Z6971 u21 21) u85 85) u89 89),Z3424,Z3424⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4410,(R (R (R Z7641 u21 21) u85 85) u89 89),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1789 u3 3) u51 51),Z5393,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨Z2796,Z6448,Z2796,Z2796⟩,⟨Z3619,Z7139,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),Z3866,(R Z7305 u75 75),(R (R (R Z189 u66 66) u67 67) u100 100)⟩,⟨(R Z1172 u21 21),Z4710,(R Z7804 u119 119),(R Z1172 u21 21)⟩,⟨(R u106 Z2112 106),Z5730,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3093,(R Z6696 u119 119),Z3093,Z3093⟩⟩,⟨⟨Z382,Z4090,(R (R Z7411 u21 21) u85 85),Z382⟩,⟨(R (R Z1410 u75 75) u89 89),Z5008,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨Z2332,Z6020,Z2332,Z2332⟩,⟨(R Z3261 u119 119),(R (R Z6820 u21 21) u85 85),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z660,Z4266,Z7532,Z660⟩,⟨(R u32 Z1575 32),Z5209,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u113 Z2519 113),(R Z6232 u74 74),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3455,Z7009,Z3455,Z3455⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4462,(R (R Z7666 u21 21) u85 85),(R (R Z907 u2 2) u50 50)⟩,⟨Z1887,Z5439,Z1887,Z1887⟩,⟨Z2879,(R (R Z6476 u21 21) u85 85),Z2879,Z2879⟩,⟨Z3666,(R (R Z7174 u74 74) u75 75),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3884,(R Z7330 u75 75),(R u65 Z238 65)⟩,⟨(R u32 Z1216 32),Z4745,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2200,(R Z5767 u100 100),Z2200,Z2200⟩,⟨(R Z3130 u57 57),Z6739,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R (R (R Z481 u2 2) u9 9) u42 42),Z4131,(R (R Z7433 u21 21) u85 85),(R (R (R Z481 u2 2) u9 9) u42 42)⟩,⟨(R u96 Z1445 96),(R Z5063 u100 100),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2352 48),Z6074,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3323,Z6855,Z3323,Z3323⟩⟩,⟨⟨Z697,Z4315,(R (R Z7571 u21 21) u85 85),Z697⟩,⟨(R u96 Z1607 96),Z5253,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2681,(R Z6288 u75 75),Z2681,Z2681⟩,⟨Z3500,(R Z7059 u75 75),Z3500,Z3500⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4523,(R (R (R Z7682 u21 21) u85 85) u119 119),(R (R Z988 u67 67) u115 115)⟩,⟨(R u102 Z1954 102),Z5524,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z6518 u89 89) u119 119),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,⟨Z3758,(R Z7206 u74 74),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z302,Z3991,(R (R Z7348 u75 75) u89 89),Z302⟩,⟨(R (R Z1279 u9 9) u57 57),Z4814,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨Z2232,Z5853,Z2232,Z2232⟩,⟨Z3157,(R Z6765 u75 75),Z3157,Z3157⟩⟩,⟨⟨Z590,Z4174,Z7472,Z590⟩,⟨Z1502,Z5107,Z1502,Z1502⟩,⟨(R u112 Z2431 112),(R (R Z6124 u21 21) u85 85),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3359,(R (R Z6906 u74 74) u89 89),Z3359,Z3359⟩⟩,⟨⟨Z745,Z4358,Z7611,Z745⟩,⟨(R u96 Z1649 96),Z5303,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z2757 u38 38) u50 50),(R (R Z6356 u21 21) u85 85),(R (R Z2757 u38 38) u50 50),(R (R Z2757 u38 38) u50 50)⟩,⟨Z3555,(R (R (R Z7107 u21 21) u85 85) u89 89),Z3555,Z3555⟩⟩,⟨⟨Z1030,(R Z4574 u100 100),(R Z7716 u89 89),Z1030⟩,⟨Z2004,Z5574,Z2004,Z2004⟩,⟨(R (R Z3020 u51 51) u57 57),Z6602,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,⟨Z3799,(R (R (R Z7237 u21 21) u74 74) u85 85),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3852,(R Z7275 u74 74),(R u65 Z31 65)⟩,⟨Z1139,Z4678,(R Z7783 u119 119),Z1139⟩,⟨(R u112 (R u102 Z2058 102) 112),Z5646,(R u112 (R u102 Z2058 102) 112),(R u112 (R u102 Z2058 102) 112)⟩,⟨Z3067,Z6652,Z3067,Z3067⟩⟩,⟨⟨(R Z348 u67 67),Z4045,(R Z7391 u75 75),(R Z348 u67 67)⟩,⟨Z1370,Z4932,Z1370,Z1370⟩,⟨Z2295,Z5958,Z2295,Z2295⟩,⟨Z3226,(R Z6802 u119 119),Z3226,Z3226⟩⟩,⟨⟨(R Z640 u9 9),Z4223,(R (R Z7506 u21 21) u85 85),(R Z640 u9 9)⟩,⟨(R u96 Z1547 96),Z5178,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2476 112),(R (R Z6192 u74 74) u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3432,(R (R Z6976 u21 21) u85 85),Z3432,Z3432⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4418,(R (R Z7654 u21 21) u85 85),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R (R Z1815 u67 67) u97 97) u100 100) u115 115),Z5411,(R (R (R (R Z1815 u67 67) u97 97) u100 100) u115 115),(R (R (R (R Z1815 u67 67) u97 97) u100 100) u115 115)⟩,⟨Z2807,(R (R Z6458 u21 21) u85 85),Z2807,Z2807⟩,⟨Z3645,Z7145,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z194,Z3871,(R Z7311 u75 75),Z194⟩,⟨(R (R Z1196 u85 85) u119 119),Z4715,Z7810,(R (R Z1196 u85 85) u119 119)⟩,⟨(R u106 Z2119 106),Z5742,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z3101,Z6710,Z3101,Z3101⟩⟩,⟨⟨Z391,Z4103,Z7416,Z391⟩,⟨(R u32 Z1414 32),Z5046,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2336,Z6030,Z2336,Z2336⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z6824 u21 21) u85 85),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z668,Z4281,Z7539,Z668⟩,⟨(R u32 Z1579 32),Z5221,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2646,(R (R (R Z6246 u21 21) u75 75) u85 85),Z2646,Z2646⟩,⟨Z3462,Z7025,Z3462,Z3462⟩⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z4482,(R (R Z7670 u21 21) u85 85),(R (R Z932 u66 66) u114 114)⟩,⟨(R Z1894 u38 38),Z5459,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2890 u119 119),(R (R Z6482 u21 21) u85 85),(R Z2890 u119 119),(R Z2890 u119 119)⟩,⟨Z3688,(R (R Z7180 u74 74) u75 75),Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z255,Z3927,(R (R (R Z7335 u21 21) u75 75) u85 85),Z255⟩,⟨(R u96 Z1229 96),Z4754,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2208,(R Z5785 u100 100),Z2208,Z2208⟩,⟨Z3135,Z6747,Z3135,Z3135⟩⟩,⟨⟨Z519,Z4143,(R Z7441 u89 89),Z519⟩,⟨(R u96 Z1452 96),Z5069,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2403 48),Z6094,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3327,Z6861,Z3327,Z3327⟩⟩,⟨⟨(R Z721 u110 110),Z4326,(R (R Z7575 u21 21) u85 85),(R Z721 u110 110)⟩,⟨(R u32 Z1629 32),Z5263,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u49 Z2692 49),(R (R Z6304 u21 21) u85 85),(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3506,(R Z7066 u75 75),Z3506,Z3506⟩⟩,⟨⟨Z993,Z4535,(R (R Z7686 u21 21) u85 85),Z993⟩,⟨(R u102 (R u98 Z1962 98) 102),Z5530,(R u102 (R u98 Z1962 98) 102),(R u102 (R u98 Z1962 98) 102)⟩,⟨(R u106 Z2978 106),(R Z6532 u89 89),(R u106 Z2978 106),(R u106 Z2978 106)⟩,⟨Z3762,(R Z7220 u74 74),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z310,Z4002,(R (R Z7352 u75 75) u89 89),Z310⟩,⟨Z1312,(R Z4860 u100 100),Z1312,Z1312⟩,⟨(R Z2239 u75 75),Z5859,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3176,(R Z6770 u75 75),Z3176,Z3176⟩⟩,⟨⟨(R (R Z613 u74 74) u75 75),Z4182,Z7478,(R (R Z613 u74 74) u75 75)⟩,⟨(R Z1515 u89 89),Z5119,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2435 112),Z6138,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3385,(R Z6924 u75 75),Z3385,Z3385⟩⟩,⟨⟨Z764,Z4367,Z7621,Z764⟩,⟨(R u96 Z1653 96),Z5307,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2764,Z6390,Z2764,Z2764⟩,⟨Z3572,(R (R Z7112 u21 21) u85 85),Z3572,Z3572⟩⟩,⟨⟨Z1036,(R Z4582 u100 100),(R (R Z7723 u89 89) u119 119),Z1036⟩,⟨Z2016,Z5579,Z2016,Z2016⟩,⟨Z3026,(R Z6613 u119 119),Z3026,Z3026⟩,⟨Z3818,(R (R Z7242 u74 74) u89 89),Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3857,(R Z7294 u75 75),Z159⟩,⟨(R Z1144 u85 85),Z4693,Z7789,(R Z1144 u85 85)⟩,⟨(R u112 (R u102 Z2071 102) 112),(R Z5671 u100 100),(R u112 (R u102 Z2071 102) 112),(R u112 (R u102 Z2071 102) 112)⟩,⟨Z3078,Z6672,Z3078,Z3078⟩⟩,⟨⟨Z353,Z4058,(R Z7395 u75 75),Z353⟩,⟨Z1376,Z4965,Z1376,Z1376⟩,⟨Z2312,(R Z5988 u89 89),Z2312,Z2312⟩,⟨Z3235,(R Z6807 u89 89),Z3235,Z3235⟩⟩,⟨⟨Z648,Z4242,(R (R Z7510 u21 21) u85 85),Z648⟩,⟨(R u96 Z1557 96),Z5184,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2484 112),(R Z6208 u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3437,(R (R Z6980 u21 21) u85 85),Z3437,Z3437⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4426,(R (R Z7658 u21 21) u85 85),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1839 u34 34),Z5418,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R Z2813 u51 51),(R (R Z6464 u21 21) u85 85),(R Z2813 u51 51),(R Z2813 u51 51)⟩,⟨Z3653,Z7151,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3875,(R Z7318 u75 75),(R u1 Z205 1)⟩,⟨(R (R Z1200 u85 85) u119 119),Z4721,Z7816,(R (R Z1200 u85 85) u119 119)⟩,⟨(R u106 (R u98 Z2164 98) 106),Z5746,(R u106 (R u98 Z2164 98) 106),(R u106 (R u98 Z2164 98) 106)⟩,⟨Z3108,Z6718,Z3108,Z3108⟩⟩,⟨⟨Z401,Z4114,(R (R Z7425 u21 21) u85 85),Z401⟩,⟨(R u32 Z1424 32),Z5055,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2340,Z6052,Z2340,Z2340⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z6828 u21 21) u85 85),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z676,Z4298,Z7551,Z676⟩,⟨(R u96 Z1599 96),Z5227,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z6252 u75 75) u89 89),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3467,(R Z7045 u74 74),Z3467,Z3467⟩⟩,⟨⟨Z941,Z4498,(R (R (R Z7674 u21 21) u85 85) u119 119),Z941⟩,⟨(R u102 Z1900 102),Z5498,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2924 113),(R (R Z6490 u21 21) u85 85),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3703,(R (R (R Z7190 u21 21) u74 74) u85 85),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u102 Z277 102),Z3974,(R (R (R (R Z7339 u21 21) u75 75) u85 85) u119 119),(R u102 Z277 102)⟩,⟨(R u96 Z1238 96),Z4773,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2214,Z5826,Z2214,Z2214⟩,⟨Z3146,(R (R (R Z6752 u21 21) u74 74) u85 85),Z3146,Z3146⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),(R Z4150 u100 100),Z7454,(R (R Z534 u3 3) u9 9)⟩,⟨Z1463,Z5077,Z1463,Z1463⟩,⟨(R u48 Z2407 48),(R Z6106 u75 75),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3335,Z6871,Z3335,Z3335⟩⟩,⟨⟨Z736,Z4337,(R Z7581 u89 89),Z736⟩,⟨(R u32 Z1640 32),Z5267,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u113 Z2712 113),Z6320,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3515,(R Z7084 u89 89),Z3515,Z3515⟩⟩,⟨⟨Z1005,Z4547,(R Z7700 u89 89),Z1005⟩,⟨(R (R u102 Z1974 102) u110 110),(R Z5543 u100 100),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u106 Z2988 106),Z6572,(R u106 Z2988 106),(R u106 Z2988 106)⟩,⟨Z3767,(R (R (R Z7229 u21 21) u74 74) u85 85),Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z320,(R Z4010 u100 100),(R Z7369 u75 75),Z320⟩,⟨Z1327,Z4902,Z1327,Z1327⟩,⟨(R u48 Z2247 48),Z5864,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3182,(R (R Z6781 u21 21) u85 85),Z3182,Z3182⟩⟩,⟨⟨Z618,Z4187,Z7487,Z618⟩,⟨Z1519,Z5133,Z1519,Z1519⟩,⟨(R u48 Z2456 48),(R Z6154 u119 119),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3395,(R (R Z6947 u21 21) u85 85),Z3395,Z3395⟩⟩,⟨⟨(R Z771 u75 75),(R Z4382 u100 100),Z7632,(R Z771 u75 75)⟩,⟨(R u96 Z1657 96),(R Z5330 u100 100),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u102 Z2774 102),(R Z6408 u89 89),(R u102 Z2774 102),(R u102 Z2774 102)⟩,⟨Z3595,(R (R Z7116 u21 21) u85 85),Z3595,Z3595⟩⟩,⟨⟨Z1040,Z4630,(R Z7730 u89 89),Z1040⟩,⟨Z2025,Z5583,Z2025,Z2025⟩,⟨Z3032,Z6620,Z3032,Z3032⟩,⟨Z3824,(R Z7258 u74 74),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3861,(R Z7299 u75 75),(R (R Z164 u2 2) u3 3)⟩,⟨Z1148,Z4703,(R Z7793 u119 119),Z1148⟩,⟨(R (R (R Z2107 u9 9) u42 42) u57 57),Z5704,(R (R (R Z2107 u9 9) u42 42) u57 57),(R (R (R Z2107 u9 9) u42 42) u57 57)⟩,⟨Z3086,Z6684,Z3086,Z3086⟩⟩,⟨⟨Z377,Z4074,Z7403,Z377⟩,⟨Z1404,Z4985,Z1404,Z1404⟩,⟨Z2316,Z6004,Z2316,Z2316⟩,⟨Z3253,(R Z6814 u119 119),Z3253,Z3253⟩⟩,⟨⟨Z653,Z4251,(R Z7516 u89 89),Z653⟩,⟨(R u96 Z1561 96),Z5191,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u49 Z2501 49),(R Z6224 u74 74),(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3447,Z7002,Z3447,Z3447⟩⟩,⟨⟨Z883,Z4446,(R (R Z7662 u21 21) u85 85),Z883⟩,⟨(R Z1844 u34 34),(R Z5433 u100 100),(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨Z2861,(R (R Z6470 u21 21) u85 85),Z2861,Z2861⟩,⟨Z3660,Z7166,Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3880,(R Z7325 u75 75),(R u65 Z225 65)⟩,⟨(R u32 Z1209 32),Z4726,(R Z7845 u119 119),(R u32 Z1209 32)⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u110 110),Z5751,(R (R u106 (R Z2185 u74 74) 106) u110 110),(R (R u106 (R Z2185 u74 74) 106) u110 110)⟩,⟨Z3121,Z6726,Z3121,Z3121⟩⟩,⟨⟨(R u65 Z450 65),Z4122,(R (R Z7429 u21 21) u85 85),(R u65 Z450 65)⟩,⟨(R u32 Z1431 32),Z5059,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2344 u110 110),(R Z6060 u89 89),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3319,(R Z6836 u89 89),Z3319,Z3319⟩⟩,⟨⟨Z680,Z4306,(R Z7562 u119 119),Z680⟩,⟨(R u96 Z1603 96),Z5241,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z6274 u75 75),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3493,(R Z7053 u75 75),Z3493,Z3493⟩⟩,⟨⟨Z967,Z4511,(R (R (R Z7678 u21 21) u85 85) u119 119),Z967⟩,⟨(R u102 Z1907 102),Z5506,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u113 Z2936 113),(R Z6502 u89 89),(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z3719,(R Z7200 u74 74),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u102 Z289 102),Z3983,(R (R Z7344 u75 75) u89 89),(R u102 Z289 102)⟩,⟨(R u96 Z1245 96),Z4783,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2223,Z5833,Z2223,Z2223⟩,⟨Z3153,(R Z6758 u74 74),Z3153,Z3153⟩⟩,⟨⟨Z567,Z4167,Z7458,Z567⟩,⟨Z1482,Z5097,Z1482,Z1482⟩,⟨(R u48 Z2411 48),Z6118,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3351,(R Z6897 u119 119),Z3351,Z3351⟩⟩,⟨⟨Z740,Z4350,(R Z7586 u89 89),Z740⟩,⟨(R u96 Z1645 96),Z5286,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2734,Z6342,Z2734,Z2734⟩,⟨Z3536,(R Z7096 u89 89),Z3536,Z3536⟩⟩,⟨⟨Z1017,(R Z4558 u100 100),(R Z7706 u89 89),Z1017⟩,⟨Z1993,(R Z5550 u100 100),Z1993,Z1993⟩,⟨Z3005,Z6582,Z3005,Z3005⟩,⟨Z3774,(R (R (R Z7233 u21 21) u74 74) u85 85),Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z334,Z4026,(R Z7376 u75 75),Z334⟩,⟨(R Z1355 u89 89),Z4910,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u48 Z2260 48),Z5869,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3193,Z6791,Z3193,Z3193⟩⟩,⟨⟨Z626,Z4198,Z7494,Z626⟩,⟨(R u32 Z1523 32),Z5144,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2463 48),Z6162,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3417,Z6956,Z3417,Z3417⟩⟩,⟨⟨(R Z775 u75 75),Z4398,(R (R (R Z7637 u21 21) u85 85) u89 89),(R Z775 u75 75)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5371,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2782 u114 114),Z6428,(R Z2782 u114 114),(R Z2782 u114 114)⟩,⟨Z3615,(R Z7121 u89 89),Z3615,Z3615⟩⟩,⟨⟨Z1115,Z4637,Z7771,Z1115⟩,⟨(R Z2029 u119 119),Z5592,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z3044,Z6632,Z3044,Z3044⟩,⟨Z3829,(R Z7263 u74 74),Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z3847,(R Z7269 u74 74),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨Z1134,Z4646,(R Z7778 u119 119),Z1134⟩,⟨(R u48 Z2047 48),Z5642,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z3051 u115 115),Z6644,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z342,Z4039,(R (R Z7384 u75 75) u119 119),Z342⟩,⟨Z1360,Z4926,Z1360,Z1360⟩,⟨(R u112 (R u106 Z2280 106) 112),Z5951,(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,⟨(R Z3210 u110 110),Z6798,(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨Z634,Z4211,(R (R Z7503 u21 21) u85 85),Z634⟩,⟨(R u32 Z1534 32),(R Z5156 u100 100),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2473 112),(R (R (R Z6186 u21 21) u74 74) u85 85),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3427,(R (R Z6973 u21 21) u85 85),Z3427,Z3427⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4414,(R (R (R Z7642 u21 21) u85 85) u89 89),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5394,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨Z2797,(R (R (R Z6450 u21 21) u85 85) u89 89),Z2797,Z2797⟩,⟨Z3620,(R Z7141 u119 119),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),Z3868,(R Z7307 u75 75),(R (R (R Z190 u66 66) u67 67) u100 100)⟩,⟨Z1180,Z4711,Z7805,Z1180⟩,⟨(R u106 Z2113 106),Z5731,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3094,(R Z6698 u119 119),Z3094,Z3094⟩⟩,⟨⟨Z383,Z4091,(R Z7412 u89 89),Z383⟩,⟨(R Z1411 u75 75),Z5011,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2333,Z6022,Z2333,Z2333⟩,⟨(R Z3262 u119 119),(R (R Z6821 u21 21) u85 85),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z665,Z4270,Z7533,Z665⟩,⟨(R u32 Z1576 32),Z5211,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115),(R Z6236 u75 75),(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115),(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115)⟩,⟨Z3456,Z7011,Z3456,Z3456⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4466,(R (R Z7667 u21 21) u85 85),(R (R Z908 u2 2) u50 50)⟩,⟨Z1891,Z5440,Z1891,Z1891⟩,⟨Z2885,(R (R (R Z6477 u21 21) u85 85) u119 119),Z2885,Z2885⟩,⟨Z3668,(R (R Z7175 u74 74) u75 75),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3885,(R Z7331 u75 75),(R Z244 u85 85)⟩,⟨(R u32 Z1218 32),Z4746,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2203,(R Z5781 u100 100),Z2203,Z2203⟩,⟨Z3132,Z6740,Z3132,Z3132⟩⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u42 42),Z4134,(R Z7435 u89 89),(R (R (R Z483 u2 2) u9 9) u42 42)⟩,⟨(R u96 Z1446 96),Z5065,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2364 48),Z6076,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3324,Z6857,Z3324,Z3324⟩⟩,⟨⟨Z705,Z4318,(R (R Z7572 u21 21) u85 85),Z705⟩,⟨(R u96 Z1608 96),(R Z5258 u100 100),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u49 Z2682 49),(R Z6290 u75 75),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3501,(R Z7060 u75 75),Z3501,Z3501⟩⟩,⟨⟨Z989,Z4530,(R (R (R Z7683 u21 21) u85 85) u119 119),Z989⟩,⟨(R u102 (R u98 Z1956 98) 102),Z5526,(R u102 (R u98 Z1956 98) 102),(R u102 (R u98 Z1956 98) 102)⟩,⟨(R (R (R Z2970 u42 42) u50 50) u57 57),(R Z6522 u89 89),(R (R (R Z2970 u42 42) u50 50) u57 57),(R (R (R Z2970 u42 42) u50 50) u57 57)⟩,⟨Z3759,(R Z7208 u74 74),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z304,Z3994,(R (R (R Z7349 u75 75) u89 89) u119 119),Z304⟩,⟨(R (R Z1280 u9 9) u57 57),(R Z4816 u100 100),(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨Z2236,Z5855,Z2236,Z2236⟩,⟨Z3158,(R Z6766 u75 75),Z3158,Z3158⟩⟩,⟨⟨Z591,Z4175,Z7473,Z591⟩,⟨Z1508,Z5110,Z1508,Z1508⟩,⟨(R u112 Z2432 112),(R Z6126 u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3375,(R Z6909 u74 74),Z3375,Z3375⟩⟩,⟨⟨Z747,Z4362,Z7616,Z747⟩,⟨(R u96 Z1650 96),Z5304,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R (R Z2759 u38 38) u50 50),(R Z6358 u89 89),(R (R Z2759 u38 38) u50 50),(R (R Z2759 u38 38) u50 50)⟩,⟨Z3559,(R (R Z7109 u21 21) u85 85),Z3559,Z3559⟩⟩,⟨⟨Z1031,(R Z4575 u100 100),(R (R Z7719 u89 89) u119 119),Z1031⟩,⟨Z2007,Z5576,Z2007,Z2007⟩,⟨(R (R Z3021 u51 51) u57 57),Z6604,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,⟨Z3806,(R (R Z7239 u74 74) u89 89),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97),Z3854,(R Z7280 u74 74),(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97)⟩,⟨Z1140,Z4682,Z7785,Z1140⟩,⟨(R u112 Z2064 112),Z5649,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3068,Z6664,Z3068,Z3068⟩⟩,⟨⟨(R Z349 u67 67),Z4046,(R (R Z7392 u75 75) u119 119),(R Z349 u67 67)⟩,⟨Z1371,Z4936,Z1371,Z1371⟩,⟨Z2306,(R Z5966 u75 75),Z2306,Z2306⟩,⟨Z3228,Z6803,Z3228,Z3228⟩⟩,⟨⟨(R Z643 u9 9),Z4230,(R (R Z7507 u21 21) u85 85),(R Z643 u9 9)⟩,⟨(R u96 Z1548 96),Z5181,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2481 112),(R Z6198 u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3433,(R (R Z6977 u21 21) u85 85),Z3433,Z3433⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4419,(R (R Z7655 u21 21) u85 85),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z5413,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R Z2809 u51 51),(R (R Z6460 u21 21) u85 85),(R Z2809 u51 51),(R Z2809 u51 51)⟩,⟨Z3647,Z7146,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3872,(R Z7313 u75 75),(R u1 Z195 1)⟩,⟨(R (R Z1197 u85 85) u119 119),Z4717,Z7811,(R (R Z1197 u85 85) u119 119)⟩,⟨Z2122,Z5743,Z2122,Z2122⟩,⟨Z3103,Z6712,Z3103,Z3103⟩⟩,⟨⟨Z392,Z4106,Z7421,Z392⟩,⟨(R u32 Z1418 32),Z5051,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2337,Z6032,Z2337,Z2337⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R (R Z6825 u21 21) u85 85) u119 119),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z669,Z4282,Z7545,Z669⟩,⟨(R u32 Z1580 32),Z5223,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2647,(R (R (R Z6247 u21 21) u75 75) u85 85),Z2647,Z2647⟩,⟨Z3463,(R Z7033 u119 119),Z3463,Z3463⟩⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z4483,(R (R Z7671 u21 21) u85 85),(R (R Z933 u66 66) u114 114)⟩,⟨(R Z1896 u38 38),Z5463,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2891 u119 119),(R (R Z6484 u21 21) u85 85),(R Z2891 u119 119),(R Z2891 u119 119)⟩,⟨Z3697,(R (R Z7183 u74 74) u75 75),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z261,Z3931,(R (R (R Z7336 u21 21) u75 75) u85 85),Z261⟩,⟨(R u96 Z1232 96),Z4757,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2209,(R Z5788 u100 100),Z2209,Z2209⟩,⟨Z3137,(R Z6749 u74 74),Z3137,Z3137⟩⟩,⟨⟨Z522,Z4146,(R Z7442 u89 89),Z522⟩,⟨(R u96 Z1456 96),Z5070,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2404 48),Z6096,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3328,Z6862,Z3328,Z3328⟩⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z4327,(R (R Z7576 u21 21) u85 85),(R (R Z723 u74 74) u110 110)⟩,⟨(R u32 Z1632 32),Z5264,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u49 Z2693 49),Z6314,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3510,(R (R Z7070 u21 21) u85 85),Z3510,Z3510⟩⟩,⟨⟨Z995,Z4538,(R (R Z7687 u21 21) u85 85),Z995⟩,⟨(R u102 (R u98 Z1963 98) 102),Z5537,(R u102 (R u98 Z1963 98) 102),(R u102 (R u98 Z1963 98) 102)⟩,⟨Z2979,Z6569,Z2979,Z2979⟩,⟨Z3763,(R Z7221 u74 74),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z314,Z4006,(R Z7362 u75 75),Z314⟩,⟨Z1315,(R Z4863 u100 100),Z1315,Z1315⟩,⟨(R Z2240 u75 75),Z5861,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3179,(R Z6773 u75 75),Z3179,Z3179⟩⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z4183,Z7480,(R (R Z614 u74 74) u75 75)⟩,⟨(R Z1516 u85 85),Z5122,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2436 112),Z6142,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3392,(R (R Z6934 u21 21) u85 85),Z3392,Z3392⟩⟩,⟨⟨Z765,Z4370,(R Z7627 u119 119),Z765⟩,⟨(R u96 Z1654 96),Z5309,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u102 Z2768 102),Z6394,(R u102 Z2768 102),(R u102 Z2768 102)⟩,⟨Z3589,(R (R Z7113 u21 21) u85 85),Z3589,Z3589⟩⟩,⟨⟨Z1037,(R Z4583 u100 100),(R Z7724 u89 89),Z1037⟩,⟨Z2018,Z5580,Z2018,Z2018⟩,⟨Z3028,(R Z6614 u119 119),Z3028,Z3028⟩,⟨Z3820,(R (R Z7243 u74 74) u89 89),Z3820,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3858,(R (R (R Z7295 u21 21) u75 75) u85 85),Z160⟩,⟨(R Z1145 u85 85),Z4694,Z7790,(R Z1145 u85 85)⟩,⟨(R u112 Z2076 112),Z5681,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3080,(R Z6676 u119 119),Z3080,Z3080⟩⟩,⟨⟨Z354,Z4062,(R Z7396 u75 75),Z354⟩,⟨Z1377,Z4971,Z1377,Z1377⟩,⟨Z2313,Z5998,Z2313,Z2313⟩,⟨Z3236,Z6809,Z3236,Z3236⟩⟩,⟨⟨Z650,Z4246,(R (R Z7511 u21 21) u85 85),Z650⟩,⟨(R u96 Z1558 96),Z5185,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2485 112),(R Z6214 u74 74),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3439,(R (R Z6981 u21 21) u85 85),Z3439,Z3439⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4427,(R (R Z7659 u21 21) u85 85),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1840 u34 34),Z5430,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨Z2840,(R (R Z6465 u21 21) u85 85),Z2840,Z2840⟩,⟨Z3654,(R Z7154 u119 119),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3877,(R (R (R Z7320 u21 21) u75 75) u85 85),(R u1 Z207 1)⟩,⟨Z1201,Z4722,Z7817,Z1201⟩,⟨(R u106 Z2165 106),Z5748,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z3109,(R (R Z6719 u21 21) u85 85),Z3109,Z3109⟩⟩,⟨⟨Z403,Z4115,(R (R Z7426 u21 21) u85 85),Z403⟩,⟨(R u32 Z1425 32),Z5056,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2341,(R (R Z6053 u21 21) u85 85),Z2341,Z2341⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z6831 u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z677,Z4299,(R Z7553 u119 119),Z677⟩,⟨(R u96 Z1600 96),Z5230,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6268 u75 75),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3488,(R Z7046 u74 74),Z3488,Z3488⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4502,(R (R Z7675 u21 21) u85 85),(R (R Z959 u3 3) u51 51)⟩,⟨(R u102 Z1901 102),Z5501,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2927 113),(R (R Z6491 u21 21) u85 85),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3704,(R Z7195 u74 74),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u102 Z283 102),Z3975,(R (R (R Z7340 u21 21) u75 75) u85 85),(R u102 Z283 102)⟩,⟨(R u96 Z1241 96),(R Z4774 u100 100),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2215,Z5827,Z2215,Z2215⟩,⟨Z3147,(R (R Z6753 u74 74) u89 89),Z3147,Z3147⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4157,Z7455,(R (R Z536 u3 3) u9 9)⟩,⟨Z1466,Z5083,Z1466,Z1466⟩,⟨(R u48 Z2408 48),Z6110,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3337,Z6872,Z3337,Z3337⟩⟩,⟨⟨Z737,Z4338,(R Z7582 u89 89),Z737⟩,⟨(R u32 Z1642 32),(R Z5269 u100 100),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u113 Z2713 113),Z6324,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3528,Z7089,Z3528,Z3528⟩⟩,⟨⟨Z1014,Z4550,(R (R Z7701 u89 89) u119 119),Z1014⟩,⟨Z1977,(R Z5547 u100 100),Z1977,Z1977⟩,⟨(R u106 Z2991 106),Z6574,(R u106 Z2991 106),(R u106 Z2991 106)⟩,⟨Z3769,(R (R (R Z7230 u21 21) u74 74) u85 85),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R Z323 u3 3),(R Z4011 u100 100),(R Z7372 u75 75),(R Z323 u3 3)⟩,⟨Z1348,Z4903,Z1348,Z1348⟩,⟨(R u48 Z2248 48),Z5865,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3184,(R Z6782 u89 89),Z3184,Z3184⟩⟩,⟨⟨Z620,Z4190,Z7488,Z620⟩,⟨(R u32 Z1520 32),(R Z5138 u100 100),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2458 48),(R Z6156 u119 119),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3397,(R Z6948 u89 89),Z3397,Z3397⟩⟩,⟨⟨(R Z772 u75 75),Z4389,(R (R (R Z7634 u21 21) u85 85) u89 89),(R Z772 u75 75)⟩,⟨(R u96 Z1658 96),Z5336,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2775,Z6414,Z2775,Z2775⟩,⟨Z3596,(R (R Z7117 u21 21) u85 85),Z3596,Z3596⟩⟩,⟨⟨Z1041,Z4631,(R Z7732 u89 89),Z1041⟩,⟨(R Z2026 u119 119),Z5584,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z3035,Z6622,Z3035,Z3035⟩,⟨Z3826,(R Z7259 u74 74),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3862,(R Z7302 u75 75),(R (R Z165 u2 2) u3 3)⟩,⟨Z1155,Z4706,Z7798,Z1155⟩,⟨(R (R (R Z2108 u9 9) u42 42) u57 57),Z5706,(R (R (R Z2108 u9 9) u42 42) u57 57),(R (R (R Z2108 u9 9) u42 42) u57 57)⟩,⟨Z3087,Z6686,Z3087,Z3087⟩⟩,⟨⟨Z378,Z4078,Z7404,Z378⟩,⟨(R (R Z1407 u75 75) u89 89),Z4994,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨Z2318,Z6008,Z2318,Z2318⟩,⟨Z3256,Z6815,Z3256,Z3256⟩⟩,⟨⟨Z654,Z4254,(R Z7517 u89 89),Z654⟩,⟨Z1572,Z5192,Z1572,Z1572⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R Z6226 u74 74),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,⟨Z3451,(R Z7005 u119 119),Z3451,Z3451⟩⟩,⟨⟨Z894,Z4450,(R (R (R Z7663 u21 21) u85 85) u119 119),Z894⟩,⟨Z1871,Z5435,Z1871,Z1871⟩,⟨Z2864,(R (R Z6472 u21 21) u85 85),Z2864,Z2864⟩,⟨Z3661,(R Z7167 u119 119),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3881,(R Z7326 u75 75),(R u65 Z227 65)⟩,⟨(R u32 Z1210 32),Z4727,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2189,Z5752,Z2189,Z2189⟩,⟨Z3125,(R Z6732 u75 75),Z3125,Z3125⟩⟩,⟨⟨(R (R (R Z455 u74 74) u75 75) u89 89),Z4123,(R (R (R Z7430 u21 21) u85 85) u119 119),(R (R (R Z455 u74 74) u75 75) u89 89)⟩,⟨(R u32 Z1432 32),Z5060,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2345 u110 110),Z6066,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3320,(R Z6837 u89 89),Z3320,Z3320⟩⟩,⟨⟨Z692,Z4309,(R (R (R Z7567 u21 21) u85 85) u89 89),Z692⟩,⟨(R u96 Z1604 96),Z5242,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R (R (R Z2677 u100 100) u114 114) u115 115),(R (R Z6278 u75 75) u119 119),(R (R (R Z2677 u100 100) u114 114) u115 115),(R (R (R Z2677 u100 100) u114 114) u115 115)⟩,⟨Z3495,(R Z7055 u75 75),Z3495,Z3495⟩⟩,⟨⟨(R Z984 u115 115),(R Z4514 u100 100),(R (R Z7679 u21 21) u85 85),(R Z984 u115 115)⟩,⟨(R Z1923 u97 97),Z5507,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2946,(R Z6504 u89 89),Z2946,Z2946⟩,⟨Z3733,(R Z7201 u74 74),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u102 Z293 102),Z3985,(R (R Z7345 u75 75) u89 89),(R u102 Z293 102)⟩,⟨(R u96 Z1247 96),Z4795,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2226,Z5834,Z2226,Z2226⟩,⟨Z3154,(R Z6761 u74 74),Z3154,Z3154⟩⟩,⟨⟨Z568,Z4170,Z7459,Z568⟩,⟨Z1485,Z5100,Z1485,Z1485⟩,⟨(R u112 Z2428 112),Z6120,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3352,(R Z6903 u74 74),Z3352,Z3352⟩⟩,⟨⟨Z741,Z4351,Z7598,Z741⟩,⟨(R u96 Z1646 96),Z5288,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2736,Z6348,Z2736,Z2736⟩,⟨Z3540,Z7099,Z3540,Z3540⟩⟩,⟨⟨Z1018,(R Z4566 u100 100),(R Z7707 u89 89),Z1018⟩,⟨Z1996,Z5562,Z1996,Z1996⟩,⟨Z3006,(R Z6585 u119 119),Z3006,Z3006⟩,⟨Z3793,(R (R (R (R Z7234 u21 21) u74 74) u85 85) u119 119),Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z335,Z4030,(R Z7378 u75 75),Z335⟩,⟨(R (R Z1356 u74 74) u89 89),Z4916,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u48 Z2261 48),Z5870,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3205 u110 110),Z6793,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z627,Z4199,(R Z7497 u119 119),Z627⟩,⟨(R u32 Z1530 32),Z5145,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2466 48),Z6168,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3418,(R (R Z6959 u21 21) u85 85),Z3418,Z3418⟩⟩,⟨⟨Z777,Z4402,(R (R (R Z7638 u21 21) u85 85) u89 89),Z777⟩,⟨Z1765,Z5372,Z1765,Z1765⟩,⟨Z2789,(R Z6434 u119 119),Z2789,Z2789⟩,⟨Z3616,(R (R Z7124 u89 89) u119 119),Z3616,Z3616⟩⟩,⟨⟨(R Z1116 u21 21),Z4638,Z7773,(R Z1116 u21 21)⟩,⟨Z2030,Z5603,Z2030,Z2030⟩,⟨(R Z3046 u115 115),Z6634,(R Z3046 u115 115),(R Z3046 u115 115)⟩,⟨Z3830,(R Z7264 u74 74),Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3848,(R Z7271 u74 74),(R u65 Z28 65)⟩,⟨Z1137,Z4647,Z7781,Z1137⟩,⟨(R u48 Z2048 48),Z5644,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3052,Z6646,Z3052,Z3052⟩⟩,⟨⟨Z346,Z4042,(R Z7386 u75 75),Z346⟩,⟨Z1362,Z4929,Z1362,Z1362⟩,⟨(R u112 (R u106 Z2281 106) 112),Z5955,(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,⟨Z3211,Z6799,Z3211,Z3211⟩⟩,⟨⟨Z638,(R Z4214 u100 100),(R (R Z7504 u21 21) u85 85),Z638⟩,⟨(R u32 Z1535 32),Z5167,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2474 112),(R (R (R Z6188 u21 21) u74 74) u85 85),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3428,(R (R Z6974 u21 21) u85 85),Z3428,Z3428⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4415,(R (R Z7652 u21 21) u85 85),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1812 u97 97) u100 100) u115 115),Z5407,(R (R (R Z1812 u97 97) u100 100) u115 115),(R (R (R Z1812 u97 97) u100 100) u115 115)⟩,⟨Z2802,(R (R (R Z6452 u21 21) u85 85) u89 89),Z2802,Z2802⟩,⟨Z3642,Z7143,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),Z3869,(R (R (R Z7308 u21 21) u75 75) u85 85),(R (R (R Z191 u66 66) u67 67) u100 100)⟩,⟨Z1191,Z4713,Z7807,Z1191⟩,⟨(R u106 Z2115 106),Z5738,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3099,(R Z6700 u119 119),Z3099,Z3099⟩⟩,⟨⟨Z385,Z4098,Z7414,Z385⟩,⟨(R (R Z1412 u75 75) u89 89),(R Z5019 u100 100),(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨Z2334,Z6026,Z2334,Z2334⟩,⟨Z3264,(R (R Z6822 u21 21) u85 85),Z3264,Z3264⟩⟩,⟨⟨Z666,(R Z4274 u100 100),Z7536,Z666⟩,⟨(R u32 Z1577 32),Z5216,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2628,(R Z6244 u75 75),Z2628,Z2628⟩,⟨Z3458,(R Z7012 u119 119),Z3458,Z3458⟩⟩,⟨⟨Z920,Z4470,(R (R Z7668 u21 21) u85 85),Z920⟩,⟨(R Z1892 u38 38),Z5442,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2887 u119 119),(R (R (R Z6478 u21 21) u85 85) u119 119),(R Z2887 u119 119),(R Z2887 u119 119)⟩,⟨Z3670,(R (R (R (R Z7176 u21 21) u74 74) u75 75) u85 85),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z247,Z3886,(R (R (R (R Z7332 u21 21) u75 75) u85 85) u89 89),Z247⟩,⟨(R u32 Z1219 32),Z4750,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2204,(R Z5782 u100 100),Z2204,Z2204⟩,⟨Z3133,Z6742,Z3133,Z3133⟩⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u42 42),Z4138,(R Z7437 u89 89),(R (R (R Z484 u2 2) u9 9) u42 42)⟩,⟨(R u96 Z1450 96),Z5067,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2401,Z6082,Z2401,Z2401⟩,⟨Z3325,Z6858,Z3325,Z3325⟩⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z4319,(R (R Z7573 u21 21) u85 85),(R (R Z719 u74 74) u110 110)⟩,⟨Z1624,Z5260,Z1624,Z1624⟩,⟨(R u49 Z2686 49),(R Z6292 u75 75),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3503,(R Z7061 u75 75),Z3503,Z3503⟩⟩,⟨⟨Z990,Z4531,(R (R (R Z7684 u21 21) u85 85) u119 119),Z990⟩,⟨(R u102 (R u98 Z1957 98) 102),Z5528,(R u102 (R u98 Z1957 98) 102),(R u102 (R u98 Z1957 98) 102)⟩,⟨(R (R (R Z2971 u42 42) u50 50) u57 57),(R Z6524 u89 89),(R (R (R Z2971 u42 42) u50 50) u57 57),(R (R (R Z2971 u42 42) u50 50) u57 57)⟩,⟨Z3760,(R Z7210 u74 74),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z308,Z3995,(R (R Z7350 u75 75) u89 89),Z308⟩,⟨Z1307,Z4854,Z1307,Z1307⟩,⟨(R Z2237 u75 75),Z5856,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3163,(R (R (R Z6767 u21 21) u75 75) u85 85),Z3163,Z3163⟩⟩,⟨⟨Z611,Z4178,Z7476,Z611⟩,⟨(R (R Z1513 u85 85) u89 89),Z5114,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 Z2433 112),(R Z6127 u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3378,(R Z6914 u74 74),Z3378,Z3378⟩⟩,⟨⟨Z748,Z4363,Z7617,Z748⟩,⟨(R u96 Z1651 96),Z5305,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2762,(R Z6360 u89 89),Z2762,Z2762⟩,⟨Z3560,(R (R Z7110 u21 21) u85 85),Z3560,Z3560⟩⟩,⟨⟨Z1034,(R Z4578 u100 100),(R Z7720 u89 89),Z1034⟩,⟨Z2010,Z5577,Z2010,Z2010⟩,⟨(R (R Z3023 u51 51) u57 57),Z6608,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,⟨Z3810,(R (R Z7240 u74 74) u89 89),Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3855,(R Z7284 u74 74),Z141⟩,⟨(R Z1142 u85 85),Z4686,Z7786,(R Z1142 u85 85)⟩,⟨(R u112 Z2065 112),Z5658,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3075,Z6668,Z3075,Z3075⟩⟩,⟨⟨(R Z351 u67 67),Z4050,(R (R Z7393 u75 75) u119 119),(R Z351 u67 67)⟩,⟨Z1374,Z4953,Z1374,Z1374⟩,⟨Z2308,(R (R Z5982 u21 21) u85 85),Z2308,Z2308⟩,⟨Z3233,Z6804,Z3233,Z3233⟩⟩,⟨⟨Z645,Z4234,(R (R (R Z7508 u21 21) u85 85) u119 119),Z645⟩,⟨(R u96 Z1549 96),Z5182,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2482 112),(R Z6202 u74 74),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3434,(R (R (R Z6978 u21 21) u85 85) u119 119),Z3434,Z3434⟩⟩,⟨⟨Z830,Z4422,(R (R (R Z7656 u21 21) u85 85) u119 119),Z830⟩,⟨Z1826,Z5414,Z1826,Z1826⟩,⟨(R Z2810 u51 51),(R (R Z6461 u21 21) u85 85),(R Z2810 u51 51),(R Z2810 u51 51)⟩,⟨Z3649,Z7149,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3873,(R Z7314 u75 75),(R u1 Z199 1)⟩,⟨(R (R Z1198 u85 85) u119 119),Z4718,(R Z7812 u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z2128,Z5744,Z2128,Z2128⟩,⟨Z3104,(R Z6714 u74 74),Z3104,Z3104⟩⟩,⟨⟨Z398,Z4110,Z7422,Z398⟩,⟨(R u32 Z1419 32),Z5052,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2338,(R Z6035 u74 74),Z2338,Z2338⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z6826 u21 21) u85 85),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z670,Z4290,Z7549,Z670⟩,⟨(R u32 Z1581 32),Z5224,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2648,(R (R (R Z6248 u21 21) u75 75) u85 85),Z2648,Z2648⟩,⟨Z3464,(R (R (R Z7041 u21 21) u74 74) u85 85),Z3464,Z3464⟩⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z4490,(R (R Z7672 u21 21) u85 85),(R (R Z934 u66 66) u114 114)⟩,⟨Z1897,(R Z5472 u100 100),Z1897,Z1897⟩,⟨Z2892,(R (R Z6486 u21 21) u85 85),Z2892,Z2892⟩,⟨Z3699,(R (R (R Z7184 u74 74) u75 75) u119 119),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u38 38),Z3951,(R (R (R Z7337 u21 21) u75 75) u85 85),(R (R Z270 u2 2) u38 38)⟩,⟨(R u96 Z1235 96),Z4763,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2210,Z5823,Z2210,Z2210⟩,⟨Z3139,(R Z6750 u74 74),Z3139,Z3139⟩⟩,⟨⟨Z531,Z4147,(R Z7443 u89 89),Z531⟩,⟨(R u96 Z1457 96),Z5071,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2405 48),Z6098,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3331,Z6863,Z3331,Z3331⟩⟩,⟨⟨Z724,(R Z4329 u100 100),(R (R Z7577 u21 21) u85 85),Z724⟩,⟨(R u32 Z1633 32),Z5265,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u49 Z2698 49),Z6315,(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3512,Z7082,Z3512,Z3512⟩⟩,⟨⟨Z999,Z4543,(R Z7697 u89 89),Z999⟩,⟨(R u102 Z1966 102),Z5540,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u106 Z2984 106),Z6570,(R u106 Z2984 106),(R u106 Z2984 106)⟩,⟨Z3764,(R Z7225 u74 74),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z315,Z4007,(R Z7364 u75 75),Z315⟩,⟨Z1316,(R Z4867 u100 100),Z1316,Z1316⟩,⟨(R Z2241 u75 75),Z5862,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3180,(R Z6776 u75 75),Z3180,Z3180⟩⟩,⟨⟨(R Z616 u75 75),Z4185,(R Z7485 u119 119),(R Z616 u75 75)⟩,⟨(R (R Z1517 u85 85) u89 89),Z5127,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u112 Z2437 112),Z6146,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3393,(R Z6935 u89 89),Z3393,Z3393⟩⟩,⟨⟨Z766,Z4374,(R Z7628 u119 119),Z766⟩,⟨(R u96 Z1655 96),Z5314,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2769,(R (R Z6402 u21 21) u85 85),Z2769,Z2769⟩,⟨Z3591,(R (R (R Z7114 u21 21) u85 85) u119 119),Z3591,Z3591⟩⟩,⟨⟨Z1038,(R Z4586 u100 100),(R (R Z7728 u89 89) u119 119),Z1038⟩,⟨Z2021,Z5581,Z2021,Z2021⟩,⟨Z3029,(R Z6615 u119 119),Z3029,Z3029⟩,⟨Z3821,(R (R Z7246 u74 74) u89 89),Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3859,(R (R Z7296 u75 75) u89 89),Z161⟩,⟨(R Z1146 u85 85),Z4695,(R Z7791 u119 119),(R Z1146 u85 85)⟩,⟨Z2083,Z5700,Z2083,Z2083⟩,⟨Z3081,Z6680,Z3081,Z3081⟩⟩,⟨⟨Z356,Z4066,(R Z7397 u75 75),Z356⟩,⟨Z1380,Z4979,Z1380,Z1380⟩,⟨Z2314,Z6000,Z2314,Z2314⟩,⟨Z3249,Z6810,Z3249,Z3249⟩⟩,⟨⟨Z651,Z4247,(R Z7513 u89 89),Z651⟩,⟨(R u96 Z1559 96),Z5186,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 (R Z2487 u110 110) 112),(R (R Z6220 u74 74) u119 119),(R u112 (R Z2487 u110 110) 112),(R u112 (R Z2487 u110 110) 112)⟩,⟨Z3445,(R Z6989 u89 89),Z3445,Z3445⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4430 u100 100),(R (R Z7660 u21 21) u85 85),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1842 u34 34),Z5431,(R Z1842 u34 34),(R Z1842 u34 34)⟩,⟨Z2841,(R (R Z6466 u21 21) u85 85),Z2841,Z2841⟩,⟨Z3656,(R Z7159 u119 119),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3878,(R (R Z7321 u75 75) u89 89),(R u1 Z212 1)⟩,⟨(R u32 Z1203 32),Z4723,(R Z7828 u119 119),(R u32 Z1203 32)⟩,⟨(R u106 (R u98 Z2170 98) 106),Z5749,(R u106 (R u98 Z2170 98) 106),(R u106 (R u98 Z2170 98) 106)⟩,⟨Z3115,(R Z6720 u89 89),Z3115,Z3115⟩⟩,⟨⟨Z404,Z4118,(R (R Z7427 u21 21) u85 85),Z404⟩,⟨(R u32 Z1426 32),Z5057,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2342 u110 110),(R (R Z6054 u21 21) u85 85),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z6833 u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z678,Z4302,Z7555,Z678⟩,⟨(R u96 Z1601 96),Z5235,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2672,(R Z6270 u75 75),Z2672,Z2672⟩,⟨Z3489,(R (R Z7049 u74 74) u119 119),Z3489,Z3489⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4506,(R (R Z7676 u21 21) u85 85),(R (R Z960 u3 3) u51 51)⟩,⟨(R u102 Z1905 102),Z5502,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2930 113),(R (R Z6492 u21 21) u85 85),(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3706,(R (R Z7198 u74 74) u119 119),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z287,Z3978,(R (R (R Z7341 u21 21) u75 75) u85 85),Z287⟩,⟨(R u96 Z1242 96),Z4778,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2217,Z5831,Z2217,Z2217⟩,⟨Z3151,(R Z6756 u74 74),Z3151,Z3151⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4158,Z7456,(R (R Z538 u3 3) u9 9)⟩,⟨Z1472,Z5089,Z1472,Z1472⟩,⟨(R u48 Z2409 48),Z6112,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3339,(R Z6879 u119 119),Z3339,Z3339⟩⟩,⟨⟨Z738,Z4339,(R (R Z7584 u89 89) u119 119),Z738⟩,⟨(R u96 Z1643 96),(R Z5272 u100 100),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2724 113),Z6330,(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3531,(R Z7091 u119 119),Z3531,Z3531⟩⟩,⟨⟨Z1015,Z4551,(R Z7702 u89 89),Z1015⟩,⟨Z1989,(R Z5548 u100 100),Z1989,Z1989⟩,⟨(R Z2994 u114 114),Z6576,(R Z2994 u114 114),(R Z2994 u114 114)⟩,⟨Z3771,(R (R (R Z7231 u21 21) u74 74) u85 85),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R Z326 u3 3),Z4018,(R Z7374 u75 75),(R Z326 u3 3)⟩,⟨Z1351,Z4904,Z1351,Z1351⟩,⟨(R u48 Z2249 48),Z5866,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3189,Z6787,Z3189,Z3189⟩⟩,⟨⟨Z621,Z4194,(R (R Z7489 u21 21) u85 85),Z621⟩,⟨(R u32 Z1521 32),Z5142,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2461 48),Z6158,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3399,Z6953,Z3399,Z3399⟩⟩,⟨⟨(R Z773 u75 75),Z4390,(R (R (R Z7635 u21 21) u85 85) u89 89),(R Z773 u75 75)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5337,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u102 Z2776 102),Z6420,(R u102 Z2776 102),(R u102 Z2776 102)⟩,⟨Z3613,(R Z7119 u89 89),Z3613,Z3613⟩⟩,⟨⟨Z1095,Z4633,Z7769,Z1095⟩,⟨(R Z2027 u119 119),Z5585,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z3037,Z6624,Z3037,Z3037⟩,⟨Z3827,(R (R Z7261 u74 74) u119 119),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨Z184,Z3863,(R (R Z7303 u75 75) u119 119),Z184⟩,⟨Z1165,Z4707,Z7801,Z1165⟩,⟨(R (R Z2109 u9 9) u57 57),(R Z5712 u100 100),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3088,(R Z6692 u119 119),Z3088,Z3088⟩⟩,⟨⟨Z379,(R Z4082 u100 100),Z7409,Z379⟩,⟨(R Z1408 u89 89),Z4996,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2319,(R Z6014 u119 119),Z2319,Z2319⟩,⟨(R Z3258 u119 119),Z6816,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z656,Z4258,(R Z7520 u89 89),Z656⟩,⟨(R u32 Z1573 32),Z5197,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u113 Z2515 113),(R Z6228 u74 74),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3452,Z7006,Z3452,Z3452⟩⟩,⟨⟨(R Z905 u50 50),Z4454,(R (R Z7664 u21 21) u85 85),(R Z905 u50 50)⟩,⟨Z1885,Z5437,Z1885,Z1885⟩,⟨Z2865,(R (R Z6473 u21 21) u85 85),Z2865,Z2865⟩,⟨Z3663,(R Z7168 u119 119),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3882,(R (R Z7328 u75 75) u119 119),(R u65 Z231 65)⟩,⟨(R u32 Z1212 32),Z4730,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2191,(R Z5764 u100 100),Z2191,Z2191⟩,⟨(R Z3126 u57 57),Z6735,(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z471,Z4126,(R (R Z7431 u21 21) u85 85),Z471⟩,⟨(R u96 Z1440 96),Z5061,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2346 u110 110),Z6070,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3321,Z6848,Z3321,Z3321⟩⟩,⟨⟨Z694,Z4310,(R (R Z7569 u21 21) u85 85),Z694⟩,⟨(R u96 Z1605 96),Z5247,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R (R (R Z2678 u100 100) u114 114) u115 115),(R Z6282 u75 75),(R (R (R Z2678 u100 100) u114 114) u115 115),(R (R (R Z2678 u100 100) u114 114) u115 115)⟩,⟨Z3496,(R (R (R Z7056 u21 21) u75 75) u85 85),Z3496,Z3496⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),(R Z4515 u100 100),(R (R Z7680 u21 21) u85 85),(R (R Z985 u67 67) u115 115)⟩,⟨(R u102 (R u98 Z1951 98) 102),Z5508,(R u102 (R u98 Z1951 98) 102),(R u102 (R u98 Z1951 98) 102)⟩,⟨Z2959,(R Z6508 u89 89),Z2959,Z2959⟩,⟨Z3739,(R Z7202 u74 74),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3986,(R (R Z7346 u75 75) u89 89),(R Z294 u66 66)⟩,⟨Z1255,Z4800,Z1255,Z1255⟩,⟨Z2227,Z5836,Z2227,Z2227⟩,⟨Z3155,(R Z6762 u74 74),Z3155,Z3155⟩⟩,⟨⟨Z581,Z4171,Z7460,Z581⟩,⟨Z1489,Z5101,Z1489,Z1489⟩,⟨(R u112 Z2429 112),(R (R Z6122 u21 21) u85 85),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3355,(R Z6904 u74 74),Z3355,Z3355⟩⟩,⟨⟨Z742,Z4353,Z7603,Z742⟩,⟨(R u96 Z1647 96),Z5291,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2749,Z6350,Z2749,Z2749⟩,⟨Z3542,Z7101,Z3542,Z3542⟩⟩,⟨⟨Z1019,(R Z4570 u100 100),(R (R Z7708 u89 89) u119 119),Z1019⟩,⟨Z1999,Z5563,Z1999,Z1999⟩,⟨Z3009,(R Z6586 u119 119),Z3009,Z3009⟩,⟨Z3794,(R (R (R Z7235 u21 21) u74 74) u85 85),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z336,Z4034,(R (R Z7379 u75 75) u119 119),Z336⟩,⟨(R (R Z1357 u74 74) u89 89),Z4920,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u112 (R u106 Z2269 106) 112),Z5871,(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,⟨Z3206,(R (R Z6794 u21 21) u85 85),Z3206,Z3206⟩⟩,⟨⟨Z628,Z4202,Z7498,Z628⟩,⟨(R u32 Z1531 32),Z5146,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2467 48),(R (R Z6172 u74 74) u75 75),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3420,Z6965,Z3420,Z3420⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4405,(R (R (R (R Z7639 u21 21) u85 85) u89 89) u119 119),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1770,(R Z5374 u100 100),Z1770,Z1770⟩,⟨Z2791,Z6440,Z2791,Z2791⟩,⟨Z3617,Z7137,Z3617,Z3617⟩⟩,⟨⟨(R Z1119 u21 21),Z4642,Z7774,(R Z1119 u21 21)⟩,⟨(R u48 Z2035 48),Z5627,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z3047 u115 115),Z6636,(R Z3047 u115 115),(R Z3047 u115 115)⟩,⟨Z3831,(R Z7265 u74 74),Z3831,Z3831⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38712 ok38712)
