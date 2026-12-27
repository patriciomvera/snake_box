import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s17934 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 9076861016248450646038) (lf 1138823) (lf 1138823)) (lf 8389107741) (lf 1117028513516011702) (lf 891803990382395400)) (node (node (lf 47281013456919) (lf 8560172046994641551398) (lf 47281013456919) (lf 47281013456919)) (lf 120410416455883) (lf 3547567) (lf 9076473701182937939980)) (node (lf 127005875314855) (lf 65427317907539) (lf 7600869289869380583448) (lf 9076536752677232869390)) (node (lf 133053390684306) (lf 1080992019110232232) (lf 882782497342062600) (lf 1125991174495322132))) (node (node (node (lf 10134610055) (lf 7305793443383040573466) (lf 10134610055) (lf 10134610055)) (lf 12819292319) (lf 2056315) (lf 909835981346619400)) (node (node (lf 49481915809819) (lf 8560199085085080240196) (lf 49481915809819) (lf 49481915809819)) (lf 130305886871749) (lf 3416479) (lf 7748380185467472363532)) (node (lf 101716168335525) (lf 8120901705) (lf 981868289972715544) (lf 8560235084195285319694)) (node (lf 65424767508503) (lf 1080994218401956012) (lf 1044913185854963720) (lf 945866977925742612))) (node (node (node (lf 13624369291) (lf 7305658340891777351716) (lf 13624369291) (lf 13624369291)) (lf 954875284611965122) (lf 114852675792886373586534460) (lf 1099005860212703240)) (node (node (lf 12617752730) (lf 8560199086184591867974) (lf 12617752730) (lf 12617752730)) (lf 113813011087502) (lf 7600761203478323494936) (lf 8560235083095773691916)) (node (lf 90673421238059478307602444) (lf 1126020317460381850) (lf 639588115115261964) (lf 1098960780235292692)) (node (lf 135801968320663) (lf 16443662547) (lf 137447140917256) (lf 7305604289999667413014))) (node (node (node (lf 96217938911367) (lf 9076707901557701165092) (lf 96217938911367) (lf 96217938911367)) (lf 1646665) (lf 3375389) (lf 738667307118788620)) (node (lf 270361) (lf 8929188018558074372242) (lf 6862945483724127797272) (lf 6051207674188580175886)) (node (lf 105015105872015) (lf 1990851) (lf 945846090358997028) (lf 891802890870751252)) (node (lf 1531963) (lf 136905641074869) (lf 909811792090447880) (lf 7748515298953851863062)))) (node (node (node (node (lf 1597587) (lf 9224480004834669281302) (lf 1597587) (lf 1597587)) (lf 12685058221) (lf 66528440393833) (lf 1062940778772611080)) (node (node (lf 7896026205551422750854) (lf 7748524314949199642662) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 8634004080183119200394) (lf 3391829) (lf 7305604284502109274124)) (node (lf 1035923583082487942) (lf 65426780905495) (lf 7600896311467144855576) (lf 7305793436785970806798)) (node (lf 11363716799950764670996) (lf 16846250187) (lf 1044912086343319560) (lf 1044942872669356052))) (node (node (node (lf 13355901063) (lf 9002893898167406329882) (lf 13355901063) (lf 13355901063)) (lf 1564857) (lf 69277555056730) (lf 1098987168514752520)) (node (node (lf 102815008776339) (lf 8560235113882099269700) (lf 102815008776339) (lf 102815008776339)) (lf 15906480269) (lf 3359103) (lf 7453367388276404027404)) (node (lf 127555698237606) (lf 67626072694859) (lf 6862945487022662680606) (lf 8707908115977032499214)) (node (lf 12416639143) (lf 8523751471) (lf 82464848642056) (lf 1126010965704917012))) (node (node (node (lf 774704907479523466) (lf 9224119724561060380708) (lf 774704907479523466) (lf 774704907479523466)) (lf 1630279) (lf 115457138711704186634616894) (lf 1126034055449444360)) (node (node (lf 34636696838159) (lf 9224281872839343685702) (lf 34636696838159) (lf 34636696838159)) (lf 1695889) (lf 6641539518842936737816) (lf 9224470992137856385036)) (node (lf 130304812884109) (lf 8389369941) (lf 115454224113684) (lf 747682203089190932)) (node (lf 8120639543) (lf 2023667) (lf 882787994900283400) (lf 9224065673668950442006))) (node (node (node (lf 1187857) (lf 9002956954059747770404) (lf 1187857) (lf 1187857)) (lf 57729259970569) (lf 3490077) (lf 909804095509004300)) (node (lf 28590255439909) (lf 48933972369477) (lf 756688308603781144) (lf 9002686725987477143566)) (node (lf 12752117902) (lf 15638257831) (lf 882796790993436705) (lf 1062939679260966932)) (node (lf 16845873339) (lf 134706416484532) (lf 1107970178647539720) (lf 7453376400973216923670)))) (node (node (node (node (lf 303113) (lf 7453223280784909303834) (lf 303113) (lf 303113)) (lf 4228341815) (lf 113643749955257345633878072) (lf 891820483057057800)) (node (node (lf 1253526) (lf 7453376426261984362564) (lf 1253526) (lf 1253526)) (lf 59928551710789) (lf 3490145) (lf 7231862344203410636812)) (node (lf 22542605918217) (lf 135254360342726) (lf 900803496814116888) (lf 9076680867865308987406)) (node (lf 12685058213) (lf 68726792233005) (lf 78066667864072) (lf 1126007667169984532))) (node (node (node (lf 2751602697) (lf 7748524308352129875994) (lf 2751602697) (lf 2751602697)) (lf 1630403) (lf 138004951548122) (lf 1062960569982205960)) (node (node (lf 8043618172539944263826) (lf 9224317900536851087428) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 43435743043599) (lf 927851487487967304) (lf 9224254819355742208012)) (node (lf 475180) (lf 138003407855819) (lf 94566456721452) (lf 738672804676943892)) (node (lf 12819292327) (lf 8456634414) (lf 107756703088648) (lf 1108000964973576212))) (node (node (node (lf 918828892453732493) (lf 8560172045895129923620) (lf 918828892453732493) (lf 918828892453732493)) (lf 5772001351) (lf 1056881) (lf 7231763265011608305676)) (node (node (lf 105014032031887) (lf 9003074066341757288518) (lf 105014032031887) (lf 105014032031887)) (lf 1974473) (lf 7526983234382605828120) (lf 882783596853755918)) (node (lf 1433647) (lf 8389369885) (lf 945840589646340122) (lf 945840589646282772)) (node (lf 12416639145) (lf 2007157) (lf 1044917583901540360) (lf 7748371183765775745046))) (node (node (node (lf 1237139) (lf 9076843009546522525732) (lf 1237139) (lf 1237139)) (lf 15638012101) (lf 3506477) (lf 1098955282677137420)) (node (lf 12080971941) (lf 64327135043605) (lf 6641611576436974796824) (lf 8559982882616152113166)) (node (lf 16308953269) (lf 1908841) (lf 945863679390810145) (lf 882796790993436692)) (node (lf 1126004373065261210) (lf 69827109511223) (lf 891802890870751240) (lf 8560199059796312801302)))) (node (node (node (node (lf 565261) (lf 9076536759274302636058) (lf 565261) (lf 565261)) (lf 12819325111) (lf 1121531563521933496) (lf 1062957271447273480)) (node (node (lf 50031738724379) (lf 9002902928456405270596) (lf 50031738724379) (lf 50031738724379)) (lf 12249124504285601103884) (lf 3424633) (lf 8560027917512914272268)) (node (lf 57727112241161) (lf 1108003719927611542) (lf 9150512885654113337368) (lf 9076689875064563744782)) (node (lf 134702859460773) (lf 68177036410924) (lf 882783596853706760) (lf 1062958370958917652))) (node (node (node (lf 10403029131) (lf 9224263834251578359834) (lf 10403029131) (lf 10403029131)) (lf 5167980613) (lf 1130536563082215610) (lf 1044950569250865160)) (node (node (lf 1286173) (lf 9224434994127162933316) (lf 1286173) (lf 1286173)) (lf 13893198023) (lf 5829873772398985314328) (lf 8707754992490189996044)) (node (lf 3020201997) (lf 137453652033738) (lf 1117009264277127252) (lf 909809593067159572)) (node (lf 16577388711) (lf 7584194665) (lf 127550328307720) (lf 1126034055449444372))) (node (node (node (lf 43433863553039) (lf 7748524313849688014884) (lf 43433863553039) (lf 43433863553039)) (lf 7896134315035445444742) (lf 3514795) (lf 8559928838321111941132)) (node (node (lf 104464276209806) (lf 9076843030437243453514) (lf 104464276209806) (lf 104464276209806)) (lf 5772050515) (lf 9150296712871999160344) (lf 1044913185855012878)) (node (lf 385063) (lf 1990887) (lf 882795695575695396) (lf 1107970178647539732)) (node (lf 12416622745) (lf 68177774944308) (lf 738675003700232200) (lf 7305658333195195957270))) (node (node (node (lf 1728659) (lf 9224480012531250675748) (lf 1728659) (lf 1728659)) (lf 49483258363979) (lf 3506491) (lf 6124994649384040972300)) (node (lf 3087335463) (lf 134154714497220) (lf 7600842268271616311320) (lf 7305649321597894688782)) (node (lf 16308986003) (lf 65977744687144) (lf 675616911396012040) (lf 1044926379994693652)) (node (lf 8389107771) (lf 65978684325942) (lf 1098968476816801800) (lf 9224281846451064619030))))) (node (node (node (node (node (lf 1204359) (lf 9224434968838395494422) (lf 1204359) (lf 1204359)) (lf 12685107381) (lf 1117028512710705334) (lf 909818389160312840)) (node (node (lf 47282624069655) (lf 8707745999584586399782) (lf 47282624069655) (lf 47282624069655)) (lf 129206509478091) (lf 3457353) (lf 9224047653772882788364)) (node (lf 100617059360903) (lf 65426781003847) (lf 7379517368183718068248) (lf 7231871352502177021966)) (node (lf 133053390700690) (lf 1117020816129196200) (lf 891789696731021320) (lf 891820483057057812))) (node (node (node (lf 11208351879) (lf 7453367395972985421850) (lf 11208351879) (lf 11208351879)) (lf 12819226783) (lf 69827377979451) (lf 945864778902454280)) (node (node (lf 87421711769747) (lf 9002920942854914785348) (lf 87421711769747) (lf 87421711769747)) (lf 112713566560397) (lf 3441021) (lf 8560036924712169029644)) (node (lf 128104447402149) (lf 1794139) (lf 1116976278928293912) (lf 8707809036785230168078)) (node (lf 34638307581975) (lf 130307833036972) (lf 1098956382188716040) (lf 1044946171204288532))) (node (node (node (lf 1155085) (lf 7453232293481722200100) (lf 1155085) (lf 1155085)) (lf 112163609419970) (lf 8523833463) (lf 1108013059601661960)) (node (node (lf 12617752716) (lf 8707773038774536716358) (lf 12617752716) (lf 12617752716)) (lf 1695949) (lf 6198817661073102192664) (lf 8707809035685718540300)) (node (lf 103915460010125) (lf 6241869909) (lf 76974471151628) (lf 1107967979624251412)) (node (lf 9076653869361651826838) (lf 2007283) (lf 693636807732150280) (lf 8559982887014198624278))) (node (node (node (lf 7600770206283894702214) (lf 9224281854147646013476) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 57729259987013) (lf 3391773) (lf 747674506507747340)) (node (lf 270353) (lf 8929206032956583854226) (lf 7379454317788934766616) (lf 7305586271203111387150)) (node (lf 104465350049934) (lf 133056612319426) (lf 1044925280483049505) (lf 909817289648668692)) (node (lf 8254873627) (lf 136355885498580) (lf 945840589646282760) (lf 9002893895968383074326)))) (node (node (node (node (lf 106662426919046) (lf 6125057707475405668378) (lf 106662426919046) (lf 106662426919046)) (lf 12685058205) (lf 66528440295513) (lf 1098969576328445960)) (node (node (lf 13745439023113) (lf 8560199068592405823526) (lf 13745439023113) (lf 13745439023113)) (lf 8634058123378647646346) (lf 3408225) (lf 8559982881516640485388)) (node (lf 1035927981128999046) (lf 135804116164807) (lf 7600959361861928157208) (lf 7453367389375915655182)) (node (lf 93091568025198314593222676) (lf 137454793089226) (lf 1098955282677071880) (lf 1062957271447273492))) (node (node (node (lf 13356032135) (lf 9076680874462378754074) (lf 13356032135) (lf 13356032135)) (lf 1548473) (lf 69277555056698) (lf 1107994367903711240)) (node (node (lf 120409073901723) (lf 8707809066472044118084) (lf 120409073901723) (lf 120409073901723)) (lf 130305886822541) (lf 3383707) (lf 7748515293456293724172)) (node (lf 127555698237604) (lf 50033349713947) (lf 783713205037154334) (lf 9224416950041839468558)) (node (lf 12416639127) (lf 7583948847) (lf 84664140333064) (lf 1044950569250865172))) (node (node (node (lf 918820095555379338) (lf 7305793448880598712356) (lf 918820095555379338) (lf 918820095555379338)) (lf 47284235075655) (lf 1056895) (lf 1126035154961088520)) (node (node (lf 52228882882575) (lf 9224317901636362715206) (lf 52228882882575) (lf 52228882882575)) (lf 1679561) (lf 6715326495137909162008) (lf 675618010907705358)) (node (lf 103365704188044) (lf 6241820701) (lf 882790193923629082) (lf 882790193923571732)) (node (lf 8120639541) (lf 16846315731) (lf 891795194289242120) (lf 6125057705276382412822))) (node (node (node (lf 26939175854089) (lf 9076743930354720194596) (lf 26939175854089) (lf 26939175854089)) (lf 12101460469257547055112) (lf 3490079) (lf 945832893064839180)) (node (lf 99517413531813) (lf 64327135158341) (lf 756688308737998872) (lf 9076473702282449567758)) (node (lf 104465350049934) (lf 16577781959) (lf 882796795087323174) (lf 1098968476816801812)) (node (lf 12819325083) (lf 136355885252788) (lf 1125984577425457160) (lf 8707754997987748134934)))) (node (node (node (node (lf 565257) (lf 7748371185964799000602) (lf 565257) (lf 565257)) (lf 4228341807) (lf 136905775554793) (lf 909834881834975240)) (node (node (lf 12349284502) (lf 7748524331441874059332) (lf 12349284502) (lf 12349284502)) (lf 59929625469003) (lf 3514795) (lf 7305649320498383061004)) (node (lf 57727112241189) (lf 118211594469526) (lf 7600977376260437671960) (lf 9224254820455253835790)) (node (lf 16443220149) (lf 68177238007884) (lf 675618010907656200) (lf 909835981346619412))) (node (node (node (lf 4899086345) (lf 8560181047596826542106) (lf 4899086345) (lf 4899086345)) (lf 1663171) (lf 138004951548090) (lf 1098989367538040840)) (node (node (lf 8043618172539944263818) (lf 9076843027138708570180) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 6375989323) (lf 1117010368419266646) (lf 7453376395475658784780)) (node (lf 475182) (lf 120410684874907) (lf 95665968349230) (lf 747680004065902612)) (node (lf 12819292311) (lf 7516831790) (lf 108856348934152) (lf 1126015363751493652))) (node (node (node (lf 1171471) (lf 9002893903664964468772) (lf 1171471) (lf 1171471)) (lf 118211393167559) (lf 3416479) (lf 7305550241306580729868)) (node (node (lf 105014031999119) (lf 9076861042636729712710) (lf 105014031999119) (lf 105014031999119)) (lf 1646737) (lf 7600770210677578252312) (lf 891790796242714638)) (node (lf 401455) (lf 1056861) (lf 747687700647411745) (lf 1044919782924828692)) (node (lf 12416639129) (lf 68727597867061) (lf 1062931982679457800) (lf 8560027923010472411158))) (node (node (node (lf 14161207443) (lf 9224416962136467374116) (lf 14161207443) (lf 14161207443)) (lf 127556839325892) (lf 3391797) (lf 1107962482066096140)) (node (lf 12081004709) (lf 102762974726248130400518164) (lf 6715398552731947221016) (lf 9002704740385986658318)) (node (lf 12550840467) (lf 65978214719560) (lf 945863682545041476) (lf 891803990382395412)) (node (lf 1548349) (lf 69826975031351) (lf 909817289648668680) (lf 8707773012386257649686)))) (node (node (node (node (lf 303125) (lf 9224110711864247484442) (lf 303125) (lf 303125)) (lf 12819325103) (lf 136905708437688) (lf 1098986069003108360)) (node (node (lf 50031738740763) (lf 9076689904751377694788) (lf 50031738740763) (lf 50031738740763)) (lf 13758980293) (lf 3449251) (lf 9076536751577721241612)) (node (lf 57727112224777) (lf 5973385289) (lf 927825094444171288) (lf 7748542316153569624078)) (node (lf 1098981675520925860) (lf 132507057873069) (lf 891790796242665480) (lf 1098987168514752532))) (node (node (node (lf 13624254603) (lf 9003056027753991962650) (lf 13624254603) (lf 13624254603)) (lf 5704851525) (lf 1130536563082215610) (lf 1098993765584617480)) (node (node (lf 15944730714125) (lf 9076897070334237114436) (lf 15944730714125) (lf 15944730714125)) (lf 13893197967) (lf 6198808653873847435288) (lf 9002902897670079692812)) (node (lf 7315234853) (lf 137453652033690) (lf 117656200904790) (lf 945838390622994452)) (node (lf 16577388695) (lf 16175169768) (lf 129749619998728) (lf 1126035154961088532))) (node (node (node (lf 42884040622095) (lf 8560181053094384680996) (lf 42884040622095) (lf 42884040622095)) (lf 8486430125394151096454) (lf 3547567) (lf 9002650696090946486284)) (node (node (lf 104464276177038) (lf 9224480052113669275756) (lf 104464276177038) (lf 104464276177038)) (lf 6040485971) (lf 711652312329994264) (lf 1062927584632930318)) (node (lf 516143) (lf 1892547) (lf 891802890870751265) (lf 1125984577425457172)) (node (lf 16711622837) (lf 65978550091828) (lf 747682203089190920) (lf 7748380190965030502422))) (node (node (node (lf 3556974613) (lf 7305793449980110340134) (lf 3556974613) (lf 3556974613)) (lf 5235114059) (lf 3408193) (lf 7231799293808627335180)) (node (lf 3624206375) (lf 16376307908) (lf 9150368770466037219352) (lf 7453223274187839537166)) (node (lf 102266796671122) (lf 136904835670185) (lf 693631310173929480) (lf 1062940778772611092)) (node (lf 4094074909) (lf 69277219209270) (lf 1107975676205760520) (lf 9002956946363166375958))))) (node (node (node (node (node (lf 1597575) (lf 9076897045045469675542) (lf 1597575) (lf 1597575)) (lf 12685107373) (lf 1112522164304265398) (lf 945847186716147720)) (node (node (lf 47282624118807) (lf 9076680881059448520742) (lf 47282624118807) (lf 47282624118807)) (lf 129207314800843) (lf 3391821) (lf 6051225687487578062860)) (node (lf 819750800968704134) (lf 47834326425623) (lf 7600878297068635340824) (lf 7305658328797149446158)) (node (lf 1482805) (lf 16846266603) (lf 909804095508938760) (lf 909834881834975252))) (node (node (node (lf 13355835527) (lf 7748515301152875118618) (lf 13355835527) (lf 13355835527)) (lf 96718788214909369626001440) (lf 68727731871803) (lf 1044943972181000200)) (node (node (lf 87421711769739) (lf 9076707919149887209540) (lf 87421711769739) (lf 87421711769739)) (lf 130305886871693) (lf 3506557) (lf 8707610877302113878028)) (node (lf 128105521160359) (lf 51133398278219) (lf 6641584558137745408030) (lf 9002956941965119864846)) (node (lf 65425170161703) (lf 131957301805228) (lf 1107963581577674760) (lf 1098989367538040852))) (node (node (node (lf 112711552835723) (lf 7748380198661611896868) (lf 112711552835723) (lf 112711552835723)) (lf 116561655931074) (lf 8523800671) (lf 1099008059235991560)) (node (node (lf 1302559) (lf 9002920943954426413126) (lf 1302559) (lf 1302559)) (lf 1695945) (lf 6346391613663047041048) (lf 9002956940865608237068)) (node (lf 130304812884133) (lf 8389369947) (lf 82472029306900) (lf 1125982378402168852)) (node (lf 1515577) (lf 16846348531) (lf 738672804676943880) (lf 9002704744784033169430))) (node (node (node (lf 7600842263877932630150) (lf 8560235096289913225252) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 40136939708425) (lf 3440925) (lf 882782497342128140)) (node (lf 1351717) (lf 8929206034056095482002) (lf 7600815246673852039192) (lf 7748308128972945932302)) (node (lf 12752117926) (lf 16577798375) (lf 1098968476816801825) (lf 945846087204503572)) (node (lf 11585104751533025091610) (lf 136355885498548) (lf 1044919782924828680) (lf 9076680872263355498518)))) (node (node (node (node (lf 106505) (lf 7231862351899992031258) (lf 106505) (lf 106505)) (lf 12684992669) (lf 66528440295481) (lf 1107976775717404680)) (node (node (lf 84628054252200188107194376) (lf 9002920926362240368678) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 8634058124478159274122) (lf 3440993) (lf 9002704739286475030540)) (node (lf 1035927981531652230) (lf 118211661586583) (lf 8855337958876459368472) (lf 7748515294555805351950)) (node (lf 12416622757) (lf 68727060930637) (lf 1107962482066030600) (lf 1098986069003108372))) (node (node (node (lf 891803995751956615) (lf 9224254827052323602458) (lf 891803995751956615) (lf 891803995751956615)) (lf 12752224440) (lf 68177976049722) (lf 945866977925742600)) (node (node (lf 6862900449933387776138) (lf 9002956971651933814852) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 1695823) (lf 878288798956634136) (lf 8560172032700990390284)) (node (lf 3959808045) (lf 67626072694811) (lf 837756400565698590) (lf 9224480000436622770190)) (node (lf 16577405111) (lf 8523472943) (lf 90162369560584) (lf 1062964968028782612))) (node (node (node (lf 918828891648401546) (lf 7453367401470543560740) (lf 918828891648401546) (lf 918828891648401546)) (lf 5235081287) (lf 1056893) (lf 639588114242846732)) (node (node (lf 86441664369572614550798358) (lf 8707908146763358076998) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1974477) (lf 6862900447727854010392) (lf 738668406630416398)) (node (lf 129754989961380) (lf 8389369933) (lf 882790198017556506) (lf 891797393312530452)) (node (lf 8120639513) (lf 2056435) (lf 909809593067159560) (lf 7231862349700968775702))) (node (node (node (lf 9731956877) (lf 9224317882944665042980) (lf 9731956877) (lf 9731956877)) (lf 13490512069) (lf 3424553) (lf 1044912086343385100)) (node (lf 98967590600869) (lf 46734814781461) (lf 6420241640352802766872) (lf 6051225688587089690638)) (node (lf 12550856885) (lf 16577781927) (lf 891820483057057825) (lf 1107975676205760532)) (node (lf 16845889723) (lf 2023543) (lf 747687700647411720) (lf 9002902903167637831702)))) (node (node (node (node (lf 172045) (lf 8560027925209495666714) (lf 172045) (lf 172045)) (lf 4228309039) (lf 136905775554745) (lf 945863679390810120)) (node (node (lf 1507481) (lf 8560181070686570725444) (lf 1507481) (lf 1507481)) (lf 59928551710733) (lf 3539297) (lf 7453223273088327909388)) (node (lf 26940786663433) (lf 135254360342678) (lf 7822347312344609701912) (lf 7748524301755060109326)) (node (lf 16443154597) (lf 68177238007852) (lf 738668406630367240) (lf 945864778902454292))) (node (node (node (lf 40134926016521) (lf 8707755000186771390490) (lf 40134926016521) (lf 40134926016521)) (lf 1728707) (lf 138004951417018) (lf 1107996566926999560)) (node (node (lf 8043618171440365453450) (lf 9224416979728653418564) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 5302214671) (lf 13087260796) (lf 7748524300655548481548)) (node (lf 1417261) (lf 138003407855771) (lf 9150666024534118629430) (lf 882787994900283412)) (node (lf 16577454263) (lf 8456355886) (lf 111055640625160) (lf 1099008059235991572))) (node (node (node (lf 25840603766799) (lf 9076680879959936892964) (lf 25840603766799) (lf 25840603766799)) (lf 118210990497927) (lf 3449251) (lf 7453124193896525578252)) (node (node (lf 855771350710796430) (lf 9224471024023693590598) (lf 855771350710796430) (lf 855771350710796430)) (lf 1974417) (lf 7822131139562495524888) (lf 909805195020632078)) (node (lf 4228243495) (lf 12987084340327049003040) (lf 747687706754334756) (lf 1062934181702746132)) (node (lf 16711622839) (lf 68727329169461) (lf 1107967979624251400) (lf 9224110709665224228886))) (node (node (node (lf 1269907) (lf 9076861023945032040484) (lf 1269907) (lf 1269907)) (lf 1663051) (lf 3424565) (lf 1125976880844013580)) (node (lf 1368103) (lf 134704470319301) (lf 6862972505321892069400) (lf 6125057700878335901710)) (node (lf 16308936851) (lf 65978214719528) (lf 639588113840177160) (lf 909818389160312852)) (node (lf 4094124085) (lf 69277286588502) (lf 945846087204503560) (lf 9002920917566147346454)))) (node (node (node (node (lf 565269) (lf 7231871359099246788634) (lf 565269) (lf 565269)) (lf 12819325087) (lf 136905708339384) (lf 1107993268392067080)) (node (node (lf 31887850700827) (lf 9224263857341322543172) (lf 31887850700827) (lf 31887850700827)) (lf 15906480331) (lf 3375485) (lf 7231871351402665394188)) (node (lf 57728185999369) (lf 8120901717) (lf 927825094578389016) (lf 8560199055398266290190)) (node (lf 1499191) (lf 131957302051020) (lf 909805195020582920) (lf 1107994367903711252))) (node (node (node (lf 10403045515) (lf 9076861018447473901594) (lf 10403045515) (lf 10403045515)) (lf 5704884293) (lf 68727732084845) (lf 1108000964973576200)) (node (node (lf 85835946946058649289785356) (lf 9224480030123436720196) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 13893165199) (lf 6420169582758764707864) (lf 9076689873965052117004)) (node (lf 7315365933) (lf 137453651968154) (lf 91262015512584) (lf 1044917583901540372)) (node (lf 105015642742935) (lf 16577896691) (lf 134148203380744) (lf 6051225692985136201750))) (node (node (node (lf 42884040736783) (lf 7748542328248197529636) (lf 42884040736783) (lf 42884040736783)) (lf 8486466154191170060422) (lf 3383707) (lf 675616911396077580)) (node (lf 270367) (lf 6040502355) (lf 711652312464211992) (lf 1098956382188765198)) (node (lf 385039) (lf 1990891) (lf 891802894830452772) (lf 747687700647411732)) (node (lf 12416524441) (lf 68177573347380) (lf 882790193923571720) (lf 7305793441184017317910))) (node (node (node (lf 1237015) (lf 7453367402570055188518) (lf 1237015) (lf 1237015)) (lf 6040420427) (lf 3506497) (lf 7305586270103599759372)) (node (lf 3624255527) (lf 1761367) (lf 783709906502271000) (lf 7748371179367729233934)) (node (lf 133053390700724) (lf 1117024664621465800) (lf 738667307118723080) (lf 1098969576328445972)) (node (lf 8389107765) (lf 1117028513516142806) (lf 1125990074983677960) (lf 9076843001849941131286))))) (node (node (node (node (node (lf 1204363) (lf 9224470997635414523926) (lf 1204363) (lf 1204363)) (lf 12685107357) (lf 2039929) (lf 1044926379994693640)) (node (node (lf 6715326495144419672198) (lf 9224254833649393369126) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 8043708269824413548682) (lf 3490125) (lf 6125012663782550487052)) (node (lf 1035927981531660455) (lf 65426781003799) (lf 7379535382582227583000) (lf 7748380186566983991310)) (node (lf 11363464596172608667668) (lf 15906726091) (lf 945832893064773640) (lf 945863679390810132))) (node (node (node (lf 11208417415) (lf 8560172040397571784730) (lf 11208417415) (lf 11208417415)) (lf 1564861) (lf 69827243499579) (lf 1062958370958917640)) (node (node (lf 120407194837147) (lf 9224281871739832057924) (lf 120407194837147) (lf 120407194837147)) (lf 13758931085) (lf 3539325) (lf 7305793435686459179020)) (node (lf 101166412513444) (lf 52232909905995) (lf 6715371534432717832222) (lf 9076743918260092289038)) (node (lf 65424633159703) (lf 8523751503) (lf 1125977980355592200) (lf 1107996566926999572))) (node (node (node (lf 95118293082253) (lf 8560036937906308562980) (lf 95118293082253) (lf 95118293082253)) (lf 116561924366530) (lf 8523800639) (lf 1108015258624950280)) (node (node (lf 17044242358287) (lf 9076707920249398837318) (lf 17044242358287) (lf 17044242358287)) (lf 1974479) (lf 6420178589958019465240) (lf 9076861010750892507148)) (node (lf 130303739076749) (lf 6241820749) (lf 84671052595220) (lf 738675003700232212)) (node (lf 3825655861) (lf 16577880275) (lf 747680004065902600) (lf 9076491721079005593622))) (node (node (node (lf 7600842271574514024582) (lf 8707809048879858073636) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 57729259986953) (lf 3473693) (lf 891789696731086860)) (node (lf 3020234789) (lf 1744981) (lf 7895963151853741735960) (lf 8559964868217642598414)) (node (lf 11745411214) (lf 15638257863) (lf 1098968477689872420) (lf 1044925280483049492)) (node (lf 12685107355) (lf 1117027414004367540) (lf 1098962979258581000) (lf 9224254824853300346902)))) (node (node (node (node (lf 172041) (lf 7305649328194964455450) (lf 172041) (lf 172041)) (lf 1564735) (lf 113643749955258445145505848) (lf 1125991174495322120)) (node (node (lf 12349284502) (lf 8560235097389424853030) (lf 12349284502) (lf 12349284502)) (lf 1679437) (lf 3473761) (lf 6125057699778824273932)) (node (lf 1384489) (lf 135804116164759) (lf 900803496679899160) (lf 8560172033800502018062)) (node (lf 16443187381) (lf 62129722466349) (lf 1125976880843948040) (lf 1107993268392067092))) (node (node (node (lf 1677860873) (lf 7453376403172240179226) (lf 1677860873) (lf 1677860873)) (lf 1614019) (lf 69277487677498) (lf 1044946171204288520)) (node (node (lf 8043492070650799079562) (lf 9076743947946906239044) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 5302214727) (lf 900827138058944536) (lf 9076680866765797359628)) (node (lf 376876) (lf 67626072629275) (lf 8043699237328807100446) (lf 693636807732150292)) (node (lf 101717107859607) (lf 8456634446) (lf 91262015406088) (lf 1098993765584617492))) (node (node (node (lf 918828892453707914) (lf 7748515306650433257508) (lf 918828892453707914) (lf 918828892453707914)) (lf 5771952199) (lf 1056889) (lf 6124958620587021942796)) (node (node (lf 87421577519247) (lf 9076843028238220197958) (lf 87421577519247) (lf 87421577519247)) (lf 1679505) (lf 7379409281792660979736) (lf 747675606019375118)) (node (lf 129754989961356) (lf 6241755165) (lf 891797393312587802) (lf 909811792090447892)) (node (lf 12416639157) (lf 1990867) (lf 945838390622994440) (lf 7305649325995941199894))) (node (node (node (lf 10403111059) (lf 9003056033251550101540) (lf 10403111059) (lf 10403111059)) (lf 128106595147973) (lf 3457325) (lf 1062926485121302540)) (node (lf 11544101029) (lf 64327135158293) (lf 7600833261072361553944) (lf 6125012664882062114830)) (node (lf 12282405011) (lf 15503777959) (lf 891820487016497220) (lf 1125990074983677972)) (node (lf 16845856923) (lf 69827109511255) (lf 882795691481792520) (lf 9076689879462610255894)))) (node (node (node (node (lf 303117) (lf 9002749782979330211866) (lf 303117) (lf 303117)) (lf 4228309023) (lf 136905775456441) (lf 1044942872669356040)) (node (node (lf 1269787) (lf 8707755023276515573828) (lf 1269787) (lf 1269787)) (lf 59928551661581) (lf 3482023) (lf 7748371178268217606156)) (node (lf 31338833174537) (lf 135254360244374) (lf 8855364980474223640600) (lf 8560181040999756775438)) (node (lf 134702591025317) (lf 61579966644268) (lf 747675606019325960) (lf 1044943972181000212))) (node (node (node (lf 9597722763) (lf 9076689881661633511450) (lf 9597722763) (lf 9597722763)) (lf 1613893) (lf 138004414546106) (lf 1126010965704917000)) (node (node (lf 8043618172539877081226) (lf 9076861041537218084932) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 5302181903) (lf 7895891089861657165840) (lf 8560181039900245147660)) (node (lf 7315267629) (lf 138003407790235) (lf 8043735281518988918842) (lf 891795194289242132)) (node (lf 12282290327) (lf 1974385) (lf 115454224007176) (lf 1108015258624950292))) (node (node (node (lf 43432789811215) (lf 9224254832549881741348) (lf 43432789811215) (lf 43432789811215)) (lf 8486466157489772093634) (lf 3482023) (lf 7748272099076415275020)) (node (node (lf 87421510402190) (lf 9224480031222948347974) (lf 87421510402190) (lf 87421510402190)) (lf 1728595) (lf 8855148807692109463576) (lf 945833992576466958)) (node (lf 3154436111) (lf 1925351) (lf 882795691481792545) (lf 1098962979258581012)) (node (lf 12416622761) (lf 68177774944340) (lf 1125982378402168840) (lf 7231871356900223533078))) (node (node (node (lf 14161240211) (lf 9076897052742051069988) (lf 14161240211) (lf 14161240211)) (lf 50033081294923) (lf 3359035) (lf 5682272791614206427148)) (node (lf 29689901285415) (lf 16376307922) (lf 7379481339386699038744) (lf 7231862345302922264590)) (node (lf 12550856851) (lf 61579698176040) (lf 76967156219912) (lf 945847186716147732)) (node (lf 4094124061) (lf 69277286588470) (lf 1044925280483049480) (lf 9076707893861119770646)))) (node (node (node (node (lf 565285) (lf 7305658335394219212826) (lf 565285) (lf 565285)) (lf 12819292335) (lf 136905574121656) (lf 1126007667169984520)) (node (node (lf 49481915793435) (lf 7748542345840383574084) (lf 49481915793435) (lf 49481915793435)) (lf 13758980237) (lf 3391869) (lf 7305658327697637818380)) (node (lf 89462576903014139050622984) (lf 5973385241) (lf 9150548914451132366872) (lf 9076707889463073259534)) (node (lf 65424767508519) (lf 131957302050988) (lf 945833992576417800) (lf 1126008766681628692))) (node (node (node (lf 13624270987) (lf 7231871364596804927524) (lf 13624270987) (lf 13624270987)) (lf 117111747322053) (lf 114852675792889672658288700) (lf 1126015363751493640)) (node (node (lf 85837127663781805736230924) (lf 7748542346939895201862) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 113813078204559) (lf 7379400274593406222360) (lf 9224263826554996965388)) (node (lf 7315234829) (lf 1126020317460381850) (lf 108856349040648) (lf 1062931982679457812)) (node (lf 135802505322663) (lf 16846332147) (lf 135247849226248) (lf 7231817313704694988822))) (node (node (node (lf 96217938911371) (lf 8560199067492894195748) (lf 96217938911371) (lf 96217938911371)) (lf 8486466157489704943750) (lf 3408153) (lf 693631310173995020)) (node (lf 270365) (lf 120410953392339) (lf 6420223625954293252120) (lf 1107963581577723918)) (node (lf 3154436111) (lf 1925315) (lf 945846087204503585) (lf 882795691481792532)) (node (lf 16711622825) (lf 136905641320629) (lf 891797393312530440) (lf 7453367393773962166294))) (node (node (node (lf 29688827412503) (lf 7748515307749944885286) (lf 29688827412503) (lf 29688827412503)) (lf 6040436811) (lf 3522881) (lf 8707538819708075819020)) (node (lf 100617059377319) (lf 65426915254355) (lf 7379508360984463310872) (lf 8560027918612425900046)) (node (lf 133053122248850) (lf 1117024664621465768) (lf 747674506507681800) (lf 1107976775717404692)) (node (lf 4094009373) (lf 1117028513516142774) (lf 882796790993436680) (lf 9224416954439885979670))))))
set_option maxRecDepth 524288 in
private def p17934 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4ba244c3b9076511de006800f00d600bc49683df00fe151c230821b043e05ea230c20f01c6062c0e981fb017a118c229847b044a071c0e5834b09220dec20e81bf02510f7e03f800f001a00441ef89330e8d115e265805509e5100e23984f5025a020402b84f887bf1d1c32f83a9922e03ca12ac0eb009108461b4810c83ef01240798684828308bc12240a380fa014c0a08211006600bc01884030446028c27184df00b2029e16284e48147100c1118211006600bc05182c50a2213dc16383a90a190296075812a814700bc10884030446004400780e300d6087427a822106960d3c22580b903a600cc22b81f700fa014c00680d701460294053834f069601a402983df092200b416583f108b900b6200802d07fe0d841e3800b04aa0c4a22ec76d0ce603ac02643df86f624dc094841d07c20f7c1b6810d080a001412a82e3062507de201821d041e084403f802f0062038c007800d091212ec27584e103ee02f4230845d08ee079421184e88913100c10e820f042201fc019802f00d6038c007800d091212b41628223044208741078494895b12fc288850703ee02f4230845d08ee0794211850e892b038c1a58457069e13d40c5844b03ee02f4231845308f608940e4849106f604ac0ca89368923146402c84fa8913100c1118221043a0844019802f00d6038c007800d00221224162846f88de1442244c0e3069613d40c581d3038e24a2201c07d00a6036a200c40106b2100a243c1910cc111f601c804888e713b402c84ee88e3112c227852288b7116c24a446f8896119e28184ff0172141a22cc0491261084603e8053125a050611480da81ab115424c4099813202f203fc07d005e00c403580e300a6003c0088097018e01fc0a0822901aa024426181d703a2077c26484cb09b2113c04e80b9842202e20a0c141044e031c017809700fe24b423380c109710fae250848887ab1164248835487a7086c266820f043e132c26e8391889602e20a0c0c7005e025c03f892d08ce12e40a0820b01810506008800d0026003c0358031005e00cc063807f125a119c26784c30972132411681f3041a131426d814109a20f4c26a83d501e604ac1c8876a87a708fc079875e87230dec1f54141869a0e440a0829908e2124c243414387a6050a233c09700fa1eea22bc4f700b2142a0fac86d0656218a05cc1f5038e089405c8186869f13f402c851c869713cc02c850483a713c402c8500831712f402c84c08287062c11280b988e6128423d407f818e025c03e802f006201ac0718053001e0034008807f084202e40e28229045603540a184c303ae074426484cb125207c423e4143845608a40ee81d303e214a205cc07f1216031c03e8033005e00c403580e3001e004c00680110a4a24b425684c3099e02e433286610a86198c0918143045a0d2c26480eb098a25040ff823f09a20d3c05f846708ae11bc0a0839109b50d2e10781fb125e13541a5866e925f07ec107823f09a20d3c337c0bf08c6114c23d8225038e072c26584d9037e10720a1c92f032203ca05cc02f00fa031c03f892d0172031c03e8525125a078c266821b02ba020205cc02f0a4a02e40a1822d040619ba0a1c02f00d2003c009801102861d7c116892f00a20a8c3b1832f03c60282497c2050cdd050e07981430842025c0f8866f83c6133203fc90b018e025c03e802f0062014c007800d002201fc337822901aa024426186610242198a048c07d012119be03f890b018e01f4019802f0062038c007800d0022149449a808f0986133c497866f0ce925061658246925f24bc33a8663127f07b41e681b102f919be26282cb09a2136c1c8866f127b0e141d1493b83da06c449cc3cd030524d6063807d011e130c49a808f099e249426481fb09b611341a880bf08d21164252843f07a20f4c26c893786f6107a49ac9310cc224ce0c8822c926303cc330492f841203ac0a5492d80fa023a494c1fb125124ae0a682ab0ebd149e1e283628a4b025c3dd41d383ee07140ec81dd03a61494293892984220d4e1a98186924f0da41b14925841208b248ec38506c51eee02980d689eb142402c84f488fb14a40ee84cc813311a4112845908f9020604984c680ff242c05c80c7005e01a400780990f76000c00380790092012c48e807f07920f34040491d851e003c00980110ebe0a8c13e876280ff0a3c017827d018e003c00980a103c2247403f817d01d624943c283890865249615187750216248e1ab84328f77031c017800f12460f241e683cf01031eec3d983070101248e04c80c7005e01fc0c181e10141248609a891f82ba04ba48ec7a905461e4248dc36f06c502660ae8098922b031c48a4919843607c203fc19d00fd245e0a1822c813302640994915856a0172016c35b06da0dac016800a922701e43b242578462095a488c44d08a20e52487c3c906c524360ca817c921700c40ab80f886a711cc23a845308aa11ec232822506a602fa484c1570265241e156827e920b09841264903879a0d8a480c2330546091a47fc2eb05b502ee05d809e91fb0bf416e48fb84de0df247cc159025d23de0af80fc91eb00dc03248f3851e09f2477c03711dd23c6157827e91df009400548ed80f2060a475c1a701f523a603888e78042002a472c0370015238e0f088de91c30abc12848df82b204ca46ec36d07fd) (ReplayFast.packedGroup 6 0xe3620483d7071a0dca23bc3cd03de01d40c0425f807a097a23ac24b08e709ec238c26108df0a3c121446584621192230c1ef08c111b61e68071030511ae191890688d3006c3b9446786560b72232c0290195118e158825088c30b74208c323087507ce10481f2817f037c05f41f780e207da070c44f08210236070808c887f113421f445d892611aa1aac48f06a9116e246835488b3122c1aa4457845e2392066c0dd019900c60eb8030848708bc121428984660a22123c22f048d0b8611a82e0848308bc120425d8462097212cc23104b1096e118825a85c708d417142e5846a0b92146c23305190a1e1198286851708cc1454455893611b2112c22506aa116c23f4453827604ba224c32b04fd1106112848108fd103e3e7880f00b301bc0678058841f00f410743c187820d8a1a5c0270695100e0f7843287e310241fc43df821e03e21e9c32305b90e4621e842c86a7110c2174351865e09fa1a7c32d05b90a660108298869706dc044434982a204ca1a3c30504a10c761848250853301bc067808884bf01bc4734255865a0c1416e423f82b203f210ac4430769083e01080cf00cd081e0f0813283ff078c09941fd86b6090a0fdc15d026507de0d98183043a021a0f9c22d031a052a0e9c0390389071e03b80c883470ef41b28362817f0d4405f81a30881071603a800a83471294249846882d70ef41b1416383c604c20a1c36d0372038e1e483fe819701bc064c0390015029e01f80a6817f080405f40b1892e120a053c0230015028e020800a8133128424f409183c204c203fc3cf06c501ae1e681ef00ea060a02cc03d016d015e03b8055807a002a018c0eb024d00be118825e805b00cc01780a3005a014c018822902d100c6048805907be00c402a82c509ed00c6048805907be0b14267402d814600cc0178031005a24b4261805709ca0b14271405180720132016c051014600cc017806b01c601a4029800f00260044496802d099e015402b84f70a1601fc257820b0182030c1618039009a03ac121875e81030f240c1407f880608b420182070a1e1134058402d80220034009800f005e028c028892d0132029c02b80cb0192038c03480530102082c03e822d0436087c03f8471058a1474282851907e207240168515063a0b2c16885130a2e0d1c1aa848b091a114c22a8485093205ac14c40b980ea02da03fc37b126e0f8420e83d1058a0fb428d851d0a121454226807e814f029c16284d2805b082c05c80c1018600e403a802c80ff07e4211834900fd029e26e82d1014d02e610580c101861e3c01c823f08b90266008800f00d600bc0518051125a038c02980b90192015c04081a3058a058c28281c7038a026428c844f0286146a0e2c21b0a3a0e4428441a3858a14020b1c21f02c5050e0fe814282d70ee420740b98022003c035802f0146014449680e300a6132404083d302c6132c05c809909b102e602880a3005e01ac071800f002202e20b1c0ff02d502e622780b9099a081c11640a7874e135a04cc37b045a04ac10680f2810301f4162808080ff112421f84a909561272028c0510452028c017803100a601fc04884c300aa05a426f407f80a208a40e280a300fe00bc0358053001e004c006801103ae07440ee81df014e02640d186610242058a0d1c06900a600e423e804b045608a40b181211255026607184570346015410a84b90992026426c41a3898e12f427884fb019202660fd844f0131016602c8057098d029e0ee81d103ae08a40e280e300a61d1c090874902c6055c22b84bd09e2068c0fd835280a301f4019802f00620144053809309c5029e02880a300fa00bc01880930986015c05340bd843608b2059c3bf06c50146051807f006600bc0718053001e00344968051099e015406484f703fe05a2058c16301fe119a028c2c5001a003c0518051016602f4496807d005e020410d80b100ea02b4020866903970c8c0c4c2b504fd02f601c81eb00ea02b2059c22d017a0044006800f00d20144492847d090d020604083de816302cc00380b0817b02f403a80508103016402b8080817b24b402880a300fe00bc035800f001a004405e818902a2086c0e580ac83130b14230844b069d02f64968051014601fc0178069001e003400880bd02a206240e5c0391262062e09a812e817b0b1411681f301c6062c05e81d2831302b422c8187840a08b205ec0bd08ca115423a81870312072c1e889370921014649680a300fe00cc017806b01c601a4007800d00220144003834b099e015427b8255000e07dc10784038436087c237434b80a2001c03f8069001e0034008834b04ab1d1c12a865e87bf134c02a84f886970f7c0288007125a01fc017806b00d2003c009800d002207dc09a874b0cbe151c025828f05461d3c24a833f08c1083e3a389170cbd014649680a300fe00cc01780e3001e00341ef820f00a2133c02a84f703ff086c256405180fe01a4007800d002211dc3a3865f01d60124028803b051e1d3c0ff833f855a09ea0ffc07f001e004c3a5800d0cbe01a423b80110e8e03ac02882ab009200ec1ef892d014600bc03581ff0436087c3aa874f030606541e683cf0eae1d6c3a8833f087a0ca429041ff81d6151c107807d01c6062c239840303fe086405e834b08c6114c0ca847b126e08940e4849088ef0b1423b449582a2)) (q (ReplayFast.packedGroup 6 0x10e2207c0fb046e0d541078301013209ec27d83ad02a2127c1fd430181f608dc1aa820f09a100b6011802711c21be43e7802d0be1083e18182ff060e0c04256885b0ab6157410b840f02ba09ec13e86f9055a0c8c195820f101d0d561aa809900560dbc07d827b055a096c1308499077213ec243837689331d9c00785f686ab0d54268448f80560dbc204833e891b04bc098815103c204340ce83fb075a111c13f4355813200ac1b782fd005e0ab413d809900560dbc17e825d04c200bc156830701f60d541c7827f075e0cac1f78373091e20521aac02b06de0bf412e8261005e0ab4183802b06de04bc098827f02a205740f08323065604241aa810f07a9116e43785650ace085a066c369005609bc066825b05fa13ba07dc099027604bc09881e108b20a5422d8291093212340f082fd06060c1c07d84930fb9126609d845b02620784246813b025e1164148815112220c9c17e830305fe12642b6811d112912661b7802b04ba0424130810f07aa006c24c445b827604bc22c828f08b6133c17e8303019a129600d80110b65116e09d812f08b20a3c2678011027604bc09881e108b608dc193830305fe244429f811d0c49116e0a8836f00560424087845b05fa123622382dc88b70974130848d07ab0ee41bb426b803e03820d0c82905de1d2a0aac2ef05b103ee1b4802b005e0ab413f832b002217242c084650bb9038600d878281ab0cac16d40cd80560d3204cc099019a056427d4099819a026406a831b0522155c2ac815905fe0c0407d85ee81ab0554066c099084203342a98555107e0a4427982b304d609f43e58325060e0b6417482eb08b60f5406a84a509ee0ee41d383fb07ea068407044f7872e0e4c09e843e819b026409d812f019a116208ac30309ed033614884e2813302640aa80cd022a0c6c0ac827b055e06942074115819a05641818307022a103e13d827d02660ad4191832b03c2103c37c44fb84fa11d6099832308df078421a4115860615742ad830105fe05642f880fb81f20454097813d01f51176136825a819b03340ac813303c20c6c228c27d088f0c8c21a443786ce09bc12d4435886e0d7421a4355902a1f4c02c86fe86370564097838f09ea0eca066c4210199067e1f983b0819b0c1c17e8159025e04cc09b813d033e0d9c137834d04ae079415680cc833f0c0417f831b08a20ee41c78563033e09f218dc3b107e603f20aac13b11f102c6137825b055a11bc13d4099813202c40aa831b11c2210218dc02500521bd43e585ed005b0ad40ae802d00b502c609d80b1025e1174181830702ba1f64010870481630094008891f0b2d026604c80b110820c0c1578474816302641aa8249046e02c4423836709fd02c619385550aa60ee4109831b023a085c09b813d04fa0c940584327864e0acc13f431b88160dcc18d82d886ab09242aa8553046e0bf417f830706021f2c1a68847042e09aa1a6c36709f5085e1dc811d042604dc09e821684d709ec13e82ad056a0c8c19586f5041e202a10bc2930161084e0ad8447076104761dc8131025e0e541cb821302a60d340fc80b1844a0d5420680b106e60dd408e826a8133026410b44d7825e0c0c183815d0e0a135c34f829508b1135e26b87d8842f085c22ec8e108d1085e1818468813302641ab821708b9140e008857e8a030abc12540998132117227fc26f09de096a22ec13b025e134422cc27b07560e5a04cc13b06060c1c22e8359025e137422c80990fb21a7c0ae870509af01c422b40998276026409844598276135a04cc36702760c0417f8421051e0a4c00889110c0e14f41dc845903fa0e5404c826103f210fc23cc40906e511761818469042f0c1c17e813b005e0ab413f8131025e0c8c19581e102ba085c22e80590022171a22ec0110bb5085e008859683cb009401486e0833f0c940cf80fc82af055c0d2c1a701f905561818307108200a43e54117802616b2066c27f0656017407e827f042e069c19381e5019a117423c40fb8526067c07e80fb02aa045c112419f834a067c11244fd8022166227dc26f04b912be25784f98986050227bc4f304a221ea27ac27705b913ce148827a89df0ab427744f1802617b2277c27b051e130c12044ed89ca13a2275c32b103913a62f68013107d139600f84e3802217fa270c26105ce050226fc1e1033a060a26ec13f052a135e26b832304f9136e131824e89b3099c12744d78262078421c44d5865609f416d84d3851e0b9c12344d1851e133e2618246899704d426584cd821e03ba265c28f071e090c1308376871b0a3c123824305ce09841c644c988120f6a263c00f0ead13162578242875306540cb893f0751130e17382d8898307a40c044bf912a20cc25ec29108ef0cac13e4197832e0484078406b80d611dc0d481b1126512ee2c4800f0cd912e6158831c895f098412744ad86060c1c3e7433f87f20674085810f06f20dd4130838f067e096a255c2eb05de1d7a254c85305da1daa250c84b003a1d8224fc19d02191276233849b84fe0bf4156802e89330a443c4449784c20ab412d4493879a01c4248c1b70305123e24587d2891b006c00885b8891706dc0354487821e05440844485807208bc0054483845e02ca230c3cd08c1083e107805902a2081a240c19508ed11fe09a80f288fb04fc14a839888f71dcc1ebc00f0c01) (ReplayFast.packedGroup 6 0xe341e68437032a1c922acc28f0486098412382e70a8e135416c82db0de209dc1f740cb825e056401c80ca8aaf0c1c16c45558f56003c31c43ef87720dcc1f783ae8aa71cf400785d08a83196401e868a823b0bfc08e40cb825e116414a89110a8e08dc01e80cb0cae1964327854104920dbc2a940cb852a00f406586568aa70c9c08e82ff0919151e15a854382ba0cfc09742e380f20b8a29fc24705ce0f72266c135099911fe23f8130838f08d40e34057846a015a294c0fd033a069c23687e08a4b1814291c00f0eed148620483788a2b10241ec43df87be1432288c3df005a14360c580ee89830f340c884c0895f0c0c25744ff807a071221cc369087113a640e801d0e911396279827f0656208225cc4f30c2a1276133824c891f004c30244739042004c2ef445b8606093a065c28f048e0b9c11782d906060c1c32980cb0dc502c61b380b08873048c084443781e6060409a8090882309ec16c82ad05fa0962207c19502fd0d36195849c86430c1c0aa424190f6079600e8772819b0a54148869d11ca1c0a033c26105fa0972016c0670006104401680cd0a2a0c84097833f056a079437c8023004221040d287ce83cb09040d281e4864305640ae82410df2008c42042418056009437a40cd897221140ac80fd026606740d381e108da1f42033c24100ce1044066827b055e1282066c24100ce0334208829100f21454425424180ce03342088241025e04fc190833f84f60e3c1d9424180ce0334208815d067e09ec22c82af027e090219fc0cd00f20a540ae8067019a104419f84570a2a1a4a19fc5150df10c8615782b504831be4349807908ad019e1208067019a104409981e108a204bc09f823505220e3c03c83b3056a1442120c43906de0544086819d0482019c2088291067d094e148824907720f541ba82610642096c10b82ad088a0eba033c06709f6019c097823708720dbc12480cd08220a3c1c783b3055a0acc21b825b005e098417e849906e6123c205840f08b5019e21c836f02a204340ce8067048309ec08bc2ad075a00bc17e83fa80cf0fb4066843906de0544084810d00f2043c0ae823704920f2c208829500ce0dc41dc83d506ea0984190840904b60ab413f83af0646111417182f508b5019e1e5847304de0d3421b824105be0dbc1e582e3022e0bd4129850d00ce11ce37f84570d3110e6208843908e609f419184e508df11bc09944e582b213a2239c439019a08d42088291107e01e40ac812f071e0ecc15a8291052a144221cc43909f610e4097828f071e0ecc156826d03fa096a21cc0cd082205440ac815d0dea01e421c827b08b20ab409f868f00da23d221cc29508ae1a3a066c411005a033442c82af09e611cc42740cd882200b42828411005a10e4422836f0492157c2b08237019a02c443283b909f60ecc15682b304b6085c130840b06e5033611b8411005a10e4422836f0492157c2b0815102120434087819d09ca0bf41fc83fb075a111413d80b1019a2192272c34d04ba2194271c26107a910e6208802d0a0a10440168159025e04fc34b813303c210e437e8457094b17d400789128873014c47b84ff033a11b2208c02d027604bc0ac815d0822000c21c84a50a2a11a401184ad8b36003c36944a580560094235c597001e1b3a21cc43908d6008c01387150a3a1b92235c4390e0e222401082af063a1f6a21cc02b004a1c1a208c439094a11ac09d812f08b20a4409881e1095a0d5c1e580e1055e104413f44ad895a0f2c09d812f02a204c40f08109021e03a40c2850a895b04ec097815909c911ae03c813b025e1164148815908d6138a252c4ad0a2e129228ec2af06391456157827f0646045c17e88e0895b10e403c813b025e0564277846b86de123417e846b005d10e609d812f08b20a440168515087212b444982af063a01c43f044ad827604bc22c8291005a056421c887f02a20dbc246810905fa043c008825d04c212b41ea88a8887300b421c85170a37006c3ca451991120abc18e80710fb5145609d812f08b20a4414a815d02b204c40f0802d0a2a21fc38686ab006e146444982af063a124c3f045198462002a28ac13b025e116414a815d005a10e428a8517855e11ca28ac71508ae1ad2289c70708ae1a8221cc13b025e05640a8802d08720dbc246810905fa043c008834d04ba09841ea86388a231a4447286f68a1f143c009800f0ebd143e2f7801d0b5914360ea841a8a1701e40c045058a0a213a25cc0230056009c37e885909721f42284c2b108e5141e00f801b0f0d11ce239824c8a0b004c2fa424185c6090419188f28137026c02e44ff8dfa055c3e8446b88d6045a27bc5ed001e1d72277c01109bb006c2d744d183be106a267c01b0b2112b61378614890f09bc121443980221812207c2f5048d045e1e582e481f7004c2ca402d805a007407d811686ab098412d402d805a03ec19fc75f001e17ba180c02b06de0924148848d064e0cfc066c40b042d02a600985c4805b02a40168099855e09ea016c09901f600b4066820f8ec2003c2f840a989a20a54147809901f600b4066822f060612b434980270196091c40782e701a9019e163837c805b08dc07d809906aa083c016840f06b20d5c07d823706aa083c1808467045e09ec13e84dd055a0abc15a83230d26203c37c84fb019200e40a880670152))) (q (q (ReplayFast.packedGroup 6 0x73c0e1450d86060552280c1410957098428044a9895612a20f3c07503ce060227dc1d9012913d60ae83b287c3076c1f0841e89e70a84145425d84ba0b1401744eb851613a6161828c89cb0a5413e44d7832a0f0c1f444cd8302073c0c144cb85460a1a25fc38908610fbe10c80f307de03c21c0c36704de0e0225cc9050485129e0ca80f080c7009415f80628947104c1f24399887a0e6224fc3c302fd123e0eb81cf021512360a380f289031b34063874681b301e41e784810306087406c44818442036223cc32d05b507f615181fc88e70514116446f807e0afc14442c7858e0b441d6446186da149a22cc027037a043222ac30505b10b56091836905aa0b4c1c0445186d2042a227c2a5028e0132226c12303b603c2225c2c504851116165825a87bb10f41ee4441865209fa21fc0f303ae03ba1d6c02b075910d609180ee882300ac017440d883e0ffa205c1dd010d04de1b7813687eb0dec09543ef83a2061a1efc12306d20e0a1d7c3cf05c10eb61b7825a87570d5c1d1839f859a0e7a1d4c33105150e5e1e68180872b0f340bf4393841a03021c7c03f07120a2a16fc2df06290e360ef8936833f0a840cf43798786064c0be437786ee13341cb435585de0b6a1a2c00f0b450cd619a81ef086903e608c80f884f309e415688fd005d0cfe015810a864f06ec1ff43258076002a18dc03b05460a22180c30305b10bfe015825c85d3110c1fa405580460152159c30707e10a4e20483f484ef031c02e425385d60b62120c07905c9089611884fe842f009402b406780ce0de2109c32905b907e611b801f0a1d0726157824c838b0e1c01d82a50511067e1c3828882b7075420e4153807e002a09ec20d029d04de015810c823b088c06c411787720e5a04ec40906e901ae016806b013a032e091843902a2143204ec02d0196027424780f782b20f7a04ec0cb013a21fc0ac813303c214a2065c0cb052209f4191846f01960a4413e832509e60abc00e832700d605640ad815308b20eac09e8393089a1dcc1d682ad06ce045c01782fd05b20fd400982e9039214f411240cb805a0274065812f067e0abc07b83df10f503de065812f067e0ab40358367005e0bf4097833f0266078407b40cb813a0564058c5ff001e1dc2035c06b0196047414884fb09e60abc00980b10c450476065809d00d622a42b98571077204741d984fb055a0abc15982171126102c1b7835506e504762b88573023a224c15784b8823b05441b7810d02120674087811704a609ea065c09d00d6032c148811d09f5032e45485730ae221fc1dc815907620ecc27d8445055e085c20580ca823b056424740cb86ea046430a40b186de045c0a8849e80d70274065806b023a02c413d827d055e0cac23940b1826e0a4419382af04ee12fc2b6856f016104de06f84e4823b04741b78137067e0ab401782fd08ce13ec14888270a961534180413786de0544084810d021e067408b827b071e0a4413f83af0656112c413854b04a50476193812f0262244422c81e1052204dc0cf82af04ee12fc2b6811d05b9067e272827f063a0cac24987be826f04bc22c829106de123417e802f04ba0ab4130827f07de0cac413406b80d6032a08fc07508c200f41af800a80d701ac016411583de10ea07bc4f508a1033618382dc8197027406580cd02b204bc09a802d01de043c07b84fb02b204bc1c7819f0635033606682af09d20c9c195846704fa0bfc14885690ad6085c44040dd877211e2066c4f309d609fa065c09d0196056428840cb81960374279811510f5032e2a3802d049208c406680cb026a04fc077810f09020712066c27b00ea033206ec2af0481032e193812f1222116414882770ad22204058c2dd05fe085a04ec02d013a032c06e813501de043c09180750162091429240b189aa02c4122881f01bf0c0c47040dd825e05440ac845908720a3c123824305ce09bc28c84d705b1032e04e8547005a08bc00580cb01ba04d409f80ef021e048c06f82450d4200dc38340df89aa091434380370ddd0376117800b0196151c097815102b2116421c828f052a090c130826f0a26135c26a8501103d032e2a38039007a032c09a813f01de043c09182450c9d032e097815102b2116421c82950c9d027601680cb023e04d409b813d01e603bc087807503f215541dc84cb06ea13ec109839304f609f4227840d081604b41a282b3044a037406f809d0aa109160ac80f883f308bc26a83270a8209ec13e82af064a07e41dc83d506ea084c130844f081a102c122822505ce10442a741f980e206543e18753064220ea08fc0cb005a03942108911026204bc0ac815b02a6116414782950526091c121826100ea15041d483b907aa0e341b98395081a07e421f84a3094e1154220811f001e15221d4c6c1111e0ea417b4541851e090c130824705ce135416c82db060e09dc1f780710f85032e2a3802d045e002c0658135027e03cc077810f0902156401b854109aa1b041dc8375032a102436245418a8206541dc837508121a322acc55909aa1c841dc8375032a102439245598de206541dc837508121bca240c097007200f42a083b906ea1204204865a819700b4117800b0a8e04bc22c82950196156401b855b09aa1b041c683cd086e0654362455b8a820f3421b838d032a1a322acc12f08b2151c01685590e42) (ReplayFast.packedGroup 6 0x93c11d82d8885b048c228434181e203cc0908916851706fc0b0810c813f007404f804f0e9a21bc05fc30505160b6204fc285013e02fc145c23b09f902fe04f84550509027e00e80710a5e151419681e305b623fc17386f3013e04c421684d70e6204ec09c80be850b0074027885284ef0abc2244179865a2322027c2d7009d025e00f8730809f19ec027836b06de00740bc80970032007c13b828506820bac47f82d906460c1c145867286830d0407b82390ed90d06331875d0e861df2142c77b01ee1da213bc77501ee1d8a0bcc23d003a01d43a482390eb1013e33d849b003a0a1403a80090b760d8c1e483c302f20f341a08445009e0ab429b815d04ed14de36f85630aad0d0611b82f9068214da2ddc28500ea08dc00c801f002616ec1c38385068219a43b1848d02e6065417c8536850b025c00e807500121d543a7838706c60f0c142449b80060d3403a867b0012126c1b183c3003a0a1637882848937007403a80970eaa0e1424d875a8a6f1e943d482eb0a6d1bc647e87568cf71bc439f890300e224341ab836f120e19ec176848102b2237c0ff81e1107614ba33dc23705b60c8c145867a92071bc439f890d003a01c400484a9070e22a4222852f0d9620fe0f181fa90770d642194743832a123239fc01d0de221bc195873f06ae0dbc240827d11f20a3c09a83a28e7f000c1a6886e8a6f0cb40f185368de3025c00e80710e7d0e8609a83a0847b0cac23b823d05b5126e0018329093516ee04b85ba80d301a409a80508937126c10943c580120f1204bc01f012d13c6196846f83c60d4a027c007009d035e237825a812f007406b809706d60dbc398876d04721d7225ec0710e85035e00e888f012e0dbc1b580f70efe12042ab82e705d6035a240c0710e650a3603a80710f8d09e603a8758847305640d240d789ae1df204bc0d7012e08e427840a1860e0d3a04bc01d04720a3413c8097111e12f439889030ede12040f1832d01410a364478239097a09e415f883b0712000c01782fd069e1dba13cc83f0473007444780d7097a242c11c800911521e040f1890504f21df2140c389051908e600e88ed0de20b5c04b8281055a000c2448151021a04240b7810f01e60f5409a8239022d0a06001800704b60b2c140828707120cea485c01d00ea242a488c2cb06760a1a486c01d10dd12f625e888e920f007425444bd803a241c03a84bd1217004c2d54907803a004c2da437787720dda482c2eb08f114be03887448a4f0e24293446f859611ba254c0710e710a161e48758850701d43ad40d781ee035a13cc19508fd035e00e8731003a20fc4478279003a240c04b807d0012000c11b876f065a11e41a784a905fa08f41e1802f06c60afc142828301ae12042974903801222a247ec2eb0aad09e600e883f003a223c0018763052209e247ac00f0c0923b60018123021605bc07848a98712240a449c48f1249223e00e8079002616da444c07100ea1f02437c07100ea1cba398c0710e61214e00985b2888b000c222485185ae01aa423c2b507651d3603a874c907f01d43a34279865609e2222c46f057e1112140c28d05120a0440f483b88de0afc40fc2cb0759203e03c87ac8f4301e43d047cf80f21f3a0eac1d5083d1be603886f8901b003c30d40d585d6035239ec01f0e791f6600e87628f9f01c43e847bb802e1eea3e5c01b0cc902a600f80a88de70bb417586f28f7f0bac22a47bb802a1d7a33dc67b0032005439a467b8cf6007432e476b8ed6006400a87908ed71ac400e86748e7b006400e86608e4b0bbc22a46f78dee203238cc013003a16da38bc3b909e91c5600d878a8e0f1d9c00e88508e0b0adc12847038276058a37cc0750f7d0f4e1e983468def00442ee46f380e21d02378c0130b710746084810d03a204aa377c51b10b11b8e00d87928d9f004434646c580361e82360c2ef0c351ad600d80110b691a6600787308d1b006c2db468b801e17d2337c011003e19ba342c0110cdf006c2d8465f860a119a27ec305049d03ee07d84fd0ded167636a800f0b39104617e841085ff098417e82fe859f05a409b404f86760a32024c049059e013a2b9c1db083d098e13185728cb7080c2ad464f8372041a205c01d0da9086610c821b026d06be01381af0816042a303c21b0219168e38c84090e2d0836025820d00990b8617d82e08b2f05440834149829208b22b9c2650b4115c603c81b902fd15be0db854c8adb01e40bf456b83c6237a2b2c1e10a15158e2b285630e491596175856489d309441e9c2ad07a60a321d4c33109d20ea22b4c30509b5159e19482da8acb0bc436b40fb803e03ea2b1c2eb05da1b72100c36b081902fe10080be8ac30b0c22544f3870e13ca2afc3cf0481018e01f8062899700ec265444f8076113a1d4c389075115761e1890c8a93009c2a4454180e21502208c36f08210bfe1b782fe875f01e41d7455b879e23b2285c3cf0a150b9619182fd05c915661e18195121a078423f45518462246a2a7c20303351536038817e8a970c24127454986da07040864541879206ec0bf453d87860f9a294c14701dd117e38b82af0e390fae1ab829b05e7090c1628288811b023417983eb08bd0f161e2891c898b0c0c262451980120d8a1fdc44307f50a2e1c3803b054a0a2a289c32904f9144615a827a839f0a8c225831a8387)) (q (ReplayFast.packedGroup 6 0x1a6a4a0c01d0ed9243e1c3890e89070e24241493d823209121c8c1e3072124de00785f2926b003c2fe4931801e176224bc10b021a043c0a88496925f155c222480f8036203a3d9c01b0f6524b620482e8892f122424b83d49257006c3d34929845204aa493c01b0f31249600a869c9237003c308484b8036212a48ac13b123d1de609f877892230cac1aa490d801e1662485c01b0f1d11de1478476920f006c3c84047808e04f21bec2cd06f9056e0ad83e480cf102403383f0920702f40c1433f82460cfa2b9c56108b9107e0dc8572820f1e6c20f40a583ae0292040c0710101040e1b2810b0206041a45fc199012d0aae155814704860b441d2482d8006096e1b3825a86270c4c20247fb8ac60c5a3f0c2ed06011d5e2fd800f0ed90fa6008801b0b7d0e7e10d84328227086c49241118226044445f4209877e0fa41f181db073e082411681ed077e1d5a1cfc93d070a0e7a187c2b7105906ee0dd830f0fc10ea622881b906da0ea23f0c56d079e0ebc200840506ca0f8212ec02904b9063e0c781930459026e15a809b03111de614a81168e830b4c121473b80560dbc084414d829a03ba213c02701950ed6199804105720a1a12dc26f04b50e861c382a107410e7612182d10739046e21383b48223044408d877885e30bc43a087e305da1fea178c9030e760bc43f0490385de0bac39a41138b72044c2d648a980ea10da447c073004e0f3c0db83a902fd20c615e802504b309b412c481b8712073a38cc2c50a6d0fa61df83e8824f104c1ab812707051bc61df881a891f15b41d4c0bd0ab50e4e01f82bb033d02f6086848f01790c7e01f83a88097012c1c9804c811b0c7c046454385760a2212dc8a904b50b8601084568517008c145822c854b008c14541f9854a20c20e3c2b10a8501fe03f801d0026240c0e385b306de00ac12e41c7838e0b8438c807f003a004c0fc8903086e16f417583010de216fa170c1c700fe07e411b8437079e0b820e3c04f111d01fe009801d120e16a417e8903121a071c118836f121601fc38c41c7803a004c481802b046e149c1ab835f038e1c64027800b007600e42da834d0b55071e1af801d002608dc29381c70b5601e400588e5007616442da815d1229243600e801305fa16cc00e801303f2240c26d85b9086a032c09a8023123e1642483c2fd120e1c64485c04f003a004c0fc8253086e16f2483c01d002607e44818027019616e417e830d09b616ca482c079086d240e00e80130b5e03dc0fc48ff807202da293c52711fe16c4006866491ff005400785808f0f1c6430a800f0f0d23f62d0800f0db1193600c85758aea003c326414d831a24920a5c14d038a052a477c36b06160972476c3c706160b8212bc26f06ce0c2c2b082568e7f035c49341718ac207120b6c16d02e210ca22cc36f067d06f616183ac81b711640de82230e7d02be05780db016912e626582a3055a12e246fc1b7026d0876113816881b7087406d40bd840602f23b4c0f301e205ec3b488cb8c0e061a449c02b06de042419f80f101de087c449447d833e0b144174425827e11f4212813085e70a8c17948bf8eba04643b34113822616ba047c1d9011d0ec61dc83b091530b0c138824290df0bd416544f5854e090a05fc389017d0ede136829b048504561e68114810306ec04043a1856e057427a812f076e0e82429c36d121d20ee1c2846086a30abc1a84839854220de1c3839c90630e1c1d14449856a1122417c2a1048520b60ae82149047048c1b4810690370e142184811879205fa207c3c3081d1e9604a873e8f3704840c680f08ed30d64080817e8a7b065429e4221879e01e410e82208ec3061c079465b8372196c228464f86da193a3adc31705c1107e20e8451032a107a2b9c3c90ae623723a6c0270e991d6610f821b0452089c0cd83c30305082e0f4839682f3082c4178179117d082e10588cb065e20c2105c32b065220e2051c2330145030e10580c28eaf0e1421941c18382009c0854181878606023a6c56f036e0d6408547438e861d34195832d114d1d36458832f113d1d0e41688250652208a0fac1f51036204c194881083eb07d4197832d10b91cfe01380868cf706c408242e3879e0b8a0d6c18d035a15b22a6c19501d90f6621e83d8835f06a40388027035e19ec2a646f385360bea378c3c903720db4202434b80e20d2a0e1c55b0386142a33dc1ab03b2021a110c221030515b61e7856c8a9b0d642a64669804e06dc08245bb800610de1e18195086d040e20983bd06da040c1ff4571824603c22b1c095010d15161ab84ea8597050416582468a6f0a8c12145278032004c00e857689af0b1448844a3846622a224dc36911d90ea61c483a885170db41454451878e15c20a9c233004a054a142c23111dd08ee119852681af001406540bf857e009406b40a78466029a04bc3bd0945013e027890d003a025a04fc0710fd1025e05f801d050a002404f809707121184027823b0979025e00e804f090203dc04b40bf809e08f42544097803a013c04b40b380e21cda027c01d009e02cc05f874c888b01d441b40b3817e007404f80b30712013c11e8792816702fc04f804f0012007c222845105da0bac3b0879b0166129c080855888a3002404f844508c2013c00e85570f391116222804f03c9111600e801f009e03dc3b0423b8606) (q (ReplayFast.packedGroup 6 0x13d20e5c75100f2194421b82fb03960b8a1c8c32f07210cf619e855e8afb215433145778afa256c2bb45dd8f761aba054c0a90f990dae427801f12810c2e4b0861c84af01fc2ee800f0e9502c603f80b083ab0dac185886f04ae0752328c66f0a1d193603f85ff001a1a722bac575002a00342c845a58ce616922cac64d0ca1133e36684cf0b291b36008800f0d99197632e88ed801e00542bc465d8b52003432e47558b8e003433c4675801a003c33a460f8c1e003c3c047538eaa0f543a948eb8ce6163400a85be8ce7003400786728d0f176c00686869133259400a8855801a16ba2b0c07f0ac11a6634c85c4909f242c42a4129825203c209ec13d01e517061fd85c08ac3187c007879082db05b410545298a5212340c882fe854f00ac1b7810d0212067408782a6805315840144789886e23b21fec07907f91da61ae83fe840306e410044058246101224bc02b092d1d7e3cd8768864f0f2419345e186de178239dc36d0e751d4603f890c8e7b0b444b7420b9276082a208c36d08211a4639e8690878308d41e0433f86d20cfa398c36d0ea107061b681c0873b0e141ce46e9865e11ba354c5a5001e1b7a345c617001e1e22252c0e7127a17d207ac0e7039e03d422ec93d0be50af649b876283471a2c3b24111857a117207ac0e701ea1cc400786e881eb1aa4252884f009e039c3af837101ea044447581a30ed9213e35484a5109e003c073832b0a1e03340d185fa894b039c25246e980e21712354c6a90dd209dc427c07509a11ba6073820e8d53039c4898859003a145c42746118b96160c17086108cc30c3441844f9860a13e427e4487890e2242059c01b016517963ca82850cd5091618183050fc9039e0738244890f0a1435443818bca226217ac6e70dd60fc437442cd86ce095c4b382f507020b3424344e98022007c3094337866e0e2408a43d3860a0f4a26fc30309d1073e3308389039e23e4287423f82b208fc26f81328cc323e42bec95b0afa198247cc91d0712073c33740e781ce23e22bbc01b002215da48ec0110036005c2bb45438546150a484c01712990c6e130852083fb07f4162831a897f00ec1f5433187960cc425f48fb802a1e5a1f1c40705ce0f8a45fc28f022d072613381c890fb01cc170484b83d208b2095c8dd03be04aa1c6c1b902160e344a94823877a104c46e45e18056178441684108ea3009c03884108e9f008c22b45e7801e17a2263c4c70bcd1cee208800510a5110615a844087330ca4066421388820e64109464f879a247210dc1f10452086c095864e817b01c41e68027036e02f4249411b82ba07ec0c482b502351a160078748878f0abc22041d5878e07522d5c2af068d13e613084f88a2707dc0f844d189a21a12269c51309a6159a268c011003616aa1c0c38109a223ea342c9310e8d186e117891c833725640f882290335185600d87508bdf0c8c2f74565830a15922f7c2fd0abd17961738208823b04740434201879208020dec1bd048515363cd84730a9917860dc83c906da116409581df07fd15ce20983bd06da06e41ff453f92762422208c3c90372240a175c2eb06010e66156841087070b9c18041d7873210f4147853e83470dac0018572824f0d9411784130346049c1c181d7012d14f618184d888e322fc11643fd879e06541fe41139046044c21a445f8bc2003c3a743ef8ada0fbc2854405832a0f0c1fec15b081d0f162f2800f0ea502f605e817e84d3099c13486a686eb117c15b82b511810a064a8887c82ef212c3c1402f83720f2401780030046060c2cc809d83c207ea017c09d0b9206e41e4836d02160ea4087861502ee060c0be83c5030a186401780e90c2e048c2f7417783720db40bb80bd102102760dc83c906da009c2b780bd08d900be16b807d050218441b7802b013a0ab401783150372125a04ec2810c2200ac1b783b90912125c0a8819d03721cec30e810f0aae0c1c04e83fb06ea0b9c30d861f080e14f42f783fd017e24542cc43fd90a2184a140c347060a0ab415782b70c261664011803f04660b741918281050e187c147832d022e177409f807511ca16020bbc075009e17740bb81e1000610141fe861e880b013c0b9893f03d21a142f782ff01e10ff619683530c3a0db41a4810c84b3045c23883d483ab0ff40ea8404805300a41868258809700ec025474185a220ba225c03b08961d04025444b8666112c265496f905e0eea4b6c3b90d6d1b0e4b586c30272219a4b5c13f02761a5a4b4c2f712cf09b40a042b9853a0e1c02082b90511150e01f85428a07140c34744e18992138429049658cc6003c2bf4963856e09324aec1e312b902b603880cf007a02b4061817a8a8b010419985448f9b172400887cc92c3003c3c7490d921a1b424afc07f0b92003c39a495d865a10ba4adc015002e00342d649598306080c0bf4957801e1eaa32bc00d0cad19462cc800d0ca12556007863c8f971d7400b86628f7700543c746918f761f2c34842ff824208b2153c52105fe0fc2028c2a700a10efe1df83e492a70bdc0a04951910e0ca443f40e9827603a24a7c4430761253600d866683b7076c0cd4909831e082a47bc90909be23da4a5c303069d252601180bc9207240c0bf432584660c921fbc40907ed082e1058395035208b24a3c26d0a6d15f6007857c928b005434b4943802a) (ReplayFast.packedGroup 6 0x218c41f84d08147083c03a80a304da00ac2428296814701d4107802b014509460db88df02d208643ac817a83eb083c1708313009e094443184d103ea21340f185e106a62182128c007057e0942189c02b0822054c431886109a207d423742e180560892162c385079a100a15dc07501450ae6150839c853b0bdc123429b801e13dc07a876684bf217c49e88428437010410d425189ae0eb211fc01d10ad083e020820e843719442bb8947041d063e114818e835709c427a418f8356063a10ac369111d083600580370d2107f618b855e83b706dc0e7c09d0ab506be4478027036e151406c81af0ac5067e11a825e831f063c24f416b870e05aa0bfc233007e239a0a5c3650466243a020c0410ca103f6228865b06da06e443781db01c5033e1b4864e817706dc06781af0f4900ce019824c8083145c02040ad80460ed202bc02300ad010602082bc806700cc02d405182fe060a020c051049201042bb82710a6d01460e78275049202b405d80510aee14dc13080fc825724d43b740fd834613f434c40bb839e15dc29b82610346116c3ab408188260ffa028c365064e150404084170826153a020c1cf00a2010425780ba81f3001c23e40bb90da1d941c484a303fa2512020c0510082073c09580fd017601c40a5844312ba03e20a5c76510261f3c0f1830906a6005412883230d2e0ab426540fd884203f40a5803f08860e844ae86ec829700fc1d086fc825721942788814817702ec181844312ba1d1c38281550dda205c0118457053502ee4338813061e1bf40b1802308ae25aa028c041039e01440a583c906da06e405d80030256042a05dc1b906da02ec4088483083d052e43c876d079a0e240a5851903fa250a0a5c86b0eda052c0b889428297206c43888750eda1a6c09f814b0a7e21da0a5c355022e247c191828f071e1c02028c041039e1084028873106da06e405d8003021a05440a581ff01f1052e0ff8812817706e41e489590436060a028c81910d61db419681e305b60b9c05d89010d3501060e78075066e014410a804110e621b429e85fc80a30f24398836d03720c4a020c499008201d40e7823f07860144279819f06460ab424e85f508860d1c21785c503c21242028c1cf008208fc14d82a30a6e0b14169820d0296014214dc3c30536099c22d824f0d86219c184812f07aa1f440a8810f0cd10a6e2fa830305b20f8c174423f847e0a1e39e8838847f0a1c11f85ac850f099c22d886701ba21a211fc5f90a1a17d210ac871014e1c041fe85fa839f04642bb40fd867613ca056c4f7015a117442f40ad89ee073c05684a5015a122427b40f989f21ef2056c4f701f208fc42d87070bee01d410a86ff02b203f40ce88e303060f2443882b905c202b210ac1cf10e60adc0ac821511ee0f24438423f847e24f42f8423f80ea073c49e85fd047e0f241e185fb0bf20c0c496415f8666010414d828681f313dc07c843110b903e607c8859094217c408c800d0d250466151844a81f313dc14e850510ca046437e815f01f217d208cc8650bea099c08c839307aa219a14ec43109ed0a261c3803f05760a7414444a5902a15ac4394489839e24f42ec856b0bf910c603c83cf047d0a1e15d828687fb099c4b143f186520d4a186c4850aed0bee01481a3002200a434642df8272247a166c2ed0acd03260648690852f1d8c00a869485230a5c08b4217894a039c43241a786de0d32039c4c90aca04ca014c029034e01cc330802505f5069e014802511de0c3403c8029004a115c475830d076e0f3c03c82cd07e20b2c10b82df07de0644339818505ce21bc0d387f109921fd20d3c2cb05ce2154014802508ae069c41882fd0521085e18680790052009422b88eb061a0b7c03c8029004a085c22b848911da138a16fc3cf061a0b2c1fe8357005220c416f843089c71d14374872e89130f3c03c830d059a0fc416583fd06ae0fbc0c8867300520094437845710620bf416f84311132069c148c291002a00342e043fd818600a21f8c0790052009418683b588ae15da148c291001e19b41f88670861b00a4012807905f708c44728526857308e449e87d2853f0fec31b42918b160fc42c4425d8c06003c3ba4257802a25920eac77b0397003c30441578d0a176a09ec291022d044608784e281870094088407780361eda014c6cd00520edc0ab8077061a030a03bc077027a00a41db82568187030c1d783fd05f5055e01483b700f21e24366413d827a00a41db8750827b00a409e83b7107e158209ec3310051030e186836704b902be05782151166122445b40af916a122445c40778052010403b83b506661b3415c829f015e030c09e40298396167436681cb109e00a40ab886f07de075416587f5030a1fdc16682e709921fc20abc84f0396055c0ea87ba82af213c16686cd109e01e41e783ef032219cc0e5886f05960b9c1f7818502ae215644684c91115213e0e587d980fe1f36309800f0f091b3632881cb0d9a0edc15e46cd8ca20edc36647bb8c6a003c3d346cd83961ad21a4c333008213aa153c349054d15d620d837e88b3004431b42e388b224a40b4426d8fb221320e5c26d039601e41e782e300520fbc0c885750cba0754475867302ae2262339c36f0056240c44981b105fd0b8e0e5857684db072c293419b8e8a006c3ea417f833605fa0e5c1cb04da))))) (q (q (q (ReplayFast.packedGroup 6 0x2a6107802f01ea00bc016804f00ea083c0618023017a02cc183855705ba0b9c19180d509a202a423388c3112204ec0bc40d5800e0e2427540bd805e00b40278075041e030c1b484a309a205dc00884d50c4102a64668851118100b6017820f005a030c29f83850046104405380a9017a035400b801f04dd035618382dd06460454268832b002e231435982530e9e121a05ec3cd0fd21fb400b867d08661d3c0f787dd01aa1342054c01701fd00b601780230822083c06180a7015202f4268801701fe00b43718467060e038413740ff80fa007c0088610817b030c01780230822029c245802d041e008c20880f500460c1c08f402d8fd21fbc01687ea8153029c01780230186083c29f80a909a2085c46188d112221e62054c0c3004605b41af84fe805f02f4107802f0186002441d804f00ea01c407f84d10212045c05487e4822f197c274410980ea134400480cf107601c4257821a81ff013c07c890b070a001c26f40a9827a0c0203bc36d004606e408581e90ed2077c145402f80ee02f40278075041e030c05480ff09a20424008802f121504260388023022e04240dc810d02a2114c27c84d50fe5045e1b6810989f213543fb40ff8012001c1c4885307a6054a054c07500e20c0c05484d105b20b9c0d184f9048e135414787f1022e1fca054c0710186128c1c4800701fe0f4c05440ff800e0faa03bc0c3017a0da4251807509a20f34027820f0046049403b8109054a06e4085810d021e03fc0c280e903361e2c007802e833706e41b4838d07fd042613b87ba80ef01d4268857300ee0dac09d849506d2128c108810902de1eec1df837b08ee090a092c0c306d2128c03a84d100e20c0c0088467009e184c27c85cc81ff0f3407f8125109605f205ec20f0186066c053802308220e140b681ff017a0b14268821b84720c1427e84550cbe09841738141043508e613b87f6817b008c20880bd06b6005c00888e9006e16320ffc0230606116c18082dd04c20b9c191814103fe13440d1c46709d1066e0118411041e030c05381a3003e005c0cd821782760f3411c81e1025e0e5c0a8818501d2043c491810883ff13fc1af81148347006c00880df0b69066e363874f116d05b601183cd06d205b448141178276045a0bcc8bf048d054e00d84bc827b0b9c10482f081c3234c467813b0279033600886308187033406185070345033606182fb0186049c07080cd00ea13443d9851b00360d443d040e1819a030c1c981270f660384381880e81c3033406180750c2a049a061c65101c20dbc06140e1819a013c0bc8177019a03840bc8023009e01d4038820f09a2054c1b681b9021a05440ff890682a7013c0a98245069d05e60bc84d301c21ad41074179819a03840bc807509aa13420bcc45910c50386066820f009e05e410b80e10d2201d4038819b04da0714156834712bd09b602781e304721c520cdc04f0ded05e6066817903360a342a189010a6e0d5c1ae826d05ce11e44978888851b066c0d2c909041d066e066839302f2008c0cd8543120214dc1ab835d04c209b417384fd08f20c04146419b841e01d40cd832d03c60d4c11c81a506da06e4086815103fd066e27c807100ea005c33b4179841e08fc066819b02f109b601181b911ba042c0ef83f4833714dc130807109fa066a0bcc0cd00e213e40bc8682847304ec0984217809e241a0bcc0150a5d0566087874c82a7227413b88a6824f010442c40cd819a049c0ac87650492005c2f24127819a054c09384d102b2008c208836f069a1e9c27887a882b3006c051412785c2033611c82170dde029c10b820f04da0334268817903c6049c1a9879c824f078c0ac812703c60b341a9826f8d7a1d3c44d412786a6231a066c26d014e085c10780bb019a1e743c983990e6d03361378329024e033414bc00f0c55049e16687dd0e9e049a137c8c70fd2155c17688910e9e005c359426d842e083c11fc01b0f3d085e10b82398046104210bc0a7042e08e426880410d8a0d443d94239814e085c020823904ee134211cc45f1256252c22c421b91b2136c4524217807a008c0fac00b045e19420b5c23302d5069641e86c711b6056609c8162824f005c33e40f580361e72051c0a30052083a051c65103ea083c0d280a3108a049c10b40a3841e06940fa8239014613dc10d81270aee133c0ac80f5053617da0acc2b502b209fc191832b00ba134406281ef11fd049e137812712d1086e10d82bc834b08fc0fa84f702b21d5c0d28698847f068c11c821b041e0af403e8297099e11242684239834608fc1078367004a08c427f84d103ea086c26a823884bf0c54418423f8186083a11cc25f0be507d610d820f0bc207d40d1823909a20af41958189099d08e60158075061907d60fa821b10ba028c107836f079a186c433802b00d621aa0fac21b03ea134426a82bc82570f342a840a3834604ac051823f047209b4424880b107e1bd211cc0a3047e13dc189823900ea1d5c1e488f7099d0c4e10782978d3211942bb423f814608fc268812b0ad613da136c56b09a108fe1078225804a0892051c20f01460a5c1368075005610443ab807504a200ac1898307047e0fc41fd81e1033a05ec09b875902d108fe3b7830d047d0c4e37084410fa90a5e051820f03ea09b6268802b034d07d6170820e814707d4051821b0df6) (ReplayFast.packedGroup 6 0x8bc13982c1041216643858205055e12c2104c22f04e60b0413184b1055e102a0f3c6750b4d03fe07f820903ce016a0eec3cf028701e40704127824e195207fc20901fe016c3cd820302130da409185750836041e16883de81ff082402d81070286016c3a883ef030a0b2c173820303da00a407f805b0ea20fbc16582e7030a00a410181ed03ba04241ee8213042209843948243105e0a3c38e837504f5084e02d875107de0b2c17381850052080c0f681dd02120f74108872901420dd4126421189921aa2104c19b08d5081e482805a840b0994133870e840721bc3a84201836e103a0f6c3450db907a60f681e905fd07fe0f0850b0ab606140ce851508460fda0eec1dd005212b20eec1dd0a2e1d420f3c79b075206e422885bb0ab6044c20f41dd866216720ecc79b03cd051607880f3028a0bfa06ac1dd0129021e043809503b203520fec0cd0a4d07760ec81dd01e107be17f80ee83cf11cc1d540fb879a03ec249856f04060bfa0efc197086e065424d81df127e1d841df855d037210720efc19501e610dc24d83c31152065c0e881db883a0f920e8c5bb03720db42ae810d040a24620ccc19708e603bc079819905fd034e07380d2834f069c30441cf8d3e00543b941cd839a0aac2bf80150b5d0736155800f0af9071607981ed030d06ce00785c6835f1a840068604834f003435241a381ca006c3e5419b81ce03dc05140d381ee0102044c02112b2060c044829901a607c2040c365010106261c3834882ef039c07b820e80db0614036404d80760a8c29b82d3009904a61de8177025105e600c86b282ef10541f24171801a16e206ac1dd01d901b617383dc80970354151806d009505b60f681b5127103ee0f681b308d9019603280fa82cb2314177879282a716cc0068666829718840078792815300540544127802a1b5208fc11f002a049a08fc11f0ce104f614a842504f904ee0c881e6827300540078582826f1adc26486bc824f00342de41258f720054364411f801e162a042c0850b01046e03f891b0f05045e014831706790456014875a82131cb4264872a81ff168c1ed40fd8da6151c3cc4065801e0034335406386520d52012c025057e018c032822302c903ee2c380150b6d03d6009858281b3245c07740cd838a0b2422740c987120bca063c659001a1682061c79b040102f61b7849680d301a42b640bb8052097a037c06f017502b6016884481570b5402d402d805a016a04fc30909b1016e051805b099d01a61d783e10801016e04f805b00d202b405582fd0e0902b602d8069066a02f404f80c7015a0f3c03c80e10fee0c3c3fc40ad8052030a055c1b70ab6157c055834a80d3016c063805b017a027c05684d100d2076c00f80cd00360362034c09f015a016c05e8069003e0f3c03c801b019203662848738815b016c05e809f0662076c00f80ad0f8e0c3c3e440ad815a033641f87e6815b046405080ad123d032607087de817b016c05e80c78372073a05ec09f017a0c241f440bd8e0a027a050c2a10e8220da04fc05b017a027c08d80a0817b02840ae84750311028600f80a100b601e401480bd018e1fa205ec05b00f200a405e87dd018f223c0db808c817b016c0148119017a0b7c33e40bd80f206ba050c05b0052028405e889101fa231a05ec05b005209ac08c89088143016c05080290dc60fb403e8029017a030e19981fc817b00a406c80170022177c06380bd03c60574221852b0a5a087448c40bd8052227408c86be814300a419886e2813b167c00786d680b7007c02d408d86b202740c1405b80b619ba042c2690d59016e02d86cf099e021404686b50e6203d2046c085011a052c143408d810a06e4008808d10460332046c731056e05741a383b30ba20ee42e940858022006c2df83030e09020e0e4872080d30574103849280b7006c041878300361e5400d86d300362424042879302ba0ad40c4827b0656247c147805b00d21342042c0111212166c0b880c28107020c07d850700560214046801b09d2084c3c8408d8576006c37b883f0f2102161b784a3005608c400d8785069a134403a80c88107133c367802b04b617841b780110036005c07f80bd033a020c01585e1010a028404685d708821732050c6350882192a046c02b06de0c1c14f8213069a163c2688283090902164a382bb0b1e15e42c680a10af5020e1e6861b002e004412d81090036021404185cd0a8e174a042c9150c8d020e18382d907f2021404182dd018e07341a184d1011a01d424284090b1104264a384830b1215e42c682b30b1503fe038825081eb004400d86cf0b5616a2074c2b108c60b9413f40e191c20b9447840d586661c6426540cd84e2254a061c9150c4d02fe087831a817b0b8c09b40b386d20f02056c139027619fa054c00f0b09027e014823e80ef003c3d7402d818601dc1c2812b005901de328802d05f600b4056882d0186028c1b780bf004601d426881d1034e0544097813b019900be3ca800f0c4500b601686cf024d00b6061802f005a002403b883b009e027c222889b0726231c19588f30739027e03a809f060e02a41c984d10166119c3c98321118902ce26182088153013c3c183210702155a04fc04f00e222243ee839309aa027a03bc02d001200bc10780c3079a008c054836d0372214c03b810b02fa043c0c280e9124d)) (q (ReplayFast.packedGroup 6 0x2d403081b10ab102d6001807700f200b4023802f009e01c405a87350fca1f8c178830106aa1f74195832d06de1f3425187e6816b02d4001807700f200b4023802f009e0c2a05ac02f060e013c16c834f05ba119c19180b702ea05cc05a87910f0a0e2421d40b780f201dc016802f009e03cc07887cd026a04c40f080b50f220f3406340b5801e1b0203dc07900ee00b4093806080ef01dc0cd847b033602d403d8480816b066c03881b300f701ec049c4f9005d01ee03b802f009e066c0388075103a1dc43eb887b060a06740cc892480ef01dc0cd889880ef066c05880770336251c12e84d5005d01de0cd807502ad00be0cd8079005e181403c8522805f01e4001802d008e00bc4aa87b080c301e4016819501e60f0c00180470f36032c116818702b60de2017c02f00f21e1a02cc13500c100be03c802d0006032c0ef802f00ee043c02c407780f200b400180ef01e204d40b78061892a041202cc0590c72148431d405980f201dc2908956805f000c03c802d008e032c3cd841d00e2077c1308141037a0b9c049831100f215540388079005e099c31d85cf0b6e1024264830900f6147a023c08b0372035a012c8851106110c012813f0d3a10dc03e843d085610a40f081e3025a0c8c40e8039016e12d4299800b00c2059a012c88508861084441818100fa10f448f816308d620742158429007a078419180b7016a016406887d70a62070c023887f0502009418383190a7506060ca809103010676233825c833300ec12a83d30712221a0cbc0f70161063e17382da815b02b4014884082db008c02d416b901a1e3202bc05700b505a6107817708d1054e07b81cc827304e40a940dd88e607ba034c0690efe05a4014877310de01f406e873300da1e04198831d055e0972034c191035a05ac116886f00fa00a43b98079036a05b4034878105fa01b4470877b014209720b5c5af0356003433141698ef60aac2be40e1844e08ac0c8876081bb037412e83cf00e203a4235887d0af9037606e878103761dfc050877b087a110c187842b08d6067c0f1874881bb0374198825c81bb0f3c03880e0818711341bf40ab8fe2099c2e6409d89de13da047c071031d020e4a4805a80fb1df4007860a80db0fbc03682ca806b030c256808300b600d4045807d0ae20372045c79b06da0f240dc881102fa000c46580f280fb030c2568083060a00d402d879b00fa0f0c07682d905ce10741f3407d860a016c2b881ed05b2094c173824f04c20504102403580b60654041807d011e030c256814f063202742cf86d70e4e037404583090156048c25b84e7006a093a0a7c1950426107a04ec09d03d903762cf8721013e1c9a06bc42d032a107a04ec7bf09f21c943684083818612b4041805b013a06c406b80270e6201c4216820103da05a439187270b3e1c8413380dc81af02740d8805b029e05ac1b685bb0c0e157204ec05b0f36035c04e816b032a1d842ae416b80b6084c1e4836d0f36103204ec0d7018612b402d814f004e01c4216820103da02740b4c6a9060614342c884d90db1053e06184ad00b61b942c986eb0606053c07881230a7a1b9a06bc0c3095a016c0dc81b70dca1bac18180d7029f06540f681550d95035e0dc81b7033a016c078812305ea0f0c0ad40c380b6035c061814f03da1d4402d802b037a224c12d8261021e0824354414f818604ae3cd83c3032a03b40ed40c380561044061807502d103b624d843681af00ac1b7808300b603b406180d70e4e1c8c03584a30e35035e02d808301da030c01580d70256020c1c486d50db601ac36f40d7810603b406b81ec81db016c0ca893f01da053c0dc82ce829f06541e684a703d2056c2ae40ed832a24fc1a08123093603b4260814e81af016c44981e9088e0d52061c2130185031e0be81010945020e0b58083018e035a041c083040607b20b5c08303da016c0cc81278432040e0d8855c819f103c20281b10a99031e124808303da016c0cb80c706da05ac08180cf024e167c39081c90e3505a60ca81d101e5049e063808303da016c093836d02d60aac0cb81e70207048c23881bf0205049e04181ed018e0db40b5807f0e260f1c38540c780b6031c1558750818f031c10d85950542131447540c7824e019406f88ea810703fc02d821705560844143812700b6085c0b48249019e08441558083018e0f1c0e485a68423016c0b482170556084c050812700ca037c10841e7824e079c041c0830b3d079e26981e6842f05a402d8595019a051c21a807f0b321c2c0e4870e82d3085c06b8169058e016c10f8893044612342ca4223814a0e9210fc2c3103d085e06b805b0056032c15580c700b6085c01580cb07a20a1c449810f037a0984014852101861cb439384d30e3d086e32b859e842f08c41b7864e82d300ac02d833f0872087c0b442138f36126c0dc83c91022044c0c14205840a1662104c52111f902fe0de80bf1125033e06780d780b6035c38482ab0ca600342cd40d7846e1d42067c20900fe035c386822f019e1c8410982870e35084e0e4859e81af035c388821180b60aac2d240d780b6084406b80ce84230c0c108870f09b21662108c05b055608440f6839d05721bc4147832304fa049a108c3030706091c0a082a104c20844280871c842310241258293074e0dca104c38500b611841b6823b01ae) (ReplayFast.packedGroup 6 0xda4091873f086a0e6c2ba401b83ba00460cd83cf0052006c0bf808f003a062409d86210a520044051401d803605fc11a801d00b605b408e81108113022405683cf0156040c02881a90362030e0a481f8811305b402d83cf015606dc0448050803b023c0bf801b015a033c066801d02060d5c447408f803605fc05683cf04ea030c29481470276040c1d5888e811302b41e780ab005215bc0db8089011e064c2ad8131044207c2061c235003605b40bf80c300b5040e055811680af040c02b4137826e1aea0b9c3cf027608b2081c3cf020604ee0f5807882070f3c09d879b01b902b61d48451029e05b200ec029118a0f3c05588c90e7e040c46088c708120ba40ff85ef06a5006e014877305ae007400d80ac803b00a43b98173055600740b141778c6a18cc270862e82a700a416b8177015902ae05581530052083c073809c8157061c0a980aa8317034c3ae40ab80b601ee0b6807a813f02ac3d385b5013e1e8a0a9c18702a60f2c0c381990c35061e0c58385030e0f2c11a8363033302040ec418b832e061e05180e709da05ee02d816d02f501ee03d857680670adc0ae8032830701fc3454181856e127438b861882e312ec00a817082c30584116417f805204e20bec13f052105ee11a811082eb00a43b9802907ad05ce01481ce82df13742f6416784ba0c7c30741658046030a0b1c029033621ea0adc19b09d901e60d8807882af04e40a2c06509f2197200fc5d1003e174a084c02900c9041e117800a817b18bc05e863080ef25b435c4025821201dc22681068007000c012405580060152098c0030ff5021e0018086825b000c10040cf8006033a028c00300a102260018088822b000c08a408d80060232074c00301d104ae00181f4824f000c0bf411d80061d3a088c00304190416001853e8207000c39d40f980060472070c0031205036e001895881af000c10540d18006036a064c0030ebd031e00184368187000c47240b780060a12053c003014d02d600183948127000c2604081800624ea03dc00308ad002e001800a80f3000c0c1407782420da406140758d0e0cac0d7407180060c92030c3bd0101016607b825c806b03fc01a404f80061332023c00302f500be01687ab0f5a007e0de81111125002600f8040800f12bc3bf400380ea01e40018077005a032c00383c5001200bc023830700f201dc016805901e2043c003804f00ea02dc030807105ce05041308521098d01c601780090aae011a030c1a105b1011e03c8077005a0164078810f0012001c0018047019600bc027807100ea1be43e185c300c204ac3e240618a4214f413081bd0f81016603c8077005a001c00180cb00ea0f1403c8077005a06540c28009000e00bc027807500b220a40d084c880b301dc03c802d02de000c030805901dd018603b8079005a06540c28009000e01d408784e1098d0026003800300ee01e4016804700ea179c13c4007800601dc03c802d008e032c03880b5001201843fe800701e603c409a810f00f6051412c880080f701ec003c07900ee00b40018047001201c403084bd016a00bc0038195100a13541aa87f7065a005440480c90d01018603c8077005a1e6c03089330126054403c8077005a062c079409380c2002403c8077005a01c4049816f06821972049c079005a1e6c001822d021a0644070835902f9018600480b500ee000c03881b1018e018408684bf0cb90186004807100f201dc01680030196018405b8093036200bc023879b083a05441dd813303c6201c401852f0ffe05541dc840907620fcc29a40c7801201c4030802f016a031c0a884d50266078c3fc40c780f60614004807100ee000c05b802f016a19ec06884d50fe9024e03c8077005a01c400480b50556197203dc07b00ee06c40018079005a03cc0be813506b21254086407b80ee01e401681e102e611fa030c07900ee00b4063807b0206018203dc07b00e2002405a802f012612bc3f64093879a01e403b802d0f36000c049818502de064411680d1021604141ab839e81a3002405a807900ee00b400180cb00e2043c2708552812701dc05a80c700f200b41e6802f01e205f408084d50125031e03c802d0f3605cc0e24093801201c425185cd001e12a203dc07900ee00b400180cb00e2002401780b5112606f403d83b7021e098426a87f50a421fc2004c0b500f201dc01680b701260dbc44981bd021e09840638009001e034429080d70c920f3430d83d50c89035e06384f1005d034603c8077005a0024007802f018e0c1c05b8003019619040aa802e801300bc0638077016a024c0de826100f200b4449810f06de02dc00180cb001203441db84d50f45034629084f107aa1ee432787b4818f024c063807700f200b405a8003008e00bc26a87a7128e23aa063c02f000601dc03c802d008e024c05a8893021e06f413080cb001e190c26a83d50c6a03e43234093816e02d40178093060e031c257802f016a035c06880b5005e0b6426a812701f20592093c0b505ce05041308247051e01e403b802d0006032c00a879706ee1e6206bc0070192135446281550f25031e0178093060e02dc06380d7069e055446a40d7869e1e7a068c6bb02aa199a063c02f095e02d2049c00300ee01e4016804701260a5c3ce4093812602d205bc00300ee01e40168047025502d603b8079005a))) (q (q (ReplayFast.packedGroup 6 0xb40b74011802e066c009801b0022005c00980190c421e6c315802306e2031c31484190812007403785df122216ca00ec0030c560c642e5830708ce12cc27f85de8033005c00980190c6a031c319830105de16d200cc0230022005c00c801d0bd201bc01e85d5020e15a430e401d89aa08f430e401981be005a008c003002e066c0098019005a18343008011000600b400e825c8033005c0cd80130032006e12e8601003617fc00ec01d004216ac2e3401d820e00f413b85da8037183417580c700f9006600b80130046006406586248033008c00c80cb0c85006606f8023019618ba00bc0030336004c30286230c5a000c31e8003055e00b413f851d0b9e01bc0db85e3065e18fc04080fb029a02d2009c07f0336004c05385fe8027029c3008003014e181401f823311d213e42e340118b5e1f842ff4009800600b40a7808a8007005c00e855b0ada000c1b4801a80070f3c00c800301a6050c12e4003833600742ad81e103f600742b6800310de06540ad400388d60cc400e83cf00fa000c058815f00a1000e23580090662183c00e856d030a005c0088013110600a400140138662183c008804b00da069a004c3310c1e006400e856d0ab607840098053009e110c215843d00fa0654004405380221822027c01d0ada061400b860d0053183c1b280e300c2101c1ec807c803b00a4027801d02b5013e00c80290082039c00b81ab003200a4020801d034500a600e8029006f03dc44c4029802e06ac0cb801d802e0044056802900b600dc06b801d00aa02ca00ec04f003900de0d881a9045a064c01b804f815a06a420d801706d2014a01bc1a9036208b40c9801d815a005c10a80368033013c00b801906d20072027c019015a006400b802900b6004402780b3020a0156053838a809f005c00c81a906d2106c0278053802e09c41be8242809f0064014817a806f0f3c08a4029802e03b4012401d8ab615b400dc083031a044a00cc43102e9005e0148017033611ec00b803701fe02b400c801b05960b9c1f7818510de0044014801d026e0464029804f11a2151c46240538032006c014801707de061443780ad05960b9c00e8137023200dc07f8011119a151c460404f8032006c014801707de061443780ad05960b9c00e8137023200dc07f80110992234c2a388c6803b00440148017003202b401b80ff00360b2c17383ef030a007402784c900a6234a027c0110052005c00c886f009e234201bc01b002a00da029c13f002e006400d83ef030a0b2c1738029015a00740eb84c9002a235a00ec02911f5006e0cd8029002e006c2348152803700a400b80190222069200cc07f0052006c00c8017046a225400e816501fd007601480ad1136004444b805302ba016c4a780151139006600b80110052007407f8019112e013c35340198052006c0568017003a03fc00880190d6e01dc35c86bd02ba253c35f8331108e1aca027c13f123d007600b8011005200740278895112e2274353831f0ef22242027c017003200a407a401d803608d40538055003602b400b8029009e007444d88210dd2224200ec017005200741978178809f0044014804f003a078c1a988d30d7a1394463401d802200a400e404f913611bc410401d906620d40be86888037005c0b180290336079200bc3cf002e006c02d8015002e02b400d807f00220074437804e803b006c03f801d0022013e07f815d056e02ba00ec01b05960b9c00e80ff11d605c40ae830f00e6049200ec0170036016c008823501fe1e6c08c815d071604cc1b181e1011a01e408080d88037005c00d801d00f600de05683cf004608d43cd80a700aa0fbc04a819102c2045c33481f705fd007600d8017002a01ea00dc017046a0594293401781a602c400d8011003a034c00b83ef00d200dc307806d039500de1e7842102ce23c404c8323051e090412182fd09550076069807f002e0f4423582b702ba00441d9824d123e098400e88830a12050412186f304b900760e3813f0772097444085370d45006e06984ef0081005e0cd807d10de02c200ac79b0102024c11640118022005405680cf002e21bc34840178022005405680cf040e008c01b812a802b004443780c702b500460cd83cf015600440568015003609740c480cd009e01440da80c2802b0044056819b01d2004405680a103361932008c19b0112004402b80e8802301fc00a808903360044055801d002e040a027c229045607c40274017879e15bc27d8016803b183c12e83511039005e1e780ab036e009c06d85130ab5005604783cf0156005400b81b7004e15bc06d855b003a06340b981f1012a07da00bc08f0cba23ac04480170022006c054809f0a9500760b683cf015615b42ad8051091e07ac0f983aa802f00541e78017011e15da00bc79b00390056047801507de066c12b8068802b066c04785030336004400b868f002a062a047c19b011e0aac04e8111823a016a047c0890336023c074c01b04b9023e03f8089011e03fc11a8164811f00441e7808f01d22292047c011079e02ac074830f114d022603f819b002202ac050808f022203fc09180890c1e0c3c442412381fe028400880ab0d5e0c3c35841118142066c08880a10336033404484ec811f010c03f8289011d0446053864c811f03fc00880ab01421dac18785dc811306240668088803b) (ReplayFast.packedGroup 5 0x4d40528597025d0026001801d005a03c400880f28003000c0148261001a00e400e80250002043408e802d0042042c04a80f902a2043c065803b0556002400a80c9006a06140138003003a00b4099802b005e003c00f809b0bd617a41cc85e2805f000c3a984d5005d00ae05e845f001e078c3d44027804e004a014c003001a00740128001023a00b4085810f019600ec0de8243002601140798185001200d4013c509006605da012c00d023a007404680348043000c016811d087e04d4097815d00690036001801d005a0034009833f0012042408f8171004223aa006c0030046000c00e802d0cba01940138427020e05c408f802111d60db40e08549001a054417f812f026a021c02f821c8043000c01684af017e004a00ec003045e00740b281b70042055a011c4f900c9008600e81b7001202ea00ec003005a00744498121036200d41168191124203ca00ec1b70006004c01681b1002e0512008c13501d60244023400d81aa0342002c07f0a1e0074010800d001200140088023004a186430e85c910a20e6430f4025804600440028009001a003c3c5878f0e6a21441cc8790804700440028009001a00ac0118013006a0914231401180061e1a002c00300120034013812d002222ac45688af00d622c41c8813d104a00143554011884e1a2c004812d001a004445d878f0012018c48888bd091620aa008c12d02d606dc013800d00221e2c4288791072204f43a58665000b00140e940118a1a0bbc00984c9054e06140f08046801b000c00d8009001a227c4528785002204b445180290a1a004a008c0030f0a227c3ef830702aa031c451400d801a004c0158024801b000c124801b001208cc008800d006600d40b280850d5e116c35540118492002430b8011030200d2012c0710a4d00862878021004900a600182f900121e6c20e802b06de229445188a10f0a0bbc20482d9099214e4183818507e6019c0ac87de804b07f43ec4021803a143c0128003004220940048029115e1ba445840258a1e00740128435028e149a012c50f003a0024063802502d500a63cd808101260372012c01500060084293848d030a00a413a874303060b6c17785b10f221e3c29e81e3004900a60d08827099220aa012c2a7002500860108526801708c4015800a8043051c294813b06ba0aa41d1401d832e143a00cc67909722404191818e8027000c009802d02d1004e0098138800b0d6c1b08005002e06c407040178f3624cc1a040138236004c0a58019002d006e06380090049006608e82ab01fa003c31385470b35005e07b877301ee0f5a009c0c70236000c09c82a305390046001819b0022)) (q (ReplayFast.packedGroup 3 0x2484077400d800a0004018804c8017025c09440098006004c005800d000a028c29b826101ee000427e88f5001100360018005014603dc0008043024e00643ed400b800a0004051812701ee1d5400180230009001e0518007002600141db80c7000a002c123800305ed002e002800700260a3c00180f70002016413e800b08d6089405b80748017000428880588013000c07b80010eed001e00180050002010407b852501ee000400384af0c19001e07b8001001e001a000c003005a031c001802d0002002c0098025001a047400e8017002a00d400d822700120044024804d01820ce40f580b902ba031415b805c8023) (q (ReplayFast.packedGroup 2 0x2001c005000600b2002c0e500030014051800b014603dc0028001001a004c05b846b0556001c02c85470011003600280a30002001c28b80588017000401b4007800a0edc0034009814603dc002800103a9001e00380a301ee00140008898800f000c05180f7000a0004004846b000e0a8c14e800b001a) (ReplayFast.packedGroup 0 0xcd800309de))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17934 : (runProg 6 (evenMask 217) (s17934,get4 s17934 0) p17934).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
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
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [15] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6171 := (m.poolC false [9, 10] [63] 0 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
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
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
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
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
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
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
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
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h55 h57 h68 h74 h85 h88 h89 h104 h114 h119 h126 h127
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u40 := (R u104 Z2030 104)
  have u48 := Z2454
  have u112 := Z2455
  have u111 := (R u112 (R u104 Z2474 104) 112)
  have u110 := (R u112 (R u104 Z2478 104) 112)
  have u108 := (R u112 (R u104 Z2481 104) 112)
  have u128 := (R u112 (R u104 Z2484 104) 112)
  have u80 := (R u112 (R u104 Z2485 104) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u55 (R u49 (R u21 Z2694 21) 49) 55)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u135 := (R Z3384 u196 196)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s17934 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z7390,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u32 Z1535 32),(R Z3048 u127 127),(R Z6809 u68 68)⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z7591,(R (R (R Z534 u3 3) u9 9) u139 139),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,Z1899,Z3620,Z6930⟩,⟨Z971,Z2201,Z4983,Z7093⟩,⟨(R u89 (R Z1305 u81 81) 89),(R Z2677 u114 114),(R Z6721 u68 68),(R Z7226 u74 74)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z7444,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u96 Z1604 96),Z3105,(R Z6848 u68 68)⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z7742,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,Z1956,Z3875,Z6964⟩,⟨Z1017,(R u48 Z2259 48),(R Z5049 u126 126),Z7152⟩,⟨Z1370,(R Z2783 u114 114),(R Z6742 u68 68),(R Z7265 u74 74)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z7492,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1759 u114 114),Z3184,(R Z6871 u68 68)⟩,⟨⟨(R (R (R Z720 u74 74) u80 80) u110 110),Z7770,(R (R (R Z720 u74 74) u80 80) u110 110),(R (R (R Z720 u74 74) u80 80) u110 110)⟩,(R (R Z2029 u111 111) u119 119),Z4913,Z7016⟩,⟨Z1121,(R Z2347 u111 111),Z6029,(R Z7185 u74 74)⟩,⟨Z1406,(R u113 Z2927 113),(R (R Z6763 u68 68) u74 74),Z7298⟩⟩,⟨⟨⟨Z343,Z7544,Z343,Z343⟩,Z1818,Z3451,(R Z6903 u74 74)⟩,⟨(R u48 (R u32 Z796 32) 48),Z2133,Z4941,Z7054⟩,⟨Z1191,(R u113 Z2518 113),Z6375,(R Z7206 u74 74)⟩,⟨Z1466,Z2988,(R Z6785 u68 68),Z7355⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z7397,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u96 Z1556 96),Z3054,(R Z6813 u68 68)⟩,⟨⟨Z564,Z7598,Z564,Z564⟩,Z1920,Z3708,Z6937⟩,⟨(R Z985 u81 81),Z2209,Z5004,Z7128⟩,⟨(R Z1332 u25 25),(R u113 Z2724 113),(R Z6725 u68 68),(R Z7251 u74 74)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z7450,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u96 Z1644 96),(R (R (R Z3126 u53 53) u57 57) u189 189),(R Z6853 u68 68)⟩,⟨⟨Z656,Z7748,Z656,Z656⟩,(R u104 Z1966 104),Z3880,Z6993⟩,⟨(R (R Z1040 u68 68) u88 88),Z2312,Z5197,Z7158⟩,⟨(R u89 Z1388 89),(R u55 Z2796 55),(R (R Z6748 u68 68) u74 74),(R Z7271 u74 74)⟩⟩,⟨⟨⟨(R Z294 u66 66),Z7500,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1765,Z3234,(R Z6882 u68 68)⟩,⟨⟨Z741,Z7775,Z741,Z741⟩,(R u112 (R u104 Z2065 104) 112),Z4924,Z7035⟩,⟨Z1141,(R u48 Z2360 48),(R Z6205 u74 74),(R Z7189 u74 74)⟩,⟨(R u32 Z1420 32),(R u113 (R u89 Z2934 89) 113),(R Z6769 u68 68),Z7306⟩⟩,⟨⟨⟨Z353,Z7549,Z353,Z353⟩,Z1834,Z3456,(R Z6909 u74 74)⟩,⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z2138,(R Z4950 u126 126),Z7065⟩,⟨(R (R (R Z1198 u85 85) u88 88) u119 119),(R u113 Z2605 113),Z6409,(R Z7210 u74 74)⟩,⟨(R u89 Z1499 89),(R (R Z2997 u114 114) u126 126),(R Z6791 u68 68),Z7362⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z7403,(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,(R u32 Z1573 32),Z3078,(R Z6839 u68 68)⟩,⟨⟨(R (R (R (R Z613 u68 68) u74 74) u80 80) u108 108),Z7733,(R (R (R (R Z613 u68 68) u74 74) u80 80) u108 108),(R (R (R (R Z613 u68 68) u74 74) u80 80) u108 108)⟩,Z1930,Z3762,Z6949⟩,⟨Z992,(R (R Z2236 u108 108) u111 111),(R Z5020 u127 127),Z7135⟩,⟨(R u89 Z1338 89),Z2754,(R (R Z6731 u68 68) u74 74),(R Z7256 u74 74)⟩⟩,⟨⟨⟨(R u2 Z153 2),Z7454,(R u2 Z153 2),(R u2 Z153 2)⟩,(R u113 (R u65 Z1701 65) 113),(R (R Z3152 u126 126) u127 127),(R Z6858 u68 68)⟩,⟨⟨Z667,Z7753,Z667,Z667⟩,Z1990,Z4560,Z7000⟩,⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),Z2338,(R (R Z5508 u126 126) u127 127),(R Z7174 u74 74)⟩,⟨(R u89 Z1397 89),(R (R u55 (R (R Z2809 u51 51) u53 53) 55) u183 183),(R (R Z6754 u68 68) u74 74),(R Z7276 u74 74)⟩⟩,⟨⟨⟨(R Z299 u66 66),Z7525,(R Z299 u66 66),(R Z299 u66 66)⟩,(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R u48 (R u32 Z3284 32) 48),Z6891⟩,⟨⟨Z764,Z7788,Z764,Z764⟩,(R u112 (R u104 Z2073 104) 112),Z4928,(R Z7043 u74 74)⟩,⟨Z1148,(R u48 Z2364 48),Z6321,(R Z7195 u74 74)⟩,⟨(R u96 Z1444 96),Z2946,(R Z6773 u68 68),Z7313⟩⟩,⟨⟨⟨(R u89 (R u65 Z446 65) 89),Z7555,(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,(R u104 Z1856 104),Z3533,(R Z6914 u74 74)⟩,⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z2156,Z4966,Z7076⟩,⟨(R u89 Z1284 89),Z2628,Z6541,(R Z7217 u74 74)⟩,⟨(R Z1516 u85 85),Z3006,(R Z6797 u68 68),Z7371⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z7409,(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,(R u96 Z1599 96),(R Z3100 u128 128),(R Z6843 u68 68)⟩,⟨⟨Z628,Z7738,Z628,Z628⟩,(R Z1950 u40 40),Z3860,Z6953⟩,⟨Z999,(R Z2241 u111 111),Z5033,Z7143⟩,⟨Z1351,(R (R (R Z2759 u50 50) u53 53) u182 182),(R Z6738 u68 68),(R Z7260 u74 74)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z7460,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u2 Z1725 2),(R Z3156 u126 126),(R Z6863 u68 68)⟩,⟨⟨Z671,Z7762,Z671,Z671⟩,(R u104 Z2004 104),Z4904,Z7004⟩,⟨(R u21 Z1101 21),(R (R Z2342 u110 110) u111 111),(R Z5851 u127 127),(R Z7180 u74 74)⟩,⟨(R u89 Z1401 89),(R u55 Z2841 55),(R (R Z6758 u68 68) u74 74),(R Z7291 u74 74)⟩⟩,⟨⟨⟨Z310,Z7532,Z310,Z310⟩,Z1813,Z3337,Z6895⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z7806,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z4934,(R Z7047 u74 74)⟩,⟨(R u55 (R u21 Z1161 21) 55),(R u113 Z2512 113),Z6363,(R Z7200 u74 74)⟩,⟨(R u96 Z1451 96),(R (R (R Z2968 u50 50) u57 57) u186 186),(R Z6779 u68 68),Z7323⟩⟩,⟨⟨⟨(R u89 (R u65 Z452 65) 89),Z7566,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,(R (R (R Z1892 u33 33) u53 53) u165 165),Z3595,Z6919⟩,⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R Z2187 u74 74) u110 110),Z4971,Z7086⟩,⟨(R u89 Z1299 89),(R (R (R Z2652 u50 50) u51 51) u180 180),(R Z6715 u68 68),(R Z7221 u74 74)⟩,⟨(R u32 Z1523 32),(R (R (R Z3023 u51 51) u57 57) u187 187),(R Z6803 u68 68),Z7376⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z7391,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u96 Z1546 96),(R Z3050 u127 127),(R Z6810 u68 68)⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z7592,(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,Z1900,Z3656,Z6931⟩,⟨Z979,Z2203,Z4992,Z7097⟩,⟨(R u89 (R Z1306 u81 81) 89),(R Z2678 u114 114),(R Z6722 u68 68),(R Z7248 u74 74)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z7445,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u96 Z1606 96),Z3109,(R Z6849 u68 68)⟩,⟨⟨Z645,Z7745,Z645,Z645⟩,Z1957,Z3876,Z6965⟩,⟨Z1019,Z2295,(R Z5055 u127 127),Z7153⟩,⟨Z1377,(R (R Z2785 u114 114) u126 126),(R Z6745 u68 68),(R Z7266 u74 74)⟩⟩,⟨⟨⟨Z247,Z7493,Z247,Z247⟩,(R (R Z1761 u66 66) u114 114),(R u55 Z3222 55),(R Z6872 u68 68)⟩,⟨⟨(R (R (R Z723 u74 74) u80 80) u110 110),Z7771,(R (R (R Z723 u74 74) u80 80) u110 110),(R (R (R Z723 u74 74) u80 80) u110 110)⟩,(R u112 (R u104 Z2058 104) 112),Z4921,Z7017⟩,⟨Z1138,(R u48 Z2349 48),(R Z6035 u74 74),(R Z7186 u74 74)⟩,⟨Z1411,(R u113 (R u89 Z2928 89) 113),(R Z6764 u68 68),Z7301⟩⟩,⟨⟨⟨Z348,Z7545,Z348,Z348⟩,Z1821,Z3452,(R Z6904 u74 74)⟩,⟨(R u48 (R u32 Z797 32) 48),Z2134,Z4942,Z7059⟩,⟨(R (R Z1195 u85 85) u88 88),(R (R u113 (R Z2521 u81 81) 113) u114 114),Z6377,(R Z7207 u74 74)⟩,⟨(R u21 Z1486 21),(R (R Z2993 u114 114) u126 126),(R Z6786 u68 68),Z7359⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z7398,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,(R u96 Z1557 96),Z3060,(R Z6815 u68 68)⟩,⟨⟨Z567,Z7606,Z567,Z567⟩,Z1922,Z3759,Z6940⟩,⟨(R Z986 u81 81),Z2229,Z5013,Z7129⟩,⟨Z1333,(R (R Z2731 u85 85) u119 119),(R Z6728 u68 68),(R Z7252 u74 74)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z7451,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u96 Z1648 96),(R (R (R Z3127 u53 53) u57 57) u189 189),(R Z6854 u68 68)⟩,⟨⟨Z660,Z7749,Z660,Z660⟩,Z1969,Z3881,Z6994⟩,⟨(R (R Z1041 u68 68) u88 88),Z2313,(R Z5234 u127 127),Z7162⟩,⟨(R u89 Z1389 89),(R u55 Z2797 55),(R (R Z6749 u68 68) u74 74),(R Z7272 u74 74)⟩⟩,⟨⟨⟨(R Z295 u66 66),Z7522,(R Z295 u66 66),(R Z295 u66 66)⟩,(R (R (R Z1787 u3 3) u33 33) u163 163),(R u48 (R u32 Z3274 32) 48),(R Z6883 u68 68)⟩,⟨⟨Z742,Z7781,Z742,Z742⟩,(R u112 (R u104 Z2067 104) 112),Z4925,(R Z7037 u74 74)⟩,⟨(R (R Z1142 u85 85) u88 88),(R u48 Z2361 48),Z6309,(R Z7192 u74 74)⟩,⟨(R u32 Z1426 32),(R u113 Z2936 113),(R Z6770 u68 68),Z7307⟩⟩,⟨⟨⟨Z359,Z7550,Z359,Z359⟩,(R Z1840 u40 40),Z3465,(R Z6910 u74 74)⟩,⟨Z920,Z2144,(R Z4951 u127 127),Z7066⟩,⟨(R (R Z1199 u88 88) u119 119),(R u113 Z2615 113),Z6411,(R Z7212 u74 74)⟩,⟨(R u89 Z1504 89),(R (R Z2998 u114 114) u126 126),(R Z6792 u68 68),Z7365⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z7404,(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,(R u32 Z1574 32),Z3080,(R Z6840 u68 68)⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),Z7734,(R (R (R Z616 u68 68) u80 80) u108 108),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,Z1932,Z3763,Z6950⟩,⟨Z993,(R (R Z2237 u108 108) u111 111),Z5021,Z7136⟩,⟨(R u89 Z1340 89),(R (R (R Z2755 u50 50) u53 53) u182 182),(R Z6732 u68 68),(R Z7257 u74 74)⟩⟩,⟨⟨⟨(R u2 Z154 2),Z7455,(R u2 Z154 2),(R u2 Z154 2)⟩,(R u113 (R u65 Z1704 65) 113),(R (R Z3153 u126 126) u127 127),(R Z6860 u68 68)⟩,⟨⟨Z668,Z7757,Z668,Z668⟩,(R u55 Z1991 55),Z4684,Z7001⟩,⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),Z2339,(R (R Z5586 u126 126) u127 127),(R Z7175 u74 74)⟩,⟨(R u89 Z1398 89),(R (R u55 (R (R Z2810 u51 51) u53 53) 55) u183 183),(R (R Z6755 u68 68) u74 74),(R Z7277 u74 74)⟩⟩,⟨⟨⟨Z300,Z7528,Z300,Z300⟩,Z1796,Z3331,Z6892⟩,⟨⟨Z767,Z7789,Z767,Z767⟩,(R u112 (R u104 Z2074 104) 112),Z4929,(R Z7044 u74 74)⟩,⟨(R u55 (R u21 Z1152 21) 55),(R u48 Z2463 48),Z6349,(R Z7196 u74 74)⟩,⟨(R u96 Z1445 96),Z2959,(R Z6774 u68 68),Z7314⟩⟩,⟨⟨⟨(R u65 Z447 65),Z7556,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1868 u68 68) u108 108),Z3564,(R Z6915 u74 74)⟩,⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z2162,Z4967,Z7079⟩,⟨(R u89 Z1286 89),(R (R (R Z2649 u50 50) u51 51) u180 180),Z6543,(R Z7218 u74 74)⟩,⟨Z1519,Z3018,(R Z6798 u68 68),Z7372⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z7410,(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,(R u96 Z1600 96),(R (R Z3101 u108 108) u128 128),(R Z6845 u68 68)⟩,⟨⟨Z634,Z7739,Z634,Z634⟩,(R u104 Z1951 104),Z3861,Z6957⟩,⟨Z1005,(R u48 Z2253 48),(R Z5034 u126 126),Z7145⟩,⟨(R Z1359 u74 74),Z2764,(R Z6739 u68 68),(R Z7262 u74 74)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z7476,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u2 Z1727 2),(R Z3157 u127 127),(R Z6866 u68 68)⟩,⟨⟨Z676,Z7766,Z676,Z676⟩,(R u104 Z2007 104),Z4905,Z7006⟩,⟨(R u21 Z1102 21),(R (R Z2344 u110 110) u111 111),(R (R Z5862 u126 126) u127 127),(R Z7181 u74 74)⟩,⟨(R u89 Z1402 89),(R (R (R Z2888 u88 88) u119 119) u128 128),(R (R Z6759 u68 68) u74 74),(R Z7292 u74 74)⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z7533,(R (R (R Z323 u3 3) u5 5) u135 135),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,Z1814,Z3339,Z6898⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z7848,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R Z4935 u126 126),(R Z7048 u74 74)⟩,⟨(R u55 (R u21 Z1163 21) 55),(R u113 Z2513 113),Z6365,(R Z7201 u74 74)⟩,⟨(R u96 Z1452 96),(R (R (R Z2970 u50 50) u57 57) u186 186),(R Z6780 u68 68),Z7325⟩⟩,⟨⟨⟨(R u2 Z473 2),Z7588,(R u2 Z473 2),(R u2 Z473 2)⟩,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z3615,Z6922⟩,⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R Z2188 u74 74) u108 108) u110 110),Z4976,Z7087⟩,⟨(R u89 (R Z1301 u81 81) 89),Z2674,(R Z6716 u68 68),(R Z7222 u74 74)⟩,⟨(R u32 Z1531 32),(R (R (R Z3025 u51 51) u57 57) u187 187),(R Z6804 u68 68),Z7380⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z7395,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u96 Z1547 96),(R Z3051 u127 127),(R Z6811 u68 68)⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z7595,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,Z1911,Z3672,Z6932⟩,⟨(R Z983 u81 81),Z2204,Z4994,Z7098⟩,⟨Z1307,(R u113 Z2712 113),(R Z6723 u68 68),(R Z7249 u74 74)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z7446,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u32 Z1642 32),Z3115,(R Z6850 u68 68)⟩,⟨⟨Z646,Z7746,Z646,Z646⟩,Z1960,Z3878,Z6966⟩,⟨Z1024,Z2300,Z5195,Z7155⟩,⟨Z1378,(R (R Z2786 u114 114) u126 126),(R Z6746 u68 68),(R Z7269 u74 74)⟩⟩,⟨⟨⟨Z283,Z7494,Z283,Z283⟩,(R (R Z1762 u66 66) u114 114),(R u55 Z3228 55),(R Z6875 u68 68)⟩,⟨⟨Z724,Z7773,Z724,Z724⟩,(R u112 (R u104 Z2061 104) 112),Z4922,Z7019⟩,⟨Z1139,(R u48 Z2351 48),(R Z6171 u74 74),(R Z7187 u74 74)⟩,⟨Z1413,(R u113 Z2930 113),(R Z6765 u68 68),Z7304⟩⟩,⟨⟨⟨Z349,Z7546,Z349,Z349⟩,Z1822,Z3454,(R Z6907 u74 74)⟩,⟨Z883,Z2135,Z4944,Z7061⟩,⟨(R (R (R Z1196 u85 85) u88 88) u119 119),(R u113 Z2603 113),Z6389,(R Z7208 u74 74)⟩,⟨(R Z1489 u25 25),(R (R Z2994 u114 114) u126 126),(R Z6787 u68 68),Z7360⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z7401,(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,(R u96 Z1559 96),Z3061,(R Z6816 u68 68)⟩,⟨⟨Z591,Z7609,Z591,Z591⟩,Z1923,Z3760,Z6943⟩,⟨(R Z988 u81 81),Z2230,Z5017,Z7130⟩,⟨(R u89 Z1335 89),Z2748,(R Z6729 u68 68),(R Z7254 u74 74)⟩⟩,⟨⟨⟨(R Z139 u68 68),Z7452,(R Z139 u68 68),(R Z139 u68 68)⟩,(R (R u96 (R (R Z1658 u80 80) u88 88) 96) u128 128),(R (R (R Z3130 u53 53) u57 57) u189 189),(R Z6856 u68 68)⟩,⟨⟨Z665,Z7751,Z665,Z665⟩,Z1977,Z4056,Z6995⟩,⟨(R u21 Z1044 21),Z2314,(R Z5267 u127 127),Z7172⟩,⟨(R u89 Z1390 89),(R u55 Z2807 55),(R (R Z6750 u68 68) u74 74),(R Z7273 u74 74)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z7523,(R Z296 u66 66),(R Z296 u66 66)⟩,(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R u48 (R u32 Z3280 32) 48),(R Z6884 u74 74)⟩,⟨⟨Z747,Z7782,Z747,Z747⟩,(R u112 (R u104 Z2070 104) 112),Z4926,(R Z7039 u74 74)⟩,⟨(R (R Z1143 u85 85) u88 88),(R u48 Z2362 48),Z6311,(R Z7193 u74 74)⟩,⟨(R u32 Z1432 32),(R u113 (R u89 Z2937 89) 113),(R Z6771 u68 68),Z7310⟩⟩,⟨⟨⟨(R u104 Z383 104),Z7551,(R u104 Z383 104),(R u104 Z383 104)⟩,(R u104 Z1845 104),Z3510,(R Z6911 u74 74)⟩,⟨(R (R Z931 u81 81) u114 114),Z2145,Z4952,Z7068⟩,⟨(R u89 Z1281 89),(R u113 Z2616 113),Z6533,(R Z7213 u74 74)⟩,⟨(R u89 Z1505 89),Z2999,(R Z6793 u68 68),Z7367⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z7405,(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,(R u32 Z1577 32),Z3082,(R Z6841 u68 68)⟩,⟨⟨(R (R (R (R Z617 u68 68) u74 74) u80 80) u108 108),Z7735,(R (R (R (R Z617 u68 68) u74 74) u80 80) u108 108),(R (R (R (R Z617 u68 68) u74 74) u80 80) u108 108)⟩,Z1934,Z3764,Z6951⟩,⟨Z995,(R (R Z2238 u108 108) u111 111),Z5029,Z7138⟩,⟨(R u89 Z1342 89),(R (R (R Z2756 u50 50) u53 53) u182 182),(R Z6734 u68 68),(R Z7258 u74 74)⟩⟩,⟨⟨⟨Z160,Z7456,Z160,Z160⟩,(R u113 (R u65 Z1705 65) 113),(R (R Z3154 u126 126) u127 127),(R Z6861 u68 68)⟩,⟨⟨Z669,Z7758,Z669,Z669⟩,(R u55 Z1993 55),(R (R Z4732 u126 126) u127 127),Z7002⟩,⟨Z1095,Z2340,Z5702,(R Z7178 u74 74)⟩,⟨(R u89 Z1399 89),(R (R u55 (R (R Z2813 u51 51) u53 53) 55) u183 183),(R (R Z6756 u68 68) u74 74),(R Z7284 u74 74)⟩⟩,⟨⟨⟨Z308,Z7529,Z308,Z308⟩,Z1800,Z3333,Z6893⟩,⟨⟨(R Z771 u80 80),Z7795,(R Z771 u80 80),(R Z771 u80 80)⟩,(R u112 (R u104 Z2076 104) 112),Z4930,(R Z7045 u74 74)⟩,⟨(R u21 Z1159 21),(R u48 (R Z2471 u40 40) 48),Z6351,(R Z7197 u74 74)⟩,⟨(R u96 Z1446 96),Z2965,(R Z6777 u68 68),Z7319⟩⟩,⟨⟨⟨(R u89 (R u65 Z449 65) 89),Z7559,(R u89 (R u65 Z449 65) 89),(R u89 (R u65 Z449 65) 89)⟩,Z1871,Z3566,(R Z6916 u74 74)⟩,⟨Z936,Z2170,Z4968,Z7082⟩,⟨(R u89 Z1290 89),(R (R (R Z2650 u50 50) u51 51) u180 180),(R Z6713 u68 68),(R Z7219 u74 74)⟩,⟨(R u32 Z1520 32),(R (R (R Z3020 u51 51) u57 57) u187 187),(R Z6799 u68 68),Z7374⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z7413,(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,(R u96 Z1601 96),(R (R Z3103 u108 108) u128 128),(R Z6846 u68 68)⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z7740,(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,(R u104 Z1953 104),Z3873,Z6961⟩,⟨Z1009,(R u48 Z2254 48),(R Z5035 u127 127),Z7146⟩,⟨Z1360,(R (R Z2781 u114 114) u126 126),(R Z6740 u68 68),(R Z7263 u74 74)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z7481,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u2 Z1730 2),Z3163,(R Z6867 u68 68)⟩,⟨⟨Z692,Z7768,Z692,Z692⟩,(R u104 Z2010 104),Z4907,Z7007⟩,⟨(R u21 Z1104 21),(R (R Z2345 u110 110) u111 111),(R Z5977 u68 68),(R Z7182 u74 74)⟩,⟨Z1403,(R u113 Z2921 113),(R (R Z6761 u68 68) u74 74),Z7293⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z7539,(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,Z1815,Z3341,(R Z6901 u74 74)⟩,⟨(R u48 (R u32 Z787 32) 48),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R Z4936 u127 127),(R Z7050 u74 74)⟩,⟨(R u55 (R u21 Z1164 21) 55),(R u113 Z2515 113),Z6367,(R Z7202 u74 74)⟩,⟨(R u96 Z1456 96),(R (R (R Z2971 u50 50) u57 57) u186 186),(R Z6783 u68 68),Z7353⟩⟩,⟨⟨⟨Z512,Z7589,Z512,Z512⟩,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z3618,Z6923⟩,⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z2189,(R Z4978 u127 127),Z7088⟩,⟨(R u89 (R Z1302 u81 81) 89),(R Z2675 u114 114),(R Z6717 u68 68),(R Z7224 u74 74)⟩,⟨(R u32 Z1532 32),(R Z3046 u127 127),(R Z6805 u68 68),Z7386⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z7396,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u96 Z1548 96),Z3052,(R Z6812 u68 68)⟩,⟨⟨Z559,Z7596,Z559,Z559⟩,Z1919,Z3677,Z6933⟩,⟨(R Z984 u81 81),Z2205,Z5002,Z7100⟩,⟨(R Z1328 u25 25),(R u113 Z2713 113),(R Z6724 u68 68),(R Z7250 u74 74)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z7447,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u96 Z1643 96),Z3121,(R Z6851 u68 68)⟩,⟨⟨Z648,Z7747,Z648,Z648⟩,(R u104 Z1963 104),Z3879,Z6992⟩,⟨(R (R Z1036 u68 68) u88 88),Z2306,Z5196,Z7156⟩,⟨Z1380,(R u55 Z2795 55),(R Z6747 u68 68),(R Z7270 u74 74)⟩⟩,⟨⟨⟨Z287,Z7495,Z287,Z287⟩,(R (R Z1763 u66 66) u114 114),(R u55 Z3229 55),(R Z6876 u68 68)⟩,⟨⟨Z735,Z7774,Z735,Z735⟩,(R u112 (R u104 Z2064 104) 112),Z4923,Z7029⟩,⟨Z1140,(R u48 Z2359 48),(R Z6175 u74 74),(R Z7188 u74 74)⟩,⟨(R u32 Z1414 32),(R u113 Z2933 113),(R Z6766 u68 68),Z7305⟩⟩,⟨⟨⟨Z352,Z7547,Z352,Z352⟩,Z1828,Z3455,(R Z6908 u74 74)⟩,⟨(R u2 Z895 2),Z2136,Z4946,Z7062⟩,⟨(R (R (R Z1197 u85 85) u88 88) u119 119),(R u113 Z2604 113),Z6391,(R Z7209 u74 74)⟩,⟨(R u89 Z1498 89),(R Z2996 u114 114),(R Z6790 u68 68),Z7361⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z7402,(R u2 (R u1 Z37 1) 2),(R u2 (R u1 Z37 1) 2)⟩,Z1572,Z3077,(R Z6817 u68 68)⟩,⟨⟨(R (R (R Z612 u68 68) u74 74) u80 80),Z7612,(R (R (R Z612 u68 68) u74 74) u80 80),(R (R (R Z612 u68 68) u74 74) u80 80)⟩,Z1924,Z3761,Z6946⟩,⟨Z989,Z2231,(R Z5019 u126 126),Z7131⟩,⟨(R u89 Z1337 89),Z2750,(R Z6730 u68 68),(R Z7255 u74 74)⟩⟩,⟨⟨⟨(R u2 Z152 2),Z7453,(R u2 Z152 2),(R u2 Z152 2)⟩,(R u113 (R u65 Z1695 65) 113),(R (R (R Z3131 u53 53) u57 57) u189 189),(R Z6857 u68 68)⟩,⟨⟨Z666,Z7752,Z666,Z666⟩,(R u55 Z1989 55),Z4084,Z6999⟩,⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),Z2315,Z5280,(R Z7173 u74 74)⟩,⟨Z1394,(R (R u55 (R (R Z2808 u51 51) u53 53) 55) u183 183),(R (R Z6751 u68 68) u74 74),(R Z7275 u74 74)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z7524,(R Z298 u66 66),(R Z298 u66 66)⟩,(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R u48 (R u32 Z3283 32) 48),Z6888⟩,⟨⟨Z761,Z7785,Z761,Z761⟩,(R u112 (R u104 Z2071 104) 112),Z4927,(R Z7040 u74 74)⟩,⟨(R (R Z1145 u85 85) u88 88),(R u48 Z2363 48),Z6313,(R Z7194 u74 74)⟩,⟨(R u96 Z1440 96),(R u113 (R u89 Z2939 89) 113),(R Z6772 u68 68),Z7311⟩⟩,⟨⟨⟨(R u65 Z443 65),Z7554,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1847,Z3531,(R Z6912 u74 74)⟩,⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z2146,Z4958,Z7069⟩,⟨(R u89 Z1283 89),(R u113 Z2617 113),Z6535,(R Z7214 u74 74)⟩,⟨(R u89 Z1511 89),Z3005,(R Z6796 u68 68),Z7368⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z7408,(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,(R u32 Z1578 32),Z3087,(R Z6842 u68 68)⟩,⟨⟨Z618,Z7736,Z618,Z618⟩,Z1943,Z3830,Z6952⟩,⟨Z997,(R (R Z2240 u108 108) u111 111),Z5032,Z7139⟩,⟨Z1348,(R (R (R Z2757 u50 50) u53 53) u182 182),(R Z6735 u68 68),(R Z7259 u74 74)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z7459,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1712,(R (R Z3155 u126 126) u127 127),(R Z6862 u68 68)⟩,⟨⟨Z670,Z7761,Z670,Z670⟩,(R u55 Z1996 55),Z4745,Z7003⟩,⟨(R u21 Z1099 21),Z2341,Z5733,(R Z7179 u74 74)⟩,⟨(R u89 Z1400 89),Z2840,(R (R Z6757 u68 68) u74 74),(R Z7285 u74 74)⟩⟩,⟨⟨⟨Z309,Z7530,Z309,Z309⟩,Z1812,Z3335,Z6894⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z7796,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,Z2083,Z4933,(R Z7046 u74 74)⟩,⟨(R u21 Z1160 21),(R u113 Z2511 113),Z6361,(R Z7199 u74 74)⟩,⟨(R u96 Z1450 96),(R (R (R Z2967 u50 50) u57 57) u186 186),(R Z6778 u68 68),Z7322⟩⟩,⟨⟨⟨(R u65 Z450 65),Z7564,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1873,Z3589,Z6917⟩,⟨(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z2185 u74 74) u108 108) u110 110),Z4969,Z7085⟩,⟨(R u89 Z1292 89),(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R Z6714 u68 68) u74 74),(R Z7220 u74 74)⟩,⟨(R u32 Z1522 32),(R (R (R Z3021 u51 51) u57 57) u187 187),(R Z6800 u68 68),Z7375⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z7414,(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,(R u96 Z1603 96),(R (R Z3104 u108 108) u128 128),(R Z6847 u68 68)⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z7741,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,(R u104 Z1954 104),Z3874,Z6962⟩,⟨Z1010,(R u48 Z2255 48),Z5044,Z7150⟩,⟨Z1369,(R (R Z2782 u114 114) u126 126),(R Z6741 u68 68),(R Z7264 u74 74)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z7491,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1749,Z3181,(R Z6868 u68 68)⟩,⟨⟨Z697,Z7769,Z697,Z697⟩,Z2016,Z4911,Z7008⟩,⟨(R u21 Z1105 21),(R Z2346 u110 110),(R Z5993 u68 68),(R Z7183 u74 74)⟩,⟨Z1404,(R u113 Z2924 113),(R (R Z6762 u68 68) u74 74),Z7297⟩⟩,⟨⟨⟨Z340,Z7540,Z340,Z340⟩,Z1817,Z3433,(R Z6902 u74 74)⟩,⟨(R u48 (R u32 Z793 32) 48),Z2110,Z4938,(R Z7051 u74 74)⟩,⟨(R u55 Z1167 55),(R u113 Z2516 113),Z6373,(R Z7205 u74 74)⟩,⟨(R u96 Z1457 96),Z2976,(R Z6784 u68 68),Z7354⟩⟩,⟨⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),Z7590,(R (R (R Z533 u3 3) u9 9) u139 139),(R (R (R Z533 u3 3) u9 9) u139 139)⟩,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z3619,Z6927⟩,⟨Z967,Z2192,Z4981,Z7089⟩,⟨(R u89 (R Z1304 u81 81) 89),(R Z2676 u114 114),(R Z6718 u68 68),(R Z7225 u74 74)⟩,⟨(R u32 Z1533 32),(R Z3047 u127 127),(R Z6808 u68 68),Z7387⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17934 ok17934)
