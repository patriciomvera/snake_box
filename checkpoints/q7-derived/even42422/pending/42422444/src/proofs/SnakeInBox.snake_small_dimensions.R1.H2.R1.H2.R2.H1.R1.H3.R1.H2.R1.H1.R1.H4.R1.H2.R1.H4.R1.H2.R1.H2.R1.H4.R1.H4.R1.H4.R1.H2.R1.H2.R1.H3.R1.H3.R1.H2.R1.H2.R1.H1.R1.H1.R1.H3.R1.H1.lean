import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s40022 : Store4 := (node (node (node (node (node (node (lf 1335435) (lf 3195205) (lf 8707908128071660404772) (lf 1335435)) (node (lf 105015105872015) (lf 927848737702264884) (lf 105015105872015) (lf 105015105872015)) (node (lf 12249124504285802504260) (lf 9150404811357684154414) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 7584194641) (lf 107757643005985) (lf 7584194641) (lf 7584194641))) (node (node (lf 82209907429036952849072136) (lf 3342703) (lf 891820483862380612) (lf 82209907429036952849072136)) (node (lf 11437512784544570728498) (lf 981897979403911246) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 63228026216531) (lf 8043708259921224646714) (lf 63228026216531) (lf 63228026216531)) (node (lf 140204444672183) (lf 7305604282303086018568) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 120409073901723) (lf 734173610880778264) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685058205) (lf 6862900447727854010392) (lf 12685058205) (lf 12685058205)) (node (lf 67626341195859) (lf 9372081014206750490710) (lf 67626341195859) (lf 67626341195859)) (node (lf 68727732084797) (lf 9002749776382260445198) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 100067236438178) (lf 963859941058854942) (lf 100067236438178) (lf 100067236438178)) (node (lf 47834058006599) (lf 7600842277067709333544) (lf 47834058006599) (lf 47834058006599)) (node (lf 1712289) (lf 1157532866709061658) (lf 1712289) (lf 1712289)) (node (lf 3490065) (lf 1044919782925025306) (lf 3490065) (lf 3490065)))) (node (node (node (lf 109962438246537) (lf 3260747) (lf 7453376409769309945894) (lf 109962438246537)) (node (lf 7583703081) (lf 1080963977066709046) (lf 7583703081) (lf 7583703081)) (node (lf 8707854109071898132676) (lf 9150512897748741242926) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8255348851) (lf 1157554859894734918) (lf 8255348851) (lf 8255348851))) (node (node (lf 14295474329) (lf 3449251) (lf 9224281872839343685702) (lf 14295474329)) (node (lf 3825639449) (lf 1080981569252753494) (lf 3825639449) (lf 3825639449)) (node (lf 16443449557) (lf 9298077857433082495048) (lf 16443449557) (lf 16443449557)) (node (lf 66528306077753) (lf 7305658325498614562824) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14832345243) (lf 981874339165716504) (lf 14832345243) (lf 14832345243)) (node (lf 12819325111) (lf 8043537106642709839900) (lf 12819325111) (lf 12819325111)) (node (lf 137453651968154) (lf 141303753916449) (lf 137453651968154) (lf 137453651968154)) (node (lf 9445872513900345000124) (lf 1098956382189010958) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 92919941079177) (lf 918826693899681832) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729796874249) (lf 9371846801737359360040) (lf 57729796874249) (lf 57729796874249)) (node (lf 1621361844068098088) (lf 882795695575695396) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3440927) (lf 9002902905366661087258) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13758603409) (lf 3359063) (lf 1044942872669356082) (lf 13758603409)) (node (lf 3959857203) (lf 1144016570873266234) (lf 3959857203) (lf 3959857203)) (node (lf 114363102478534) (lf 9371846808334429126708) (lf 114363102478534) (lf 114363102478534)) (node (lf 64329148440629) (lf 134151224066130) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 14362787998) (lf 3539325) (lf 8707908148962381332554) (lf 14362787998)) (node (lf 1531963) (lf 1135043456478969976) (lf 1531963) (lf 1531963)) (node (lf 16577650887) (lf 9372081006510169096264) (lf 16577650887) (lf 16577650887)) (node (lf 9445854497302812229816) (lf 7453367386077380771848) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 270367) (lf 837759151358033948) (lf 270367) (lf 270367)) (node (lf 401441) (lf 9371927859933582409756) (lf 401441) (lf 401441)) (node (lf 16980353237) (lf 1157554855733985288) (lf 16980353237) (lf 16980353237)) (node (lf 140754603131070) (lf 1062927584633438222) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 8560118009301034123400) (lf 900814494413422636) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128107668906181) (lf 9298275998224501112872) (lf 128107668906181) (lf 128107668906181)) (node (lf 1941613) (lf 141298384650278) (lf 1941613) (lf 1941613)) (node (lf 3457321) (lf 9076897047244492931098) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1216014783430770703) (lf 3195235) (lf 1107996566926999602) (lf 1216014783430770703)) (node (lf 11363716799950966136882) (lf 927853686511222860) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14027448521) (lf 7896134305132256542774) (lf 14027448521) (lf 14027448521)) (node (lf 1117027414004367540) (lf 1157562559697469558) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 2080612379) (lf 819744752043212816) (lf 2080612379) (lf 2080612379)) (node (lf 1548349) (lf 9371765723749927010320) (lf 1548349) (lf 1548349)) (node (lf 14564384921) (lf 9150548944137946316878) (lf 14564384921) (lf 14564384921)) (node (lf 13946306040905085960250) (lf 6051225688587089690638) (lf 13946306040905085960250) (lf 13946306040905085960250))) (node (node (lf 160532187676709) (lf 1135014318951071772) (lf 160532187676709) (lf 160532187676709)) (node (lf 2105505) (lf 8043699237328807100446) (lf 2105505) (lf 2105505)) (node (lf 778333) (lf 1157536164438687758) (lf 778333) (lf 778333)) (node (lf 3449251) (lf 8707601877799440515098) (lf 3449251) (lf 3449251))) (node (node (lf 15906250925) (lf 918829992434565166) (lf 15906250925) (lf 15906250925)) (node (lf 129206509478091) (lf 9150503889449974857772) (lf 129206509478091) (lf 129206509478091)) (node (lf 139104127393965) (lf 141300532297778) (lf 139104127393965) (lf 139104127393965)) (node (lf 3359031) (lf 1125990074983792676) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 22541666230281) (lf 3162439) (lf 909818389160411174) (lf 22541666230281)) (node (lf 104465417232526) (lf 981891933230809140) (lf 104465417232526) (lf 104465417232526)) (node (lf 130305886871749) (lf 8855274920576303972398) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129722695729) (lf 1157552660737228868) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 14026940559) (lf 3482023) (lf 1062957271447388228) (lf 14026940559)) (node (lf 16577405111) (lf 1135020368882270286) (lf 16577405111) (lf 16577405111)) (node (lf 12470512453668972429395) (lf 8043735281518988918842) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 1144050661371822294) (lf 9002704737087451774984) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 981886983952629915) (lf 878296495538143256) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16980091037) (lf 9371765728147973521432) (lf 16980091037) (lf 16980091037)) (node (lf 50033349713947) (lf 9372063002007264231514) (lf 50033349713947) (lf 50033349713947)) (node (lf 114852675792889672658419804) (lf 7453232281387094294542) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 22542605918217) (lf 1080953531370700830) (lf 22542605918217) (lf 22542605918217)) (node (lf 179226167328839) (lf 9371729708147047514152) (lf 179226167328839) (lf 179226167328839)) (node (lf 1925315) (lf 88521021472794) (lf 1925315) (lf 1925315)) (node (lf 3424537) (lf 1125984577425653786) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1269899) (lf 3391821) (lf 909818389697478694) (lf 1269899)) (node (lf 11879702673) (lf 1144021519950659638) (lf 11879702673) (lf 11879702673)) (node (lf 5302214727) (lf 8855401021365870575662) (lf 5302214727) (lf 5302214727)) (node (lf 7986896979) (lf 111061479604298) (lf 7986896979) (lf 7986896979))) (node (node (lf 14228357272) (lf 3187075) (lf 1107994367903809606) (lf 14228357272)) (node (lf 8120639513) (lf 1144031964036055126) (lf 8120639513) (lf 8120639513)) (node (lf 16443416773) (lf 9371873840927309676616) (lf 16443416773) (lf 16443416773)) (node (lf 113643749955257345633878072) (lf 9002758780282980319240) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1302559) (lf 1134996726496591896) (lf 1302559) (lf 1302559)) (node (lf 12819292335) (lf 8043618171436002656284) (lf 12819292335) (lf 12819292335)) (node (lf 8389369947) (lf 738665108095639560) (lf 8389369947) (lf 8389369947)) (node (lf 8523833463) (lf 7453367389375915655182) (lf 8523833463) (lf 8523833463))) (node (node (lf 101716168335497) (lf 981877088682983464) (lf 101716168335497) (lf 101716168335497)) (node (lf 99135754527527676485861384) (lf 9371864816135868874792) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136905372803241) (lf 909817295487451172) (lf 136905372803241) (lf 136905372803241)) (node (lf 3178789) (lf 9002920919765170602010) (lf 3178789) (lf 3178789)))) (node (node (node (lf 112160656195722) (lf 3391835) (lf 1126007667169984562) (lf 112160656195722)) (node (lf 63225878470707) (lf 927851487487967304) (lf 63225878470707) (lf 63225878470707)) (node (lf 113813011087502) (lf 8855419039062914973748) (lf 113813011087502) (lf 113813011087502)) (node (lf 68727329169461) (lf 137449758998610) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1261056277933719577) (lf 3441023) (lf 1099005860212703314) (lf 1261056277933719577)) (node (lf 3959840795) (lf 1144052854756982908) (lf 3959840795) (lf 3959840795)) (node (lf 5973401673) (lf 9298113888429124780108) (lf 5973401673) (lf 5973401673)) (node (lf 69827377979507) (lf 8560181037701221892104) (lf 69827377979507) (lf 69827377979507))) (node (node (lf 1319071) (lf 918841536836894748) (lf 1319071) (lf 1319071)) (node (lf 1564849) (lf 9372080982320913285148) (lf 1564849) (lf 1564849)) (node (lf 16980353181) (lf 1125988426656464904) (lf 16980353181) (lf 16980353181)) (node (lf 1056889) (lf 8707908115977032499214) (lf 1056889) (lf 1056889))) (node (node (lf 19998818348) (lf 963864889196724268) (lf 19998818348) (lf 19998818348)) (node (lf 8560262142083443769540) (lf 7600842279266732589100) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 68726792233005) (lf 1157536166049300518) (lf 68726792233005) (lf 68726792233005)) (node (lf 3244331) (lf 7231871364596804927524) (lf 3244331) (lf 3244331)))) (node (node (node (lf 113811198713999) (lf 3342691) (lf 134148203888690) (lf 113811198713999)) (node (lf 16443187381) (lf 981896879892283468) (lf 16443187381) (lf 16443187381)) (node (lf 16174948557) (lf 8855401025763917086774) (lf 16174948557) (lf 16174948557)) (node (lf 69827109511283) (lf 639585917232857096) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 6107144219) (lf 927831143100301328) (lf 6107144219) (lf 6107144219)) (node (lf 8389107771) (lf 9371846788543219826704) (lf 8389107771) (lf 8389107771)) (node (lf 16711885001) (lf 9150666037728258162766) (lf 16711885001) (lf 16711885001)) (node (lf 140204713140411) (lf 7453178238191565750286) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 98967322140834) (lf 783715955963707422) (lf 98967322140834) (lf 98967322140834)) (node (lf 1663171) (lf 8855364983772758523934) (lf 1663171) (lf 1663171)) (node (lf 761937) (lf 1157554856136638478) (lf 761937) (lf 761937)) (node (lf 3383707) (lf 747682203894595610) (lf 3383707) (lf 3383707))) (node (node (lf 15906349229) (lf 963865988708352046) (lf 15906349229) (lf 15906349229)) (node (lf 129206509461643) (lf 9371873825534146887724) (lf 129206509461643) (lf 129206509461643)) (node (lf 1135037413930401964) (lf 10805198898) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3440955) (lf 9076680879959936892964) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1188989886728896521) (lf 3342663) (lf 1098969576328544294) (lf 1188989886728896521)) (node (lf 3288719405) (lf 1144013272338382900) (lf 3288719405) (lf 3288719405)) (node (lf 15906480331) (lf 8855337970971087274030) (lf 15906480331) (lf 15906480331)) (node (lf 132507057660081) (lf 1157562556342026308) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 11879456905) (lf 3277173) (lf 9076843027138708570180) (lf 11879456905)) (node (lf 16577388711) (lf 981901277938794580) (lf 16577388711) (lf 16577388711)) (node (lf 64327135158341) (lf 9371927876426256826426) (lf 64327135158341) (lf 64327135158341)) (node (lf 1144050111280234678) (lf 7305649318299359805448) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1279072873855819802) (lf 819744752580083736) (lf 1279072873855819802) (lf 1279072873855819802)) (node (lf 4228341791) (lf 8855419023669752184856) (lf 4228341791) (lf 4228341791)) (node (lf 104576584825608357357895706) (lf 9372081028500401651824) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792886373586534460) (lf 9076545759876487626766) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 31338833174537) (lf 1144003926154002462) (lf 31338833174537) (lf 31338833174537)) (node (lf 117661570228418) (lf 9371765736944066543656) (lf 117661570228418) (lf 117661570228418)) (node (lf 1597603) (lf 1157554856941944858) (lf 1597603) (lf 1597603)) (node (lf 3375389) (lf 8707745992987516633114) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13624369291) (lf 3359055) (lf 1098969576328806438) (lf 13624369291)) (node (lf 16174686381) (lf 954865386523361338) (lf 16174686381) (lf 16174686381)) (node (lf 6375989319) (lf 9371927869829187059758) (lf 6375989319) (lf 6375989319)) (node (lf 7718199347) (lf 1157554860163170378) (lf 7718199347) (lf 7718199347))) (node (node (lf 12282224793) (lf 3309947) (lf 9076843028238220197958) (lf 12282224793)) (node (lf 16711622839) (lf 1117012565295038554) (lf 16711622839) (lf 16711622839)) (node (lf 52232641470535) (lf 9371909869724328706120) (lf 52232641470535) (lf 52232641470535)) (node (lf 136905775456473) (lf 909801896485994504) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 86441664369572614550798350) (lf 878288799225069596) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 17114325167) (lf 8043699236229295472668) (lf 17114325167) (lf 17114325167)) (node (lf 6241820701) (lf 1157533965012746248) (lf 6241820701) (lf 6241820701)) (node (lf 8523833407) (lf 891790797048430606) (lf 8523833407) (lf 8523833407))) (node (node (lf 101716168319113) (lf 1116985077504344104) (lf 101716168319113) (lf 101716168319113)) (node (lf 110514274869385) (lf 8855401018067335692328) (lf 110514274869385) (lf 110514274869385)) (node (lf 136355549880488) (lf 141298250694692) (lf 136355549880488) (lf 136355549880488)) (node (lf 3309861) (lf 1098962979259039770) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1171471) (lf 3375457) (lf 1062958370958917682) (lf 1171471)) (node (lf 1482805) (lf 981894680869027912) (lf 1482805) (lf 1482805)) (node (lf 5436465169) (lf 9372080995515052818484) (lf 5436465169) (lf 5436465169)) (node (lf 139104933028083) (lf 1157560359734657128) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1515673) (lf 734170311808974864) (lf 1108015258624950354) (lf 1515673)) (node (lf 138001394393243) (lf 6346364587667236257808) (lf 138001394393243) (lf 138001394393243)) (node (lf 8120901717) (lf 9150566957436944203852) (lf 8120901717) (lf 8120901717)) (node (lf 68727732068411) (lf 1062924286098554888) (lf 68727732068411) (lf 68727732068411))) (node (node (lf 1351843) (lf 954870333855924252) (lf 1351843) (lf 1351843)) (node (lf 1548465) (lf 8043555122140730982430) (lf 1548465) (lf 1548465)) (node (lf 8523604059) (lf 738668412871671822) (lf 8523604059) (lf 8523604059)) (node (lf 2105593) (lf 9224434964440348983310) (lf 2105593) (lf 2105593))) (node (node (lf 3288703013) (lf 1116987276527599660) (lf 3288703013) (lf 3288703013)) (node (lf 8560262142083443769480) (lf 8855247897879028072492) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1639378441399271468) (lf 1157554857747251238) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3457325) (lf 882795691481907236) (lf 3457325) (lf 3457325)))) (node (node (node (lf 113811198828687) (lf 3342697) (lf 1099005860212703282) (lf 113811198828687)) (node (lf 16443154597) (lf 1135019267223158860) (lf 16443154597) (lf 16443154597)) (node (lf 16174948497) (lf 9372026953419035902006) (lf 16174948497) (lf 16174948497)) (node (lf 69826975260759) (lf 639585919380340744) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 50031738740763) (lf 981891930814890000) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094009373) (lf 9298239956233342550032) (lf 4094009373) (lf 4094009373)) (node (lf 1794139) (lf 9372081009808703979598) (lf 1794139) (lf 1794139)) (node (lf 9372081034555501134010) (lf 9224065669270903930894) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 1324087980348211239) (lf 878304192522305566) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 178125984563269) (lf 8855419026968287068190) (lf 178125984563269) (lf 178125984563269)) (node (lf 1810649) (lf 738675003700289562) (lf 1810649) (lf 1810649)) (node (lf 3211535) (lf 8560036932408750424090) (lf 3211535) (lf 3211535))) (node (node (lf 4228243495) (lf 1116988376039227438) (lf 4228243495) (lf 4228243495)) (node (lf 8634058124478159274122) (lf 9371927868729675431980) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7583948847) (lf 141303619682354) (lf 7583948847) (lf 7583948847)) (node (lf 3375425) (lf 9076689887159191650340) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 110512261177481) (lf 3539273) (lf 7453367402570055188518) (lf 110512261177481)) (node (lf 3288703017) (lf 927841589735833654) (lf 3288703017) (lf 3288703017)) (node (lf 130306960629957) (lf 9298077843139431333934) (lf 130306960629957) (lf 130306960629957)) (node (lf 1153054011328954544) (lf 108862456348742) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 417819) (lf 3277175) (lf 8560199086184591867974) (lf 417819)) (node (lf 3825655849) (lf 1135023665269669972) (lf 3825655849) (lf 3825655849)) (node (lf 12544308438262711230546) (lf 9372062984415078187066) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 66528440393785) (lf 9002749773083725561864) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1286299) (lf 918823944382414872) (lf 1286299) (lf 1286299)) (node (lf 8523341879) (lf 6346391615862070296604) (lf 8523341879) (lf 8523341879)) (node (lf 137453719216330) (lf 141300800765985) (lf 137453719216330) (lf 137453719216330)) (node (lf 139105067180253) (lf 909805195020877838) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 89464347826477860678582280) (lf 819747502097350696) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 40136939708425) (lf 7527172394363048755240) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642281) (lf 1157562553523453978) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490077) (lf 7453376403172240179226) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11611119755) (lf 3391829) (lf 9076843010646034153510) (lf 11611119755)) (node (lf 8855234388183685070992) (lf 1080966176089964602) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 114912858300615) (lf 9372080992216517935150) (lf 114912858300615) (lf 114912858300615)) (node (lf 137455464251635) (lf 127554154201170) (lf 137455464251635) (lf 137455464251635))) (node (node (lf 12215107736) (lf 3416479) (lf 1062960569982271562) (lf 12215107736)) (node (lf 12416524441) (lf 1117024659922944112) (lf 12416524441) (lf 12416524441)) (node (lf 12618104422856315822150) (lf 9298239987019668127816) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 136905641238713) (lf 1098953083654127624) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 105014032031887) (lf 783715955829489692) (lf 105014032031887) (lf 105014032031887)) (node (lf 1056831) (lf 9371909845535072895004) (lf 1056831) (lf 1056831)) (node (lf 14832853205) (lf 88519813513224) (lf 14832853205) (lf 14832853205)) (node (lf 140204578889919) (lf 909805195557945358) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 6789194545579406164104) (lf 783720904101576748) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 119310502125705) (lf 9371927866530652176424) (lf 119310502125705) (lf 119310502125705)) (node (lf 16846266603) (lf 1157559255659610148) (lf 16846266603) (lf 16846266603)) (node (lf 3227943) (lf 9224416956638909235226) (lf 3227943) (lf 3227943)))) (node (node (node (lf 43433863667727) (lf 3490145) (lf 111056177938482) (lf 43433863667727)) (node (lf 64324987412517) (lf 1135017068199903304) (lf 64324987412517) (lf 64324987412517)) (node (lf 7583965257) (lf 8855337975369133785142) (lf 7583965257) (lf 7583965257)) (node (lf 136905641074869) (lf 1157562559026380908) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 14564139161) (lf 756694357259911184) (lf 1126035154961088594) (lf 14564139161)) (node (lf 1126004373065261210) (lf 6198817656675055681552) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8120901657) (lf 9372026965513663807564) (lf 8120901657) (lf 8120901657)) (node (lf 69827243499579) (lf 8707908112678497615880) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1315079681447624741) (lf 981891931620196380) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1515681) (lf 8043618172535514284062) (lf 1515681) (lf 1515681)) (node (lf 6376054815) (lf 78073983025166) (lf 6376054815) (lf 6376054815)) (node (lf 3252619) (lf 7305649328194964455450) (lf 3252619) (lf 3252619))) (node (node (lf 7315365933) (lf 810743601377476654) (lf 7315365933) (lf 7315365933)) (node (lf 181424653697099) (lf 7527172396562072010796) (lf 181424653697099) (lf 181424653697099)) (node (lf 130307900154029) (lf 107762944606258) (lf 130307900154029) (lf 130307900154029)) (node (lf 3326259) (lf 1044925280483164196) (lf 3326259) (lf 3326259)))) (node (node (node (lf 927837191354310794) (lf 3211631) (lf 1126029657402867762) (lf 927837191354310794)) (node (lf 65424767508519) (lf 954876381639639118) (lf 65424767508519) (lf 65424767508519)) (node (lf 5839167571) (lf 9298059835337991585850) (lf 5839167571) (lf 5839167571)) (node (lf 13798732086666477846582) (lf 9224011622776840503304) (lf 13798732086666477846582) (lf 13798732086666477846582))) (node (node (lf 120407194837147) (lf 1135014318145765392) (lf 120407194837147) (lf 120407194837147)) (node (lf 12685107373) (lf 5829873772398985314328) (lf 12685107373) (lf 12685107373)) (node (lf 67626206978123) (lf 9372062998708729348180) (lf 67626206978123) (lf 67626206978123)) (node (lf 9372076526007534436538) (lf 7453223274187839537166) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 100617059377319) (lf 918841536971112478) (lf 100617059377319) (lf 100617059377319)) (node (lf 112163609419970) (lf 9298239963929923944478) (lf 112163609419970) (lf 112163609419970)) (node (lf 1777873) (lf 84671052791834) (lf 1777873) (lf 1777873)) (node (lf 3375377) (lf 882790193923768346) (lf 3375377) (lf 3375377))) (node (node (lf 516143) (lf 837768497676632116) (lf 516143) (lf 516143)) (node (lf 51132458688581) (lf 9372080991117006307372) (lf 51132458688581) (lf 51132458688581)) (node (lf 201218144714798) (lf 891820483057057825) (lf 201218144714798) (lf 201218144714798)) (node (lf 3506497) (lf 1062939679261343780) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 1597579) (lf 3227973) (lf 9076843009546522525732) (lf 1597579)) (node (lf 855780697969049742) (lf 954862087988478004) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 114912724082885) (lf 9371765740242601426990) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584161873) (lf 107762944720964) (lf 7584161873) (lf 7584161873))) (node (node (lf 10035389090458612408328) (lf 3408241) (lf 8560181070686570725444) (lf 10035389090458612408328)) (node (lf 11437512784544570728486) (lf 1080977171206242382) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 6107619411) (lf 8855364999165921312826) (lf 6107619411) (lf 6107619411)) (node (lf 136905775308983) (lf 693629114908885000) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 120409073868939) (lf 878288798956634136) (lf 120409073868939) (lf 120409073868939)) (node (lf 16980091061) (lf 8043492068447412797464) (lf 16980091061) (lf 16980091061)) (node (lf 67626341195851) (lf 9150666044325327929434) (lf 67626341195851) (lf 67626341195851)) (node (lf 68727732019293) (lf 747675606824828942) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1384489) (lf 963877533244899358) (lf 1384489) (lf 1384489)) (node (lf 1468220762757857351) (lf 7895990182247599030312) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1153042465383121056) (lf 1157533966220705818) (lf 1153042465383121056) (lf 1153042465383121056)) (node (lf 3522833) (lf 1062934181702942746) (lf 3522833) (lf 3522833)))) (node (node (node (lf 109962438312073) (lf 3293515) (lf 891803991187963942) (lf 109962438312073)) (node (lf 7583703057) (lf 1116992774085738550) (lf 7583703057) (lf 7583703057)) (node (lf 1695823) (lf 9298086850338686091310) (lf 1695823) (lf 1695823)) (node (lf 7852679251) (lf 1157559257941311558) (lf 7852679251) (lf 7852679251))) (node (node (lf 14295670937) (lf 3473785) (lf 1044943972181098566) (lf 14295670937)) (node (lf 8120639541) (lf 1117010366271782998) (lf 8120639541) (lf 8120639541)) (node (lf 134705007206597) (lf 9371864833728054919240) (lf 134705007206597) (lf 134705007206597)) (node (lf 113643749955258445950943288) (lf 7453232278088559411208) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1548445) (lf 981891931351760920) (lf 1548445) (lf 1548445)) (node (lf 12819325103) (lf 9371702679952213475356) (lf 12819325103) (lf 12819325103)) (node (lf 1810525) (lf 141304022384673) (lf 1810525) (lf 1810525)) (node (lf 9445872513899808129212) (lf 1107963581577969678) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 128104447402149) (lf 927833893154439208) (lf 128104447402149) (lf 128104447402149)) (node (lf 57730333745161) (lf 7822338313941447966760) (lf 57730333745161) (lf 57730333745161)) (node (lf 1621357445551554600) (lf 891802890870751265) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3473695) (lf 9076689881661633511450) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13758734481) (lf 3408215) (lf 1062957271447273522) (lf 13758734481)) (node (lf 63225878454323) (lf 918844286085726280) (lf 63225878454323) (lf 63225878454323)) (node (lf 936862535504150670) (lf 9371864822732938641460) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 68727597867093) (lf 141303619682386) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1253401) (lf 3359103) (lf 9076861044835752968266) (lf 1253401)) (node (lf 4228341811) (lf 1135043458626453624) (lf 4228341811) (lf 4228341811)) (node (lf 135254427492550) (lf 8855365009061525962828) (lf 135254427492550) (lf 135254427492550)) (node (lf 9445854497302006923448) (lf 882780299258789896) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 270365) (lf 900809546141335580) (lf 270365) (lf 270365)) (node (lf 96718788214909369626001440) (lf 9298239962830412316700) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832803997) (lf 1157559253780561928) (lf 14832803997) (lf 14832803997)) (node (lf 2105473) (lf 1098956382189273102) (lf 2105473) (lf 2105473))) (node (node (lf 8560118009301034107016) (lf 927836092177694764) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 128106595131529) (lf 9372062974519473537064) (lf 128106595131529) (lf 128106595131529)) (node (lf 68727060930637) (lf 1157532867514368038) (lf 68727060930637) (lf 68727060930637)) (node (lf 3522857) (lf 9224470999834437779482) (lf 3522857) (lf 3522857)))) (node (node (node (lf 87420906365067) (lf 3228003) (lf 1126010965704917042) (lf 87420906365067)) (node (lf 11363716799950966136868) (lf 954875282128011340) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16174948559) (lf 9150512902146787754038) (lf 16174948559) (lf 16174948559)) (node (lf 1135041812513849524) (lf 5682236760618164142088) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 32437673631771) (lf 837759150552727568) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094124085) (lf 8043618164838932889616) (lf 4094124085) (lf 4094124085)) (node (lf 14564368585) (lf 9371909873022863589454) (lf 14564368585) (lf 14564368585)) (node (lf 140204713140467) (lf 6125012664882062114830) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 1315079681447624741) (lf 1144003926019784732) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 9445588753034933305504) (lf 9298077834343338311710) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 778329) (lf 88520216166414) (lf 778329) (lf 778329)) (node (lf 3482023) (lf 9002749782979330211866) (lf 3482023) (lf 3482023))) (node (node (lf 12684992677) (lf 927837191689322542) (lf 12684992677) (lf 12684992677)) (node (lf 129207314784459) (lf 9371864818334892130348) (lf 129207314784459) (lf 129207314784459)) (node (lf 1135039063399416012) (lf 111055640870945) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3506487) (lf 7305793448880598712356) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 40133852274697) (lf 3211591) (lf 91264968441894) (lf 40133852274697)) (node (lf 855780697969049742) (lf 1080962877555081268) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 13758980293) (lf 9297996778346138517550) (lf 13758980293) (lf 13758980293)) (node (lf 111225898279994892218925104) (lf 1157554859760517188) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 97316511015049) (lf 3506545) (lf 1098986069003223108) (lf 97316511015049)) (node (lf 12819292327) (lf 1144027565989544014) (lf 12819292327) (lf 12819292327)) (node (lf 1744981) (lf 8855419042361449857082) (lf 1744981) (lf 1744981)) (node (lf 1144050661371822262) (lf 6125057697579801018376) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 981886983818403978) (lf 783715955561054232) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1564735) (lf 8043618169236979400728) (lf 1564735) (lf 1564735)) (node (lf 67626072694811) (lf 9372081016405773746266) (lf 67626072694811) (lf 67626072694811)) (node (lf 114852675792889672658419772) (lf 747675608972312590) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 57727112241189) (lf 1116982328389730334) (lf 57727112241189) (lf 57727112241189)) (node (lf 118211393167559) (lf 7379517376979811090472) (lf 118211393167559) (lf 118211393167559)) (node (lf 1925283) (lf 84671053053978) (lf 1925283) (lf 1925283)) (node (lf 3473689) (lf 7305793443383040573466) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1663115) (lf 3440973) (lf 9224281855247157641254) (lf 1663115)) (node (lf 16174686383) (lf 900822190994817082) (lf 16174686383) (lf 16174686383)) (node (lf 43435743043599) (lf 9150548926545760272430) (lf 43435743043599) (lf 43435743043599)) (node (lf 7986896947) (lf 141300800831562) (lf 7986896947) (lf 7986896947))) (node (node (lf 116560313417880) (lf 3219847) (lf 1126008766681727046) (lf 116560313417880)) (node (lf 12416639157) (lf 1144031966183538774) (lf 12416639157) (lf 12416639157)) (node (lf 1098999269854716100) (lf 9371900862525073948744) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 136905775554793) (lf 9076545756577952743432) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 34636696870927) (lf 1135014318682636312) (lf 34636696870927) (lf 34636696870927)) (node (lf 12819292319) (lf 9297996768450533867548) (lf 12819292319) (lf 12819292319)) (node (lf 6241869853) (lf 1157515273314795528) (lf 6241869853) (lf 6241869853)) (node (lf 69827243728991) (lf 882783597793673230) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 128105521160359) (lf 981891932425502760) (lf 128105521160359) (lf 128105521160359)) (node (lf 114912455614661) (lf 9371873823335123632168) (lf 114912455614661) (lf 114912455614661)) (node (lf 132506789159081) (lf 1157536165915082788) (lf 132506789159081) (lf 132506789159081)) (node (lf 3195173) (lf 9224281848650087874586) (lf 3195173) (lf 3195173)))) (node (node (node (lf 112161729937546) (lf 3440987) (lf 909835981346619442) (lf 112161729937546)) (node (lf 7717969971) (lf 954873083104755784) (lf 7717969971) (lf 7717969971)) (node (lf 1712209) (lf 9150666023434607001652) (lf 1712209) (lf 1712209)) (node (lf 13724936103172250681428) (lf 141304022384722) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 10330573028833030774792) (lf 3473791) (lf 1108013059601662034) (lf 10330573028833030774792)) (node (lf 8254873651) (lf 1144052856904466556) (lf 8254873651) (lf 8254873651)) (node (lf 8120901719) (lf 9371900864724097204300) (lf 8120901719) (lf 8120901719)) (node (lf 69827377979483) (lf 909801897023062024) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1319069) (lf 927831143905607708) (lf 1319069) (lf 1319069)) (node (lf 1564833) (lf 7379454321087469649950) (lf 1564833) (lf 1564833)) (node (lf 9298154428528259072156) (lf 1157562552315494408) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 1056881) (lf 9003056021156922195982) (lf 1056881) (lf 1056881))) (node (node (lf 19998916652) (lf 981879287706239020) (lf 19998916652) (lf 19998916652)) (node (lf 7969930299079227113608) (lf 8855220876281263800364) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1639378441600868428) (lf 91270270304294) (lf 1639378441600868428) (lf 1639378441600868428)) (node (lf 3309867) (lf 7453232293481722200100) (lf 3309867) (lf 3309867)))) (node (node (node (lf 96217938911371) (lf 3178857) (lf 135247849734194) (lf 96217938911371)) (node (lf 12685058213) (lf 981896882039767116) (lf 12685058213) (lf 12685058213)) (node (lf 14027432081) (lf 9371909859828724056118) (lf 14027432081) (lf 14027432081)) (node (lf 69827109511255) (lf 7231763262812585050120) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 50031738724379) (lf 954852740864573456) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094074925) (lf 9371864802941729341456) (lf 4094074925) (lf 4094074925)) (node (lf 14564270233) (lf 9298239990318203011150) (lf 14564270233) (lf 14564270233)) (node (lf 139105067032763) (lf 693632413443768334) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 98967590576290) (lf 810737553727979550) (lf 98967590576290) (lf 98967590576290)) (node (lf 1613893) (lf 9371873817837565493278) (lf 1613893) (lf 1613893)) (node (lf 729169) (lf 1157559254183215118) (lf 729169) (lf 729169)) (node (lf 3211529) (lf 7231871359099246788634) (lf 3211529) (lf 3211529))) (node (node (lf 1062952877965025444) (lf 981880387217866798) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 8634058124478226456770) (lf 9371900847131911159852) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1135039063399170220) (lf 17247649842) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3473723) (lf 7453376408669798318116) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1188989886728962057) (lf 3424585) (lf 1107976775717503014) (lf 1188989886728962057)) (node (lf 3288719401) (lf 837769597188259894) (lf 3288719401) (lf 3288719401)) (node (lf 130306155323589) (lf 9150485876150976970798) (lf 130306155323589) (lf 130306155323589)) (node (lf 132506789224625) (lf 909835987185123398) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14026940553) (lf 3342709) (lf 9224471022924181962820) (lf 14026940553)) (node (lf 1107989974287311014) (lf 981901280086278228) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 64327403610181) (lf 9150666026733141884986) (lf 64327403610181) (lf 64327403610181)) (node (lf 2039929) (lf 7453223270889304653832) (lf 2039929) (lf 2039929))) (node (node (lf 10478164998020239958042) (lf 837759151089598488) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 8523341883) (lf 9372026936926361485336) (lf 8523341883) (lf 8523341883)) (node (lf 138003542139083) (lf 9372081032898448162936) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067245805) (lf 9224119712466432475150) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 57727112241161) (lf 774711505823563816) (lf 57727112241161) (lf 57727112241161)) (node (lf 1646665) (lf 8043618178033072422952) (lf 1646665) (lf 1646665)) (node (lf 133056612024482) (lf 1157559254988521498) (lf 133056612024482) (lf 133056612024482)) (node (lf 3391773) (lf 9002893898167406329882) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10537279627) (lf 3227987) (lf 1107976775717765158) (lf 10537279627)) (node (lf 11879653521) (lf 963872585778118714) (lf 11879653521) (lf 11879653521)) (node (lf 5302181903) (lf 9150666020136072118318) (lf 5302181903) (lf 5302181903)) (node (lf 16577896691) (lf 1157559258209747018) (lf 16577896691) (lf 16577896691))) (node (node (lf 14429708441) (lf 3342715) (lf 9224434995226674561094) (lf 14429708441)) (node (lf 12416622761) (lf 1117012567442522202) (lf 12416622761) (lf 12416622761)) (node (lf 65427317907539) (lf 9298140907827865796680) (lf 65427317907539) (lf 65427317907539)) (node (lf 136905775456441) (lf 74772294025224) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10551960982613844549646) (lf 756694358065217564) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 17114325151) (lf 9298077833243826683932) (lf 17114325151) (lf 17114325151)) (node (lf 8389369933) (lf 909815644542287880) (lf 8389369933) (lf 8389369933)) (node (lf 8523800671) (lf 8560181040999756775438) (lf 8523800671) (lf 8523800671))) (node (node (lf 128104447385737) (lf 1134999476013858856) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107132035271) (lf 9150548923247225389096) (lf 128107132035271) (lf 128107132035271)) (node (lf 131957033337000) (lf 1044925280483049505) (lf 131957033337000) (lf 131957033337000)) (node (lf 3326245) (lf 1107970178647998490) (lf 3326245) (lf 3326245)))) (node (node (node (lf 25840603766799) (lf 3408225) (lf 1098987168514752562) (lf 25840603766799)) (node (lf 31339638579237) (lf 981894683016511560) (lf 31339638579237) (lf 31339638579237)) (node (lf 5436448841) (lf 8043618185729653817398) (lf 5436448841) (lf 5436448841)) (node (lf 134706483601589) (lf 1157562558757945448) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1777817) (lf 878285499884830736) (lf 1126029657402867794) (lf 1777817)) (node (lf 138001528610971) (lf 6420151563962208682000) (lf 138001528610971) (lf 138001528610971)) (node (lf 5973385241) (lf 9298140910026889052236) (lf 5973385241) (lf 5973385241)) (node (lf 68727731871803) (lf 1098953083654389768) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1368227) (lf 963859940924637212) (lf 1368227) (lf 1368227)) (node (lf 1548449) (lf 7600842271570151194654) (lf 1548449) (lf 1548449)) (node (lf 6376087583) (lf 747686058359308302) (lf 6376087583) (lf 6376087583)) (node (lf 2105585) (lf 9224470993237368012814) (lf 2105585) (lf 2105585))) (node (node (lf 7315267629) (lf 1135001675037114412) (lf 7315267629) (lf 7315267629)) (node (lf 8560262142083443753096) (lf 9371765739143089799212) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 139104396091627) (lf 1157559255793827878) (lf 139104396091627) (lf 139104396091627)) (node (lf 3506477) (lf 891802890870865956) (lf 3506477) (lf 3506477)))) (node (node (node (lf 783713206245908618) (lf 3178861) (lf 1108013059601662002) (lf 783713206245908618)) (node (lf 1098981675520925860) (lf 1135019269370642508) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 8855378520966094717072) (lf 9372062982216054931510) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 69826975260727) (lf 8559928836122088685576) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 6107389979) (lf 1080953530431176720) (lf 6107389979) (lf 6107389979)) (node (lf 8389107757) (lf 9372026932528314974224) (lf 8389107757) (lf 8389107757)) (node (lf 51133398278219) (lf 9371909876321398472788) (lf 51133398278219) (lf 51133398278219)) (node (lf 9372081034555501002938) (lf 6125057700878335901710) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 161631296618535) (lf 900809546275553310) (lf 161631296618535) (lf 161631296618535)) (node (lf 178126521434181) (lf 9150566932148176764958) (lf 178126521434181) (lf 178126521434181)) (node (lf 1810641) (lf 1157516374034399258) (lf 1810641) (lf 1810641)) (node (lf 3244303) (lf 8707610884998695272474) (lf 3244303) (lf 3244303))) (node (node (lf 3154436111) (lf 1135002774548742190) (lf 3154436111) (lf 3154436111)) (node (lf 1679437) (lf 9150666019036560490540) (lf 1679437) (lf 1679437)) (node (lf 8523472943) (lf 141303753916466) (lf 8523472943) (lf 8523472943)) (node (lf 3408193) (lf 909817290185850916) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 110512261243017) (lf 3162443) (lf 882796791933206566) (lf 110512261243017)) (node (lf 3288702993) (lf 954863187500105782) (lf 3288702993) (lf 3288702993)) (node (lf 14832738501) (lf 9371864819434403758126) (lf 14832738501) (lf 14832738501)) (node (lf 9445818463007429755056) (lf 108860308865094) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 679963) (lf 3375481) (lf 8707773038774536716358) (lf 679963)) (node (lf 3825655833) (lf 1135023667417153620) (lf 3825655833) (lf 3825655833)) (node (lf 12544308438262711230532) (lf 9372080998813587701818) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 66528440295513) (lf 9076536749378697986056) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 12684861595) (lf 927831143637172248) (lf 12684861595) (lf 12684861595)) (node (lf 4228243487) (lf 6862900449926877265948) (lf 4228243487) (lf 4228243487)) (node (lf 120960977551514) (lf 17247649825) (lf 120960977551514) (lf 120960977551514)) (node (lf 139105067180221) (lf 78070828908558) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 89464347826477860678565896) (lf 837761900606865448) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 57729796874311) (lf 7600959370658021179432) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129453998121) (lf 1157516374705487908) (lf 62129453998121) (lf 62129453998121)) (node (lf 3522845) (lf 891797394118197274) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13758603403) (lf 3424597) (lf 891820483057057842) (lf 13758603403)) (node (lf 32439284441139) (lf 1116994973108994106) (lf 32439284441139) (lf 32439284441139)) (node (lf 114912858300559) (lf 9371765743541136310324) (lf 114912858300559) (lf 114912858300559)) (node (lf 2007157) (lf 141302814277714) (lf 2007157) (lf 2007157))) (node (node (lf 14362591384) (lf 3441021) (lf 1098989367538106442) (lf 14362591384)) (node (lf 16711622825) (lf 1135039058432458864) (lf 16711622825) (lf 16711622825)) (node (lf 135804250415303) (lf 9372026963314640552008) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905641107641) (lf 1107960283043086344) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12819095695) (lf 878297595318222876) (lf 12819095695) (lf 12819095695)) (node (lf 499769) (lf 8855419025868775440412) (lf 499769) (lf 499769)) (node (lf 14832853197) (lf 74775448403976) (lf 14832853197) (lf 14832853197)) (node (lf 140754603163894) (lf 8560199055398266290190) (lf 140754603163894) (lf 140754603163894))) (node (node (lf 8560118009301034123428) (lf 810742501865848876) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128106595147913) (lf 9150666016837537234984) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726091) (lf 1157560355171254308) (lf 15906726091) (lf 15906726091)) (node (lf 3309863) (lf 9003074042152501477402) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1215997190170869775) (lf 3514795) (lf 1044946171204288562) (lf 1215997190170869775)) (node (lf 64325255864357) (lf 1135017070347386952) (lf 64325255864357) (lf 64325255864357)) (node (lf 5436416017) (lf 9150485880549023481910) (lf 5436416017) (lf 5436416017)) (node (lf 139104664330421) (lf 1157560360539963508) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12416393353) (lf 774708755769425936) (lf 9224435013918372233320) (lf 12416393353)) (node (lf 1126004373065261210) (lf 8043492064049366286352) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564384981) (lf 9298276018015710412876) (lf 14564384981) (lf 14564384981)) (node (lf 67627683373115) (lf 9003056017858387312648) (lf 67627683373115) (lf 67627683373115))) (node (node (lf 1315079681447624741) (lf 1080953531236483100) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 2105529) (lf 9297996769550045495326) (lf 2105529) (lf 2105529)) (node (lf 8523604047) (lf 882794047180668942) (lf 8523604047) (lf 8523604047)) (node (lf 3318163) (lf 7453223280784909303834) (lf 3318163) (lf 3318163))) (node (node (lf 11068532865974057410596) (lf 819750800632234030) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 181425459003467) (lf 9298059827641410191404) (lf 181425459003467) (lf 181425459003467)) (node (lf 139104396091597) (lf 141300398063666) (lf 139104396091597) (lf 139104396091597)) (node (lf 3391797) (lf 1062939679261081636) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1187857) (lf 3244399) (lf 1108019656671526962) (lf 1187857)) (node (lf 34638307680295) (lf 954876383787122766) (lf 34638307680295) (lf 34638307680295)) (node (lf 63228026200147) (lf 9371846811632964010042) (lf 63228026200147) (lf 63228026200147)) (node (lf 13798705064518622036022) (lf 6051225685288554807304) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 120409073885339) (lf 1144003925214478352) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685107357) (lf 8043483061248158040088) (lf 12685107357) (lf 12685107357)) (node (lf 51133398212635) (lf 9372081013107238862932) (lf 51133398212635) (lf 51133398212635)) (node (lf 2072701) (lf 738668409717555214) (lf 2072701) (lf 2072701))) (node (node (lf 819750800968704162) (lf 927831144039825438) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 116561655931074) (lf 9372062969021915398174) (lf 116561655931074) (lf 116561655931074)) (node (lf 2105561) (lf 141297579343898) (lf 2105561) (lf 2105561)) (node (lf 3408145) (lf 891797393312727066) (lf 3408145) (lf 3408145))) (node (node (lf 385039) (lf 900818892459933748) (lf 385039) (lf 385039)) (node (lf 59928551710789) (lf 7822230230848925761582) (lf 59928551710789) (lf 59928551710789)) (node (lf 201219084238894) (lf 891820487016497220) (lf 201219084238894) (lf 201219084238894)) (node (lf 3522881) (lf 1098968476817178660) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 13020446858) (lf 3293509) (lf 882796790993535014) (lf 13020446858)) (node (lf 104465417232550) (lf 963869287243235380) (lf 104465417232550) (lf 104465417232550)) (node (lf 130306155323595) (lf 7600896323561772761134) (lf 130306155323595) (lf 130306155323595)) (node (lf 7584161841) (lf 107760797237316) (lf 7584161841) (lf 7584161841))) (node (node (lf 9731956873) (lf 3441009) (lf 909834882371895364) (lf 9731956873)) (node (lf 12416639143) (lf 1117005968225271886) (lf 12416639143) (lf 12416639143)) (node (lf 7718232147) (lf 9298086856935755857978) (lf 7718232147) (lf 7718232147)) (node (lf 135805995245751) (lf 8559982879317617229832) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 837756402579759242) (lf 756694357796782104) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 12684992669) (lf 7822176175558769311768) (lf 12684992669) (lf 12684992669)) (node (lf 67626341195803) (lf 9298239996915272777818) (lf 67626341195803) (lf 67626341195803)) (node (lf 68727732019261) (lf 7231871352502177021966) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 26940786663461) (lf 981874339568369694) (lf 26940786663461) (lf 26940786663461)) (node (lf 179225630408775) (lf 8855220874082240544808) (lf 179225630408775) (lf 179225630408775)) (node (lf 2900082) (lf 1157536165243994138) (lf 2900082) (lf 2900082)) (node (lf 3375385) (lf 1098962979258777626) (lf 3375385) (lf 3375385)))) (node (node (node (lf 900812294652559497) (lf 3342667) (lf 8560181054193896308774) (lf 900812294652559497)) (node (lf 11879702701) (lf 1135007172595253302) (lf 11879702701) (lf 11879702701)) (node (lf 44535523139655) (lf 9371873826633658515502) (lf 44535523139655) (lf 44535523139655)) (node (lf 7852679219) (lf 1157560357452955718) (lf 7852679219) (lf 7852679219))) (node (node (lf 14295670941) (lf 3506553) (lf 1062958370959016006) (lf 14295670941)) (node (lf 3825541145) (lf 1135024764781297750) (lf 3825541145) (lf 3825541145)) (node (lf 14832804037) (lf 8855365006862502707272) (lf 14832804037) (lf 14832804037)) (node (lf 113643749955258445950812216) (lf 747672310437429256) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1810589) (lf 1080953530968047640) (lf 1810589) (lf 1810589)) (node (lf 12819325087) (lf 9371720694350722990108) (lf 12819325087) (lf 12819325087)) (node (lf 6241869909) (lf 725157614459142152) (lf 6241869909) (lf 6241869909)) (node (lf 9445872510601273245884) (lf 1125977980355887118) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 97318121824393) (lf 954855490918711336) (lf 97318121824393) (lf 97318121824393)) (node (lf 99135164195684672269221896) (lf 8043699242826365239336) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1621361843598065704) (lf 891802894830452772) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3490079) (lf 9224263834251578359834) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13758734493) (lf 3424599) (lf 1098986069003108402) (lf 13758734493)) (node (lf 7717953587) (lf 918844288233209928) (lf 7717953587) (lf 7717953587)) (node (lf 114363102478478) (lf 9371900851529957670964) (lf 114363102478478) (lf 114363102478478)) (node (lf 68727597867061) (lf 135250735710290) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1261038684137005064) (lf 3383707) (lf 9224434997425697816650) (lf 1261038684137005064)) (node (lf 4228341787) (lf 1144050655733727352) (lf 4228341787) (lf 4228341787)) (node (lf 1777753) (lf 9298086866831360507980) (lf 1777753) (lf 1777753)) (node (lf 9445854496202495295672) (lf 8560172030501967134728) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 270361) (lf 900827138327379996) (lf 270361) (lf 270361)) (node (lf 1564861) (lf 9372026939125384740892) (lf 1564861) (lf 1564861)) (node (lf 16980353229) (lf 1107974028146950152) (lf 16980353229) (lf 16980353229)) (node (lf 1056895) (lf 1107963581578231822) (lf 1056895) (lf 1056895))) (node (node (lf 3959808045) (lf 927848737165393964) (lf 3959808045) (lf 3959808045)) (node (lf 128107132035209) (lf 9372080988917983051816) (lf 128107132035209) (lf 128107132035209)) (node (lf 68727060930605) (lf 1157533967026012198) (lf 68727060930605) (lf 68727060930605)) (node (lf 3162411) (lf 9224480007033692536858) (lf 3162411) (lf 3162411)))) (node (node (node (lf 96217938927759) (lf 3260771) (lf 127550328815666) (lf 96217938927759)) (node (lf 12416622757) (lf 963882481382768716) (lf 12416622757) (lf 12416622757)) (node (lf 14027448465) (lf 9371873831031705026614) (lf 14027448465) (lf 14027448465)) (node (lf 1135043461982617780) (lf 6051171642093026263048) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 50029859676187) (lf 900809545336029200) (lf 50029859676187) (lf 50029859676187)) (node (lf 4094124077) (lf 9371783738148436525072) (lf 4094124077) (lf 4094124077)) (node (lf 16711885013) (lf 9298140911126400680014) (lf 16711885013) (lf 16711885013)) (node (lf 140204713140459) (lf 693632411296284686) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 99517413531813) (lf 756694358199435294) (lf 99517413531813) (lf 99517413531813)) (node (lf 1614019) (lf 9371864810638310735902) (lf 1614019) (lf 1614019)) (node (lf 778321) (lf 141296774299662) (lf 778321) (lf 778321)) (node (lf 3514795) (lf 9076536759274302636058) (lf 3514795) (lf 3514795))) (node (node (lf 130304812884133) (lf 927848737299611694) (lf 130304812884133) (lf 130304812884133)) (node (lf 120410282221707) (lf 8855364991469339918380) (lf 120410282221707) (lf 120410282221707)) (node (lf 1135039063399415980) (lf 111059332055090) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3359035) (lf 882795692421578788) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 40134926016521) (lf 3227975) (lf 1044926379994791974) (lf 40134926016521)) (node (lf 104465350049934) (lf 1116991674574110772) (lf 104465350049934) (lf 104465350049934)) (node (lf 130306960629963) (lf 9371783754641110941742) (lf 130306960629963) (lf 130306960629963)) (node (lf 132507057856721) (lf 1157559257807093828) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 114908697059465) (lf 3539313) (lf 1107993268392181828) (lf 114908697059465)) (node (lf 135802505322663) (lf 963886879429279828) (lf 135802505322663) (lf 135802505322663)) (node (lf 48933972369477) (lf 9150566947541339553850) (lf 48933972369477) (lf 48933972369477)) (node (lf 1117028513516011702) (lf 738665109035188232) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 981886983952621706) (lf 878297595049787416) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 4228341815) (lf 9371864807339775852568) (lf 4228341815) (lf 4228341815)) (node (lf 67626072629275) (lf 9298276037806919712880) (lf 67626072629275) (lf 67626072629275)) (node (lf 114852675792889672658288700) (lf 8560036925811680657422) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 26940786663433) (lf 1134996726899245086) (lf 26940786663433) (lf 26940786663433)) (node (lf 113263121064130) (lf 8855256902879259574312) (lf 113263121064130) (lf 113263121064130)) (node (lf 1990851) (lf 141297579606042) (lf 1990851) (lf 1990851)) (node (lf 3490073) (lf 882790194863439898) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10403045515) (lf 3457357) (lf 1044926379995054118) (lf 10403045515)) (node (lf 11879686313) (lf 918836589504331834) (lf 11879686313) (lf 11879686313)) (node (lf 6375989323) (lf 9371909855430677545006) (lf 6375989323) (lf 6375989323)) (node (lf 8255332435) (lf 1044946175029739594) (lf 8255332435) (lf 8255332435))) (node (node (lf 14228553880) (lf 3244411) (lf 8707908146763358076998) (lf 14228553880)) (node (lf 12416639145) (lf 1080983768276009050) (lf 12416639145) (lf 12416639145)) (node (lf 1761367) (lf 8855401035659521736776) (lf 1761367) (lf 1761367)) (node (lf 136905775554777) (lf 882780298319118344) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 52231030431771) (lf 1144003925751349272) (lf 52231030431771) (lf 52231030431771)) (node (lf 17114325175) (lf 9371783744745506291740) (lf 17114325175) (lf 17114325175)) (node (lf 6241820749) (lf 1157516372826439688) (lf 6241820749) (lf 6241820749)) (node (lf 69827243728959) (lf 8560172033800502018062) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 128104447402121) (lf 1080956280485314600) (lf 128104447402121) (lf 128104447402121)) (node (lf 119310502125765) (lf 8043735271623384268840) (lf 119310502125765) (lf 119310502125765)) (node (lf 136904835670185) (lf 90165456699425) (lf 136904835670185) (lf 136904835670185)) (node (lf 3227941) (lf 1044919782925287450) (lf 3227941) (lf 3227941)))) (node (node (node (lf 112161730035850) (lf 3539291) (lf 108857154650162) (lf 112161730035850)) (node (lf 7718002739) (lf 963880282359513160) (lf 7718002739) (lf 7718002739)) (node (lf 5436465229) (lf 9372026952319524274228) (lf 5436465229) (lf 5436465229)) (node (lf 13724936103172250681396) (lf 1157554862176436328) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 10330573028833030774792) (lf 3506559) (lf 1126027458379579474) (lf 10330573028833030774792)) (node (lf 8254873627) (lf 5756068777307456864272) (lf 8254873627) (lf 8254873627)) (node (lf 5973401625) (lf 9298122895628379537484) (lf 5973401625) (lf 5973401625)) (node (lf 69827377979451) (lf 8560199052099731406856) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1319065) (lf 927848736091652124) (lf 1319065) (lf 1319065)) (node (lf 2105535) (lf 8043537107742221467678) (lf 2105535) (lf 2105535)) (node (lf 6376087639) (lf 693632416597884942) (lf 6376087639) (lf 6376087639)) (node (lf 2105599) (lf 9076842997451894620174) (lf 2105599) (lf 2105599))) (node (node (lf 19998916654) (lf 981891932693938220) (lf 19998916654) (lf 19998916654)) (node (lf 8560226109437932765320) (lf 9297942734051098345516) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1639378441600868396) (lf 141298384912422) (lf 1639378441600868396) (lf 1639378441600868396)) (node (lf 3326251) (lf 747687703600218148) (lf 3326251) (lf 3326251)))) (node (node (node (lf 113810124955787) (lf 3211625) (lf 137447141425202) (lf 113810124955787)) (node (lf 134702859460773) (lf 1080976071694614604) (lf 134702859460773) (lf 134702859460773)) (node (lf 16174948553) (lf 9371927874227233570870) (lf 16174948553) (lf 16174948553)) (node (lf 69827109511223) (lf 7305550239107557474312) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 3959676955) (lf 963859940119330832) (lf 3959676955) (lf 3959676955)) (node (lf 4094074909) (lf 9371873810140984098832) (lf 4094074909) (lf 4094074909)) (node (lf 16711884953) (lf 9372026966613175435342) (lf 16711884953) (lf 16711884953)) (node (lf 140204578660539) (lf 8559982882616152113166) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1368103) (lf 819744752982736926) (lf 1368103) (lf 1368103)) (node (lf 46734412161093) (lf 8043735266125826129950) (lf 46734412161093) (lf 46734412161093)) (node (lf 729121) (lf 1157560353694859278) (lf 729121) (lf 729121)) (node (lf 3293449) (lf 7453232287984164061210) (lf 3293449) (lf 3293449))) (node (node (lf 1433647) (lf 981891932828155950) (lf 1433647) (lf 1433647)) (node (lf 8634004080183119200394) (lf 8855419034664868462636) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8523751503) (lf 141302814277682) (lf 8523751503) (lf 8523751503)) (node (lf 3506491) (lf 891802891676336164) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 92919001391241) (lf 3457353) (lf 1125991174495420454) (lf 92919001391241)) (node (lf 3288719377) (lf 900819991971561526) (lf 3288719377) (lf 3288719377)) (node (lf 14027432133) (lf 9371846805035894243374) (lf 14027432133) (lf 14027432133)) (node (lf 1153054011597586640) (lf 1157536168196784198) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 14027202705) (lf 3211639) (lf 9224480030123436720196) (lf 14027202705)) (node (lf 1515577) (lf 1080980469741125716) (lf 1515577) (lf 1515577)) (node (lf 64327672045637) (lf 9298239979323086733370) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528440393833) (lf 738665111182671880) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10478164998020239958042) (lf 878304192119652376) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 4228309039) (lf 9372062965723380514840) (lf 4228309039) (lf 4228309039)) (node (lf 138003542139035) (lf 141300398063649) (lf 138003542139035) (lf 138003542139035)) (node (lf 139105067245789) (lf 882783596854001678) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 57727112224777) (lf 783718705078321192) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535120453701) (lf 9297996775047603634216) (lf 44535120453701) (lf 44535120453701)) (node (lf 1908841) (lf 1107970178647597082) (lf 1908841) (lf 1908841)) (node (lf 3440925) (lf 9076680874462378754074) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11611021451) (lf 3277139) (lf 1125991174495682598) (lf 11611021451)) (node (lf 16174686377) (lf 981886984287633466) (lf 16174686377) (lf 16174686377)) (node (lf 6375989263) (lf 9298239972726016966702) (lf 6375989263) (lf 6375989263)) (node (lf 16846332147) (lf 1157560357721391178) (lf 16846332147) (lf 16846332147))) (node (node (lf 14429905049) (lf 3375485) (lf 9224480031222948347974) (lf 14429905049)) (node (lf 12416622745) (lf 1135026963804553306) (lf 12416622745) (lf 12416622745)) (node (lf 65426781003847) (lf 9371927884122838220872) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905775325369) (lf 1044909887320375304) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10671579279) (lf 774708756574732316) (lf 10671579279) (lf 10671579279)) (node (lf 9371806279240076607646) (lf 9371864809538799108124) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6241755165) (lf 1157536164036034568) (lf 6241755165) (lf 6241755165)) (node (lf 8523800639) (lf 8707754993589701623822) (lf 8523800639) (lf 8523800639))) (node (node (lf 128104984289417) (lf 1135014319756378152) (lf 128104984289417) (lf 128104984289417)) (node (lf 114912455614601) (lf 9150566937645734903848) (lf 114912455614601) (lf 114912455614601)) (node (lf 136355079848104) (lf 1157552658589745188) (lf 136355079848104) (lf 136355079848104)) (node (lf 3162407) (lf 1125984577425915930) (lf 3162407) (lf 3162407)))) (node (node (node (lf 43432789811215) (lf 3440993) (lf 1107994367903711282) (lf 43432789811215)) (node (lf 33538661834789) (lf 1080973872671359048) (lf 33538661834789) (lf 33538661834789)) (node (lf 7583965261) (lf 9297996782744185028662) (lf 7583965261) (lf 7583965261)) (node (lf 139104933028053) (lf 1157559260491448428) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12416393353) (lf 734172510832263184) (lf 1108019656671526994) (lf 12416393353)) (node (lf 104466222637210) (lf 6862873421732043227152) (lf 104466222637210) (lf 104466222637210)) (node (lf 8120901705) (lf 9150666036628746534988) (lf 8120901705) (lf 8120901705)) (node (lf 69827243696219) (lf 1107960283043348488) (lf 69827243696219) (lf 69827243696219))) (node (node (lf 1351717) (lf 963877533110681628) (lf 1351717) (lf 1351717)) (node (lf 2105533) (lf 8043591150937750011934) (lf 2105533) (lf 2105533)) (node (lf 6376054863) (lf 1157516373229092878) (lf 6376054863) (lf 6376054863)) (node (lf 3187075) (lf 6125057707475405668378) (lf 3187075) (lf 3187075))) (node (node (lf 4094009381) (lf 1135014320024813612) (lf 4094009381) (lf 4094009381)) (node (lf 1663051) (lf 8043618180232095678508) (lf 1663051) (lf 1663051)) (node (lf 132507057873069) (lf 1157560355305472038) (lf 132507057873069) (lf 132507057873069)) (node (lf 3162419) (lf 909817289648783396) (lf 3162419) (lf 3162419)))) (node (node (node (lf 927828394321764490) (lf 3244397) (lf 1099008059235991602) (lf 927828394321764490)) (node (lf 1499191) (lf 1144026466477916236) (lf 1499191) (lf 1499191)) (node (lf 50033618231379) (lf 9372080996614564446262) (lf 50033618231379) (lf 50033618231379)) (node (lf 69826975031351) (lf 8707502788712033533960) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 87421711769739) (lf 1116982327450206224) (lf 87421711769739) (lf 87421711769739)) (node (lf 8389107741) (lf 9372062961325334003728) (lf 8389107741) (lf 8389107741)) (node (lf 67626206978131) (lf 9150666041026793046100) (lf 67626206978131) (lf 67626206978131)) (node (lf 9372081034554964132026) (lf 738668407570071566) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 161631833489447) (lf 900827138461597726) (lf 161631833489447) (lf 161631833489447)) (node (lf 178126521466949) (lf 9298140884738121613342) (lf 178126521466949) (lf 178126521466949)) (node (lf 2105565) (lf 84665751052314) (lf 2105565) (lf 2105565)) (node (lf 3293455) (lf 9076545766473557393434) (lf 3293455) (lf 3293455))) (node (node (lf 385063) (lf 1144009973803499566) (lf 385063) (lf 385063)) (node (lf 44535388921925) (lf 9372026947921477763116) (lf 44535388921925) (lf 44535388921925)) (node (lf 201219084517454) (lf 137447141163041) (lf 201219084517454) (lf 201219084517454)) (node (lf 3440961) (lf 9224281854147646013476) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 92369178460297) (lf 3195211) (lf 8560172046994641551398) (lf 92369178460297)) (node (lf 7583703085) (lf 963870386754863158) (lf 7583703085) (lf 7583703085)) (node (lf 15906480325) (lf 8043708253324154880046) (lf 15906480325) (lf 15906480325)) (node (lf 1990771) (lf 141300532396102) (lf 1990771) (lf 1990771))) (node (node (lf 679987) (lf 3408249) (lf 9002920943954426413126) (lf 679987)) (node (lf 8120639543) (lf 1144030864524427348) (lf 8120639543) (lf 8120639543)) (node (lf 134704738771141) (lf 8855355999663247949896) (lf 134704738771141) (lf 134704738771141)) (node (lf 66528440295481) (lf 747672308289945608) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14832345243) (lf 954852741401444376) (lf 14832345243) (lf 14832345243)) (node (lf 8523341871) (lf 8043492070646436053020) (lf 8523341871) (lf 8523341871)) (node (lf 137453719216282) (lf 141302814277665) (lf 137453719216282) (lf 137453719216282)) (node (lf 139104664527069) (lf 1044913185855258638) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 97318121824421) (lf 900812295390167080) (lf 97318121824421) (lf 97318121824421)) (node (lf 57729259986953) (lf 7896107275837910876200) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500509225) (lf 141298250432548) (lf 66527500509225) (lf 66527500509225)) (node (lf 3359007) (lf 8560181047596826542106) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13758734475) (lf 3490133) (lf 909834881834975282) (lf 13758734475)) (node (lf 3691421747) (lf 1135009371618508858) (lf 3691421747) (lf 3691421747)) (node (lf 114912858267791) (lf 8043618184630142189620) (lf 114912858267791) (lf 114912858267791)) (node (lf 68727597867123) (lf 129753177489490) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 117659959279768) (lf 3473789) (lf 1107996566927065162) (lf 117659959279768)) (node (lf 16711622809) (lf 1144046257687216240) (lf 16711622809) (lf 16711622809)) (node (lf 14564384967) (lf 9298276015816687157320) (lf 14564384967) (lf 14564384967)) (node (lf 9445854497302812360920) (lf 1125974681821003784) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 855771900802187406) (lf 810737553593761820) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 499745) (lf 9150566931048665137180) (lf 499745) (lf 499745)) (node (lf 14832853149) (lf 141296371646472) (lf 14832853149) (lf 14832853149)) (node (lf 1153061709118619838) (lf 8707773007988211138574) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 8560081976655523119240) (lf 819749701120606252) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128107132035269) (lf 9298239969427482083368) (lf 128107132035269) (lf 128107132035269)) (node (lf 16846250187) (lf 1125990077601628196) (lf 16846250187) (lf 16846250187)) (node (lf 3326247) (lf 9076861018447473901594) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1216014782356914191) (lf 3539297) (lf 1062960569982206002) (lf 1216014782356914191)) (node (lf 64325524299813) (lf 1144024267454660680) (lf 64325524299813) (lf 64325524299813)) (node (lf 7583965201) (lf 9371846809433940754486) (lf 7583965201) (lf 7583965201)) (node (lf 1135043461982863572) (lf 1157562559563251828) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 14563877001) (lf 783715955024183312) (lf 9224471044914414518380) (lf 14563877001)) (node (lf 137451571470490) (lf 7379454313390888255504) (lf 137451571470490) (lf 137451571470490)) (node (lf 14564384969) (lf 9372062994310682837068) (lf 14564384969) (lf 14564384969)) (node (lf 13946306041455445950522) (lf 9076842994153359736840) (lf 13946306041455445950522) (lf 13946306041455445950522))) (node (node (lf 160531650773029) (lf 1116982328255512604) (lf 160531650773029) (lf 160531650773029)) (node (lf 1450145) (lf 9371783745845017919518) (lf 1450145) (lf 1450145)) (node (lf 6375989279) (lf 1157532865903755278) (lf 6375989279) (lf 6375989279)) (node (lf 3350935) (lf 738675006787321882) (lf 3350935) (lf 3350935))) (node (node (lf 11879686309) (lf 837765199141748782) (lf 11879686309) (lf 11879686309)) (node (lf 181425459019851) (lf 9371846803936382615596) (lf 181425459019851) (lf 181425459019851)) (node (lf 139104396091565) (lf 108856349179937) (lf 139104396091565) (lf 139104396091565)) (node (lf 3424565) (lf 1098968476816916516) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10035389081661512728584) (lf 3285391) (lf 1126034055449444402) (lf 10035389081661512728584)) (node (lf 65424633258023) (lf 963883580894396494) (lf 65424633258023) (lf 65424633258023)) (node (lf 6107603027) (lf 8043699252721969889338) (lf 6107603027) (lf 6107603027)) (node (lf 13798732086116386258998) (lf 6125012661583527231496) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 102815008776331) (lf 734172511369134104) (lf 102815008776331) (lf 102815008776331)) (node (lf 16980091067) (lf 6346391613663047041048) (lf 16980091067) (lf 16980091067)) (node (lf 67626206978075) (lf 9150666042126304673878) (lf 67626206978075) (lf 67626206978075)) (node (lf 68727732084845) (lf 8560027918612425900046) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 95668787273890) (lf 954852741804097566) (lf 95668787273890) (lf 95668787273890)) (node (lf 116561924366530) (lf 9372080983420424912926) (lf 116561924366530) (lf 116561924366530)) (node (lf 1777825) (lf 882790193923629082) (lf 1777825) (lf 1777825)) (node (lf 3440913) (lf 909811792090644506) (lf 3440913) (lf 3440913))) (node (node (lf 3154436111) (lf 918833290969448500) (lf 3154436111) (lf 3154436111)) (node (lf 59929625469003) (lf 9150395804158429397038) (lf 59929625469003) (lf 59929625469003)) (node (lf 1974385) (lf 1157533969039278148) (lf 1974385) (lf 1974385)) (node (lf 3547567) (lf 1107975676206137380) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 1122313) (lf 3342661) (lf 891803990382493734) (lf 1122313)) (node (lf 96768768655502) (lf 981883685752750132) (lf 96768768655502) (lf 96768768655502)) (node (lf 14027432139) (lf 8043618181331607306286) (lf 14027432139) (lf 14027432139)) (node (lf 62129722695761) (lf 141300398178372) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11879456911) (lf 3457393) (lf 1044942872669470788) (lf 11879456911)) (node (lf 135802102669479) (lf 1135020366734786638) (lf 135802102669479) (lf 135802102669479)) (node (lf 7718264915) (lf 9371873833230728282170) (lf 7718264915) (lf 7718264915)) (node (lf 140204310192311) (lf 8707556831907562078216) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 981871590655615114) (lf 774708756306296856) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 16980091053) (lf 7600842268271616311320) (lf 16980091053) (lf 16980091053)) (node (lf 67626072694859) (lf 9298276025712291807322) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727329366077) (lf 7305658328797149446158) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 31338833174565) (lf 981891931754414110) (lf 31338833174565) (lf 31338833174565)) (node (lf 179226167279687) (lf 9150368779262130241576) (lf 179226167279687) (lf 179226167279687)) (node (lf 1990891) (lf 84667898535962) (lf 1990891) (lf 1990891)) (node (lf 3408153) (lf 1107970178647736346) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1171595) (lf 3375437) (lf 9076689888258703278118) (lf 1171595)) (node (lf 11879702697) (lf 1144014371850010678) (lf 11879702697) (lf 11879702697)) (node (lf 52232104534087) (lf 9150539919346505515054) (lf 52232104534087) (lf 52232104534087)) (node (lf 8255365235) (lf 1157562556476244038) (lf 8255365235) (lf 8255365235))) (node (node (lf 12080873624) (lf 3539321) (lf 1098987168514850886) (lf 12080873624)) (node (lf 8120639529) (lf 1135024766928781398) (lf 8120639529) (lf 8120639529)) (node (lf 16443482325) (lf 9298086864632337252424) (lf 16443482325) (lf 16443482325)) (node (lf 113643749955258445145505848) (lf 8560036922513145774088) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14832607389) (lf 1116982327987077144) (lf 14832607389) (lf 14832607389)) (node (lf 17114325179) (lf 9371765730346996776988) (lf 17114325179) (lf 17114325179)) (node (lf 6241869901) (lf 1157509775756574728) (lf 6241869901) (lf 6241869901)) (node (lf 2089087) (lf 7305793436785970806798) (lf 2089087) (lf 2089087))) (node (node (lf 128104984289447) (lf 963862690173468712) (lf 128104984289447) (lf 128104984289447)) (node (lf 99135754527527676485877768) (lf 8855355982071061905448) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136905372803273) (lf 1157533966891794468) (lf 136905372803273) (lf 136905372803273)) (node (lf 3522847) (lf 909811792627712026) (lf 3522847) (lf 3522847)))) (node (node (node (lf 94568470151306) (lf 3359067) (lf 1107993268392067122) (lf 94568470151306)) (node (lf 3959873587) (lf 927851485340483656) (lf 3959873587) (lf 3959873587)) (node (lf 114363102445710) (lf 9371909858729212428340) (lf 114363102445710) (lf 114363102445710)) (node (lf 66528305913909) (lf 141303753916498) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1261056276323049480) (lf 3408255) (lf 1062977062656868434) (lf 1261056276323049480)) (node (lf 8254906427) (lf 1144050657881211000) (lf 8254906427) (lf 8254906427)) (node (lf 5973401685) (lf 9371873843126332932172) (lf 5973401685) (lf 5973401685)) (node (lf 2056315) (lf 891787498513547272) (lf 2056315) (lf 2056315))) (node (node (lf 270353) (lf 918823944650850332) (lf 270353) (lf 270353)) (node (lf 1564857) (lf 9372062967922403770396) (lf 1564857) (lf 1564857)) (node (lf 14832738461) (lf 1157560353292206088) (lf 14832738461) (lf 14832738461)) (node (lf 1056893) (lf 1125977980356149262) (lf 1056893) (lf 1056893))) (node (node (lf 163831125229612) (lf 954857689941966892) (lf 163831125229612) (lf 163831125229612)) (node (lf 128107668906121) (lf 7379481350381815316524) (lf 128107668906121) (lf 128107668906121)) (node (lf 62129722466349) (lf 909818394999078950) (lf 62129722466349) (lf 62129722466349)) (node (lf 3195179) (lf 747687701452734500) (lf 3195179) (lf 3195179)))) (node (node (node (lf 113810124972175) (lf 3309923) (lf 129749620506674) (lf 113810124972175)) (node (lf 134702591025317) (lf 963882483530252364) (lf 134702591025317) (lf 134702591025317)) (node (lf 14027432137) (lf 9371900852629469298742) (lf 14027432137) (lf 14027432137)) (node (lf 2023543) (lf 6124958618387998687240) (lf 2023543) (lf 2023543))) (node (node (lf 3959660571) (lf 918823943845543952) (lf 3959660571) (lf 3959660571)) (node (lf 4094124061) (lf 8043681215233716191248) (lf 4094124061) (lf 4094124061)) (node (lf 14564368537) (lf 9371927887421373104206) (lf 14564368537) (lf 14564368537)) (node (lf 140204713140443) (lf 7305604285601620901902) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 94569275629730) (lf 774708756708950046) (lf 94569275629730) (lf 94569275629730)) (node (lf 1630403) (lf 8043708244528061857822) (lf 1630403) (lf 1630403)) (node (lf 761945) (lf 1157552657113350158) (lf 761945) (lf 761945)) (node (lf 3547567) (lf 9224110711864247484442) (lf 3547567) (lf 3547567))) (node (node (lf 15906218149) (lf 954858789453594670) (lf 15906218149) (lf 15906218149)) (node (lf 129207314800843) (lf 9298086849239174463532) (lf 129207314800843) (lf 129207314800843)) (node (lf 1080994218401956012) (lf 141300800766002) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 3391803) (lf 8560172045895129923620) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 40134926082057) (lf 3293511) (lf 1062940778772709414) (lf 40134926082057)) (node (lf 1450033) (lf 1135006073083625524) (lf 1450033) (lf 1450033)) (node (lf 14832738507) (lf 7600959373956556062766) (lf 14832738507) (lf 14832738507)) (node (lf 132507057856689) (lf 1157560357318737988) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 114910844559503) (lf 3178869) (lf 1126007667170099268) (lf 114910844559503)) (node (lf 16577454263) (lf 963886881576763476) (lf 16577454263) (lf 16577454263)) (node (lf 51132995625029) (lf 9298140900131284402234) (lf 51132995625029) (lf 51132995625029)) (node (lf 1144050661371592886) (lf 7231862342004387381256) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 1286173) (lf 810737553325326360) (lf 1286173) (lf 1286173)) (node (lf 4228341807) (lf 9371873814539030609944) (lf 4228341807) (lf 4228341807)) (node (lf 104576584825608357357961242) (lf 9372063014101892137072) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672121417788) (lf 9002758783581515202574) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 57727649128487) (lf 1135014319085289502) (lf 57727649128487) (lf 57727649128487)) (node (lf 117661167575234) (lf 9150404808059149271080) (lf 117661167575234) (lf 117661167575234)) (node (lf 1990819) (lf 1157552657918656538) (lf 1990819) (lf 1990819)) (node (lf 3522841) (lf 8560172040397571784730) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13624270987) (lf 3490125) (lf 1062940778772971558) (lf 13624270987)) (node (lf 11879686289) (lf 927843788759089210) (lf 11879686289) (lf 11879686289)) (node (lf 5302214671) (lf 9298140893534214635566) (lf 5302214671) (lf 5302214671)) (node (lf 8255332403) (lf 1157552661139882058) (lf 8255332403) (lf 8255332403))) (node (node (lf 14228553884) (lf 3277179) (lf 9003056051943247773766) (lf 14228553884)) (node (lf 12416639129) (lf 1080983770423492698) (lf 12416639129) (lf 12416639129)) (node (lf 65426915254355) (lf 9150548940839411433544) (lf 65426915254355) (lf 65426915254355)) (node (lf 136905775554745) (lf 891787497708077064) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10551960982613844549658) (lf 734173611149213724) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 12819226783) (lf 7822338307344378200092) (lf 12819226783) (lf 12819226783)) (node (lf 8389369941) (lf 1157532865501102088) (lf 8389369941) (lf 8389369941)) (node (lf 8523833439) (lf 9076680867865308987406) (lf 8523833439) (lf 8523833439))) (node (node (lf 97318121808009) (lf 1080971124227833896) (lf 97318121808009) (lf 97318121808009)) (node (lf 128106595147973) (lf 8043744278822639026216) (lf 128106595147973) (lf 128106595147973)) (node (lf 136355549880520) (lf 90168611192868) (lf 136355549880520) (lf 136355549880520)) (node (lf 3260709) (lf 1062934181703204890) (lf 3260709) (lf 3260709)))) (node (node (node (lf 112161730035856) (lf 3318163) (lf 1044943972181000242) (lf 112161730035856)) (node (lf 11289920815357227335731) (lf 963880284506996808) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 5436465225) (lf 9372062981116543303732) (lf 5436465225) (lf 5436465225)) (node (lf 13724918087124272185396) (lf 1157559260223012968) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 1253513) (lf 3539327) (lf 1099008059235991634) (lf 1253513)) (node (lf 94905178124558541550665754) (lf 5829855753602429288464) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5973385289) (lf 8855419052257054507084) (lf 5973385289) (lf 5973385289)) (node (lf 68727732068443) (lf 1044909887320637448) (lf 68727732068443) (lf 68727732068443))) (node (node (lf 1319057) (lf 954852741669879836) (lf 1319057) (lf 1319057)) (node (lf 1548473) (lf 6862963501421172195358) (lf 1548473) (lf 1548473)) (node (lf 6376087631) (lf 738678859104550926) (lf 6376087631) (lf 6376087631)) (node (lf 2105597) (lf 9224416950041839468558) (lf 2105597) (lf 2105597))) (node (node (lf 1417261) (lf 1080958479508570156) (lf 1417261) (lf 1417261)) (node (lf 8560262138234951729288) (lf 9371729710346070769708) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1639371844329504812) (lf 1157552658723962918) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3391789) (lf 8560036937906308562980) (lf 3391789) (lf 3391789)))) (node (node (node (lf 113811198697611) (lf 3309929) (lf 1062977062656868402) (lf 113811198697611)) (node (lf 16443220149) (lf 1117004868713644108) (lf 16443220149) (lf 16443220149)) (node (lf 14027399313) (lf 9150666024534118629430) (lf 14027399313) (lf 14027399313)) (node (lf 66528440148023) (lf 7453124191697502322696) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 6107160603) (lf 981874338628845584) (lf 6107160603) (lf 6107160603)) (node (lf 8389107765) (lf 9371900831738748370960) (lf 8389107765) (lf 8389107765)) (node (lf 9150562459341049888920) (lf 9372062995410194464846) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 9372081034555501134042) (lf 8707556835206096961550) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 30239724216359) (lf 837759151492251678) (lf 30239724216359) (lf 30239724216359)) (node (lf 1459212463857270853) (lf 8043744273325080887326) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 106390194915959185433296928) (lf 1157562552718147598) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3326217) (lf 747682206042079258) (lf 3326217) (lf 3326217))) (node (node (lf 401455) (lf 1080959579020197934) (lf 401455) (lf 401455)) (node (lf 8634058123378647646346) (lf 9298140892434703007788) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8523751471) (lf 141303082745906) (lf 8523751471) (lf 8523751471)) (node (lf 3350935) (lf 8560181053094384680996) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 110511187435657) (lf 3490121) (lf 7305793449980110340134) (lf 110511187435657)) (node (lf 7583703087) (lf 918834390481076278) (lf 7583703087) (lf 7583703087)) (node (lf 15906513101) (lf 8043699246124900122670) (lf 15906513101) (lf 15906513101)) (node (lf 1153054011597390000) (lf 108857154650145) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 7674638256168252850312) (lf 3252619) (lf 909835981883523142) (lf 7674638256168252850312)) (node (lf 3825655861) (lf 1117009266760155220) (lf 3825655861) (lf 3825655861)) (node (lf 12544200349672429731908) (lf 9298276008120105762874) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 66528440393817) (lf 8560027915313891016712) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1279072875734892573) (lf 900809545872900120) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 4228309023) (lf 9372080980121890029592) (lf 4228309023) (lf 4228309023)) (node (lf 138003407790235) (lf 141300532297761) (lf 138003407790235) (lf 138003407790235)) (node (lf 139105067245757) (lf 891790796242960398) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 57728185999369) (lf 810740302842593320) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729259987013) (lf 9371783751342576058408) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642313) (lf 1107970179386490906) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473693) (lf 9224254827052323602458) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13758505099) (lf 3293523) (lf 8707908129171172032550) (lf 13758505099)) (node (lf 16174686353) (lf 981891933633462330) (lf 16174686353) (lf 16174686353)) (node (lf 100948774286038799349235726) (lf 9372062977818008420398) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16846348531) (lf 1157562556744679498) (lf 16846348531) (lf 16846348531))) (node (node (lf 14429905055) (lf 3391869) (lf 1044946171204354122) (lf 14429905055)) (node (lf 16711622837) (lf 1144034163059310682) (lf 16711622837) (lf 16711622837)) (node (lf 12618104422856315822162) (lf 9150666034429723279432) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 136905641238745) (lf 1062924286098292744) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12819095707) (lf 878296495806578716) (lf 12819095707) (lf 12819095707)) (node (lf 516157) (lf 9298113862040845713436) (lf 516157) (lf 516157)) (node (lf 8389369885) (lf 74772293885960) (lf 8389369885) (lf 8389369885)) (node (lf 115457138711704186634616894) (lf 9076689875064563744782) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 128105521160329) (lf 1144006675268616232) (lf 128105521160329) (lf 128105521160329)) (node (lf 128107668906183) (lf 9298140890235679752232) (lf 128107668906183) (lf 128107668906183)) (node (lf 1117024664621220008) (lf 1157554857613033508) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3211559) (lf 8707908122574102265882) (lf 3211559) (lf 3211559)))) (node (node (node (lf 43433863553039) (lf 3473761) (lf 1126008766681628722) (lf 43433863553039)) (node (lf 64325524299827) (lf 1117002669690388552) (lf 64325524299827) (lf 64325524299827)) (node (lf 5436448785) (lf 7600959378354602573878) (lf 5436448785) (lf 5436448785)) (node (lf 139104933028021) (lf 1157560360003092588) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14563877001) (lf 734173610343907344) (lf 1126034055449444434) (lf 14563877001)) (node (lf 137451705696443) (lf 9371648630159615164432) (lf 137451705696443) (lf 137451705696443)) (node (lf 5973286937) (lf 9298239989218691383372) (lf 5973286937) (lf 5973286937)) (node (lf 69827243696187) (lf 1125974681821265928) (lf 69827243696187) (lf 69827243696187))) (node (node (lf 29140078370853) (lf 981874339434151964) (lf 29140078370853) (lf 29140078370853)) (node (lf 1515697) (lf 8043600158137004769310) (lf 1515697) (lf 1515697)) (node (lf 8523604055) (lf 78068681285646) (lf 8523604055) (lf 8523604055)) (node (lf 3219847) (lf 738675004639838234) (lf 3219847) (lf 3219847))) (node (node (lf 7315234853) (lf 1144008874291871788) (lf 7315234853) (lf 7315234853)) (node (lf 50033081294923) (lf 9371783753541599313964) (lf 50033081294923) (lf 50033081294923)) (node (lf 139104127639757) (lf 1157562554328760358) (lf 139104127639757) (lf 139104127639757)) (node (lf 3227955) (lf 90165456814116) (lf 3227955) (lf 3227955)))) (node (node (node (lf 927837190414786698) (lf 3342701) (lf 1108015258624950322) (lf 927837190414786698)) (node (lf 31339772796967) (lf 1144026468625399884) (lf 31339772796967) (lf 31339772796967)) (node (lf 63227757764691) (lf 8043681238323460374586) (lf 63227757764691) (lf 63227757764691)) (node (lf 13798732086666477846614) (lf 9076437670186895654920) (lf 13798732086666477846614) (lf 13798732086666477846614))) (node (node (lf 102815008792731) (lf 1134996725959720976) (lf 102815008792731) (lf 102815008792731)) (node (lf 12685107381) (lf 9372080975723843518480) (lf 12685107381) (lf 12685107381)) (node (lf 51133398278171) (lf 9372026969911710318676) (lf 51133398278171) (lf 51133398278171)) (node (lf 9298289549712696230074) (lf 7305649321597894688782) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 161631833538599) (lf 918823944785068062) (lf 161631833538599) (lf 161631833538599)) (node (lf 117111747322053) (lf 9371927861033094037534) (lf 117111747322053) (lf 117111747322053)) (node (lf 1810593) (lf 88521021210650) (lf 1810593) (lf 1810593)) (node (lf 3326223) (lf 9224119719063502241818) (lf 3326223) (lf 3326223))) (node (node (lf 4228243471) (lf 819754099167117364) (lf 4228243471) (lf 4228243471)) (node (lf 59928820162635) (lf 9372062976718496792620) (lf 59928820162635) (lf 59928820162635)) (node (lf 201219084517422) (lf 141304022384690) (lf 201219084517422) (lf 201219084517422)) (node (lf 3473729) (lf 1044925280483426340) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 109961364504713) (lf 3244363) (lf 9076680881059448520742) (lf 109961364504713)) (node (lf 3288670225) (lf 981884785264377910) (lf 3288670225) (lf 3288670225)) (node (lf 15906611405) (lf 8855364992568851546158) (lf 15906611405) (lf 15906611405)) (node (lf 7986913395) (lf 1157552660871446598) (lf 7986913395) (lf 7986913395))) (node (node (lf 12147990681) (lf 3424633) (lf 9076707920249398837318) (lf 12147990681)) (node (lf 3825639465) (lf 981902377450422358) (lf 3825639465) (lf 3825639465)) (node (lf 14564368581) (lf 9150503904843137646664) (lf 14564368581) (lf 14564368581)) (node (lf 66528306077785) (lf 7231871349203642138632) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12684861595) (lf 963859940656201752) (lf 12684861595) (lf 12684861595)) (node (lf 8523341855) (lf 9371657643955939688476) (lf 8523341855) (lf 8523341855)) (node (lf 1126020867820175514) (lf 141303619682337) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 9445872513900345131228) (lf 1062927584633176078) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 101716168335525) (lf 900827139132686376) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729259970569) (lf 9298059825442386935848) (lf 57729259970569) (lf 57729259970569)) (node (lf 1621361844068098120) (lf 882795691481792545) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3408159) (lf 8707755000186771390490) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11611119761) (lf 3539285) (lf 107757643006002) (lf 11611119761)) (node (lf 63225610018867) (lf 1135014320964337722) (lf 63225610018867) (lf 63225610018867)) (node (lf 113813078204559) (lf 7527172400960118521908) (lf 113813078204559) (lf 113813078204559)) (node (lf 66528306159669) (lf 141303082745938) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 14362787992) (lf 3506557) (lf 1126010965704982602) (lf 14362787992)) (node (lf 9150418326558640242840) (lf 1144046259834699888) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 16577667287) (lf 9372062992111659581512) (lf 16577667287) (lf 16577667287)) (node (lf 9445854497302812360888) (lf 7305793433487435923464) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1318945) (lf 819744752848519196) (lf 1318945) (lf 1318945)) (node (lf 1056825) (lf 9298140883638609985564) (lf 1056825) (lf 1056825)) (node (lf 14832804045) (lf 1157552656710696968) (lf 14832804045) (lf 14832804045)) (node (lf 140754603163838) (lf 1044913185855520782) (lf 140754603163838) (lf 140754603163838))) (node (node (lf 8560118005452542083208) (lf 837764099630121004) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 114912455598217) (lf 9372026945722454507560) (lf 114912455598217) (lf 114912455598217)) (node (lf 137454793089226) (lf 1157562554194542628) (lf 137454793089226) (lf 137454793089226)) (node (lf 3424553) (lf 9224434971037418749978) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1216014783430656015) (lf 3162467) (lf 1098989367538040882) (lf 1216014783430656015)) (node (lf 11363464596172608782372) (lf 927853684363739212) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 14027448525) (lf 9371864823832450269238) (lf 14027448525) (lf 14027448525)) (node (lf 1135043461982863540) (lf 1126035157578367094) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1269787) (lf 810737552788455440) (lf 1269787) (lf 1269787)) (node (lf 137451705688218) (lf 7600842263873569800208) (lf 137451705688218) (lf 137451705688218)) (node (lf 16711885015) (lf 9372081008709192351820) (lf 16711885015) (lf 16711885015)) (node (lf 13946297033705831219258) (lf 9224416946743304585224) (lf 13946297033705831219258) (lf 13946297033705831219258))) (node (node (lf 160532187643941) (lf 1134996726765027356) (lf 160532187643941) (lf 160532187643941)) (node (lf 2105521) (lf 8043681222930297585694) (lf 2105521) (lf 2105521)) (node (lf 8523603999) (lf 1157533965415399438) (lf 8523603999) (lf 8523603999)) (node (lf 3416479) (lf 8560027925209495666714) (lf 3416479) (lf 3416479))) (node (node (lf 130304007577765) (lf 900815593925050414) (lf 130304007577765) (lf 130304007577765)) (node (lf 120410416455883) (lf 8043699245025388494892) (lf 120410416455883) (lf 120410416455883)) (node (lf 132507057627309) (lf 108860308766770) (lf 132507057627309) (lf 132507057627309)) (node (lf 3506485) (lf 1107975676205875236) (lf 3506485) (lf 3506485)))) (node (node (node (lf 10035389090458612408334) (lf 3309935) (lf 1126035154961088562) (lf 10035389090458612408334)) (node (lf 65425170161703) (lf 963883583041880142) (lf 65425170161703) (lf 65425170161703)) (node (lf 7718215763) (lf 9298077849736501100602) (lf 7718215763) (lf 7718215763)) (node (lf 140204444672215) (lf 693629112761401352) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 120407194820747) (lf 878287699444989976) (lf 120407194820747) (lf 120407194820747)) (node (lf 12685058221) (lf 6420178589958019465240) (lf 12685058221) (lf 12685058221)) (node (lf 52232909905995) (lf 9372026971011221946454) (lf 52232909905995) (lf 52232909905995)) (node (lf 68727732084829) (lf 8707601871202370748430) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 100066833784994) (lf 954870333990141982) (lf 100066833784994) (lf 100066833784994)) (node (lf 1630279) (lf 7379481348182792060968) (lf 1630279) (lf 1630279)) (node (lf 2105553) (lf 882790198017556506) (lf 2105553) (lf 2105553)) (node (lf 3457297) (lf 84667898675226) (lf 3457297) (lf 3457297))) (node (node (lf 97318524477583) (lf 927840490224205876) (lf 97318524477583) (lf 97318524477583)) (node (lf 12249124504285802504266) (lf 7896026214343152943150) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 7584194665) (lf 1157536168062566468) (lf 7584194665) (lf 7584194665)) (node (lf 3178821) (lf 1125990074984054820) (lf 3178821) (lf 3178821)))))))
set_option maxRecDepth 524288 in
private def p40022 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17043a6875118e631d43a1857b0aea48bc31d86430c8a319c61d84ab014602942048b09164e051429b82f524761d7c3c988b702261c3c06f851b18da142c91ec50d1c5548ee3a6875118e60aa40a292398f0e0322917c5c10e9a1d3c63a8743245e2c9c91bc1430a6e0bd491ac711117e1d943cc8116a45f1d4c3a78c030bc617945c885c10e9a1d446398c710e8648bc354889f0ec222140218ae12467088c22e860aa4630bbc388522f85520a8c584809f187548b644e922b917222da914d0f90395489e32184d10a5e1aa424c8839113948969108374a4471d543d48160a443201c3d98160a43f45d40ba521d8f624866427880498d7228445d478f8ece1e3a5c8cc6b0e9a1d4c638875118e6165c62e85991722300c2e0874f18ea1d0c1ad85e50bc6467c61d864505de48641b5837718ce1344297871111761d8441d849aa4331d343a88c730ea631c42cb8c5d0b322e442ca857f0af615d425583d3003602b2635cc6b2431486e0b281baa4331d343a88c730ea631c42cb8c5d0b322e442bf85950af60f4c00d8b0909b20aa400c8ae108ba088c0a38007242f03343c487610efa020a635c7530e9e300c2f185e50e9a31c43a88c730b2e31742cc8b910b2a1d0c2bd857506be0d6c1b5840906ee19743328c670c6618d40b28519038631b400c83b115c2130c0a3845d092e31aa90ace53242738bc908c5071c75483e6f682cb1ca548362c391f2980716ec3a68a271452443c601520b8a6e045a904ce5d059637c2903c37118cb16143ff88a910bd300e3a6875318e215fc1af834d0412111460185f118c948161048180a40707d46e84d038852389a668c7530ea233442e18d02a40300b408651ff85ae04328fece3f23f702746f751f9804e04648fbc135020d459e72c87510e9a0d541a68d9105b60b346298c910cda32323dec7bd22ce0e1a8fac02d000947ce3a8874f04e2197a8f8c74d0b0547be295854d23c947368e391cca3db08b40b281b8a3d71d24265854d0add47a62658749053a0c5433783430d4e46e43fa51e786ce0e428ebc46723ad47968db8116a3c70d3409e48598ade216424d51e18ade1cdc4618850a3bf1f6c13151dd82960bec1908362a3b700e40b550e386ae0d1c87151d98c6a164a8ebc3770795475601480048c371d4c30d51d38a7214ec1be51d18fe60d0a87bc58521ee07228e7c5ff0bf147360c081b8a3970d941bd51c982ca070a8e3c15102a606e28e2c6330d15470e1b38004a38300a402351bf8c6e1a228dec7450e922c528ddc76710b946e63b0889ea36f15bc3c988b910a5125e292854d092d46c618691b0892f131c23a856f092e21664298839917220e2417c76510b215ba3e9c2f30a6617240ed84010fa6216c41748c3918a230a7facfff0a123fd28d8c2e3052e08ec1a191b104bd46d645c87daa3670d0c8d8c7db11721fca19dc4d10a62126c41c883b0ebe1d8444e87950d520cec08b51af89a2126a8d6c5b90bd146ae2548272a35316b436251a78b72179a6decdbd1b7e0d8a8d2c11704c61e548d1c8a10fb9468631b8592a33f05948cec2ff04e5466e2dc8592a3331e641a187650ff1465e2a28724a32b0c8416a519382a209940cf81689163213c45847b78b0a1edc0b9519180c21ee43b9c8970ee51f9646287e4a31f1d1c29b8343022e1fcc8c6c8b90f25462e1a1888711121fda8c4c8b91105461e44b88aca30b15bc42388c510a121064628840906323144184873915221ca89ad13507b5460e138816aa3031d4c3a7874d19e217bc6754bcd8e9e2f3460c517fa2c20e12407c84f101d45f625680c08f93218c3acc7590f9145ee0f681cca2f307cc0e6517782e6057c8bad1450f6945ce06780a8a2b71d4c3a8915a8ebb1d743e6517187ba45be89a81cca2db44941c2516b8eba1ef28b4c7bd0712459e3ae88108ee322ac3b85165885644ea8b1c7530ea216bc2d8839303060e140b99161901e213c3dd515f87260e5c1bc8e0ea2bb18d432e4c6f8ea61d442cd859d18dd456e2cd859d19f944ee89d8584903f225c40f47b38eba1eca8acc16122af45143e250e7a1ce37ac04d8d7a906f213c41b51558b0a219441ac87d1069454e0fa81c8a2a316143dbc7b711562182873c09d21cd453e0c5815ea29b07f40bb514b8c62391a8a4c4291c49451e1cb8384a28b22a43d4512fa25e0f6a8a1d0f5103d45060138076a27f19d461b513d8cde33ba89dc867223344cc1ee4bcd8ea61d3c88c8bcca2730fec1ed9137a2420dc289ac7cb2267213c411513187f60f6a897c8230b0a1d6c433512d83ea444e88990ec97771d4c3a8874d17862eec2f78b86a25710a4894c3dd224f0e24892c80b1039448e1ed83752243206c88fc8a90ffd4476013808500ed446e0c18172a2331d4c3a785c70b9230d288bc62b1bcd2f365e685c31795445621485f8a2271f1c3ab87b702e544462c58589221f009c002510d87f60dd2885c1d702c144262c28389220f2184405c8ab10151f263e481caa20b161487b81cca207225c3e451018eb243fe4318584a1fb171c2e48d04a1f743b487cc58521ef1f2487ac89710c543ce3e390f191561eda877d0ef0c62188c6f850ef9c8618946f550ed83ea0732875c1f502ed43a621483dca1cf02646c650e583ea3732871c153040543861af835b02f206ea86fc38b0791) (ReplayFast.packedGroup 6 0x1d341af835b1a5e37f4704839d197632fc3ee85991c162e84923924096271d4c3a885ae8fbb1d4c3a7874d1982170c65d433b82561d4c3a8874f06be0d6c1a68367067616c42d791c707262d148b3921d0fba2c4c32f86331c1e34449298293249e370a688ce0b1887485c5fa4b1382560cec3a987510b6216bc1c9916706ce2d141ad835f238e48743ee8e0b16262fd63a9874f0e9a2fd48c78d108fbb1d443a78c430cbe46ac13892170fb9310e1ad835f238e04ac3a7874d06aa0d3431a91db04e2310c1fd8005005200ac90b82d91c6e2fd41658c9aa3b70d6c1af91c703061d443a786650916310c09587530e9e1d341fd91db06e620143ad87b124a205728edc0050056029c8ed8daaa43b376c90e812aa4a3171c2e48d10a43b37bc1fd8c6d1bcd459e0c187530ea21d3c2f592410bc6073c12882710b0e19742458159a2ce36740ac8ddaa2cf459c0ac809d1b61459e04e8e0682b30564626d21d06e52d163a987510e9e2d1492085e30146161c32e4b4582562d148fe4b659bde395c1ad834d24a12d168ef863b0ea61d443a7874d22ce34446878b450a662fd417a8b13189a0a8c5b2925aa2cf477c31d87510e9e1d342e185c71a262d245fc85351626314415182ed242e2d960aa8b64962709c490b433b8c7604ac3a8874f0e9a1d0c2bf857b07a6495458991df22ce350492e82710146496c2e18d1319822d2467d859702860db419d525d8e9e1d3492c925b0b86171c90b8bf8a4b71d4c3a7874d1a22485c5fa4d418afe15ec1e987530ea21d346a08e4d1a1e32ec5dfc59d177d49660a88168a2cf0d7c1ad91df06ce18ec3a8874f0aea471c0e1815504e2197c1c786330c6a02d451491d50a3a4964299925b0b8638fc72b8e591b22142c8b3525b8ea61d443a68d0f168a313414e82f516c949663a8874f0e9a344c6288d0b16920a74176852b16c92c4e1b3835f06b62c4c8e381c304e205ac92bc0051cab00e40534b138afe15ec1e987510e9e1d345898d410b86344c6608b17178a165c72a525586ce1d4c3a7857f0bc616ec2c5838d221e11126a0c57f0af60f4c3a8874d1c9a382c6a0839f241632fa923c271038548e670783fb1c69482e2cc8ba0a3bf1d443a780a1013e199267fd1df0b86343c3378cfea3bf1d443a7874d1a2619bc68051ab8ea21d3c32f91a5814a19728c7c5c717f12fd63a9874d17e946261cc8e1e96271d4c3a885b70e9a343c5898bbf1976167472ac00f1a7d2fd62e185c917e9364e3a987510afe15ec1e585ae99bb12a41be4cd98f1a0322665c2910d1d2f8e66e8df082571d343a78cdf0256331c3a98cd91996171490b8be299bb02747214ccb998e47f2621c09d1c7d306e1ad835523552ea61e18378966b0dd4586d21d02bd29de3a98751035a16c23e7c7670f051c1e883858482571f3c13887510e9a33743a98cd902562ea42cc8cc714ee29d43a78cdf161a190c6658c431c9a1c1c59a8c1b19470d7c1a6910f04112cd63a8874d19ba1d4c66c812b1752166468e87cf04420a9c3a78cdf03f202948c78b348f93161416087c898871d443a9812b0b612c363a8874d19ba1d4c66c812b175216647279253248d1f3e3a6812b14ea05a2095c1550e9a1d4466e874f19be1d4c66c87430256328c26a84590b2e1f3c5f181651886191417782a30d5222743af91de95d71d4c3a885af1c991f3e10e85c505e6076c30591890f9d04ae0aa874d0e9e337c3a98cd90256001c00c8aeb028e088c22e80830ef61d7c3e78b0d188605945f185c505e6076a586c74d0256006c586801915d61d4466e874f19be191491c412b8e9a1d4466e874f19be04ac32286431886332c0b280a50fbb15fc1b0835f009e01340138096825705543a8874d19ba1d3c66f857f06c20d7c0958aeb012e009c3ee8b35009a14dc17a816518860a8c5b2c14323491f76663874d14ea1d3c66f875319b200fc92a412b998e1d343a78cdf0ea63364095816517c617141388e5482571d4c3a68cd908ba088c0a381550ea233743a78cdf0e86310c17782a324722c3413187db0fba1d7c3b0877b0fe61e5403f83430256482c59a412b80a21d443a7874d06c2046405091e30cca2d940958d92a4731d443a68cdd09b20a8c3a78cdf05de051c0aa82630fb61d7c91c525597c617148c18e54a4a71d4c3a881a30b6149466e88293249f09f4514524d9c76492e04e8deca49337b404c8d8ea28716148a183d8a48f1d341af834d040a374c0fa8c1aa48b0dc4921d21d02b949063a987510e9e197c2c385e2998f1d3c3a9874d19b215fc1af834d0bc616ec8888209088a306c2f88cc6a47f1e4c45c8786910f1d8c443523b806a0012917c005242e059401a8020a42f0d7c1aa81ea9a631d4c3a885b1003616ba63acd311a5e0e5c69f48a3914631ce444881498e31d4c3a881650b6d1f0e3b387c295c3170c8fe4a2994522b848fe4c6d80560012633c0310009317e26c8c5d828a485a5e9c03b000928a63a6875318e21d3c63a85c318be17145e98a27145230ee01e80049613051c5844c03870e2e461b98b27a23e2022584c45d01052b865c88c030b821d343a88c730ea631c43a78c750e8615ec2ba85e50bc630ec2b3856b09a2135426c8c6718ba2c241bb84ab0c76028459382f50e2222dc3af804311062b84111860a98771d4c3a78c030bc6)) (q (ReplayFast.packedGroup 6 0x14cc3a8874d0e8615ec1af835b03ce10040dc882d0ec61e5c45e87db100a2214261889f85221a2a442cc47014a2ce2402c2f5022d0d062bf84410ea61d343a183411a2e3464305842919d91d562ca836b06ca1d4c3a7857f0af615d43ad91d7025617ac2f185330b1616e42dd84410a321fcc3ff875f10a6220c91d84cb0ea61d343a187550aaa15bc0a383410c162bca3aacce715da051c3aa47ff8fe614cc41484008fe71d4c3a68455089a33b23adc365083a0df2351c5950ea61d443a7874d0e8615ec2c385b10bc617948eb804319ee2bbc22e82230c1622143b0889f0d461d6c67946a38e9a1d0c2bd835b0986199c342919f1452311414e86450d451f6e32292308eb71d343a1835b0996467c622864505461aa23aac52923d510c60ac841d0ea21d342bf857b0796364c2db8431197d16de8c48c751bfa0e7470444319b2615ec2bf83cb02b218ec3a9874d0e860d7c1ad8355069a297465d8431038607040aa827123e605ac620863500860a8c177826305ae2ba43ed8c7b028e088c3af91b10fe628a41a18179061e3052218c57b0afe0f2c6c98bbf249900e63a8874f0e9a15fc2bd848b00722bac563864308620f2c2db86650cba364c5e9863316f6130c5df8e1f1c1234fc7288e3b073212d465845b78af615fc1e587530e9a0d7c1ad8d431c1a388c1cc8cbb0eaa16dc5d08d93038516de3a98751030616642db8e4e8eab1d3452e87530e9e1d543ad85e502ca31c45df8e4e8eb71d341aa834d0eb510c656384d10c862bac01c83f309161d4c3a7874d0afe15ec1aa834d17ea0f246358d1f1c9e38347118bbf072e29742188db90eaa05942f2875b8b720b5c9048c7a8eab02bc022816a88631d343a98cbb030614bc245874306e21ffc40287550eb620243d8815f02ba094421880ad08ba00545744c6b97a6033c021801e97eb1d443a7857b06b60d3453b8bf50cba313e3198cfe97eb0fcc7068e2314ee374c68f85950ea61d442d785b10726060c0d98db906e21ffc40287550eb61ed440487b102ea05cc1c3815f02ba084417791e897a71d4c3a8874f0cba161c2f24bbf8ea61d345e98597177d2f4e3a9874d241632ea5bdc35f06b6472258ac79d10a12bd63c488a110a92b1e58a87510e9a2b1c5628aeb007214bc1b08bd3168e0bd40028af516f600f401b91c1004e478a57acbf5000e1d343a887531a1e00f401b811717ee2bd43cb821d08ba020c3bfc7630efd2fd63a687510ea6343c3a1857f0af60f2c65f84cf08b22fd401391e5088615746774bf58ea21d342bd857f079632fc0188bf51b02360c1cc8d26909b1d9c4264bf581be1d443a6836107ca00bc68491e301ca2dea5e9c7510e9a2b1c5628bd2962b1d443a68143028a2d1c58a91df013e347c3248c4e95d7107401c479d918a1e72570cc6b10751da62b788510ed21e740974039891600e444ac36506f9217e3d487550963217c2c2403982b21d3c3a985eb0256122c3a8874d0afe178c2c4858b0b76110444a864319de00e42588dfd085237fa01cc7530ea215fc2bd85af079634c401c80a8912b15fc220874d0af6388c7068e3306da10a465483c9079629dc6e981f522c512c63a8874d0afe15ec1b5836d079232fa218c2f30e2222dc45d875f0ec2214c41d856f093210c425883828eaf033491f8116867722ac44a415982b22b843a787510cca09c412887dd067604ac3a9865d0b0e163c30e86330bc62bac5b28e571b6e29dc06780a9000a2fd4621858510be21843aa87570f5222540af818302fe12b413a867c98870d848f380bb00da03d48f14bf59c161d342bf857b0986344467983c906da459a575c7530e9e05643a8865d0b0e178c3328271188604aa570c7510e9e163432e415982561d4c3a7874d02b2162455f8acb0bc62b820acc48b0fba0cec3a9874f15d6476c0a98bf50bd6490492a81cf04a209c40518393000a00d400e818302b12fd609591fd17ea48748f99216a43b04ac3ee833b23b647f45fa8653242e068492c4cdd8ea21d3466e51db8fba0cec09587530e9e476c2c3858f0c66194c2f18b6517ea033c92b4039807200128edcaeb1a8247cc8ed87510e9a1a2a8edcaeb1a821f7419d80cf017204ac3a9874f06c2476c2f1858b2222001490ac02923c5476e6218b649a831d443a6835b069a0a4c3198cdd89821a22575c48b0fba04ac3a987510e9e15fc2bd8aeb07260f246a086330cbe16c412882710306476c90b8cdca3b71d4c3a785eb039e05626a0c7dd067629dc2bd835b069a33fe2618293168b033c05f4aeb8fba0cec09587510e9e15ec1ad834d168a350457592590cbe06cc0d086330526130c8b38b65145233fc728915f1c4933fe3a987510e9a33fa575c12b0fba0cec5a28d410fba04ac3a8874f0cbe18cc8b38c431c1638841cb8aea9a831d4c3a8835f06b609c405180231a82054c8c7c5af037535069178cdd97ea47f25a2c7530e9e17ac92085e30146162c91d801e8fbb0d9466e433b82561d4c3a8874f0e9a15fc2bd857506be0d6c19d83cb1b262d148c48cbb197e1f7492085e30b7216ec13881c3174214642cc921519691f762bd857f07961f746c987510e9e0d7c1ad8d41038609c432f863322cd462663a839f2311459e2bd84c30e9a1f746588d119c4238fc25a8e56968b0cec6c9857b0afe0f2c09587530ea2) (q (ReplayFast.packedGroup 6 0xdcc2488d6481fb03f43a7874d15962b24002857f06be0d840cd809715ee0d345758b7d0406014c61c40ff81fa1e243a7874d15962b24002857f06be066c2bd835b07a607040b440fd8e9e1d345658ac9000a2afc2bf835f06c2066c04b8af708ba051c56b87511a261d0c2bd834d24a60f4c1c8838b1a02132c1be813d01ea03f407f8b491936342c17391ee86fb494c3c4874f0e9a2b2c56480050afe0d7c1b0819b012e2bdc1f287511a262df406082911106014c61c817902d305a40b380a3007a0df21c8d25315ae1e243a6874f0afe0d7c1b0819b012e2bdc1f287511a262b2c6788391016613045be8055110735ac6b386951ad91e263a7874d15962b2400285690afe0d7c1b0819b012e2bdc56b8b17001600246608bc50f12220c1c587d102f22bac05c488395d602ea3c4c74d0e9e15fc1af8acb159200141a6820b164a1f422b4c19b15ae15a43c487c1875e2c4a3c4cd2f07ca350c3a7874d0af615d469e86078956124467d456987ca350c3a7874d0ea2344c55f835f06b634fc2cc8695178a351c0e084c11995066e0aa874f0e9a1d446898abf000e181c45b85690032005c5e28b170b320a9c0cd814509b21f04066456987ca1d3c3a687511a262afc1af834d164616645e281a10ad2374c4418d6a8ad31d343a786070ea2344c55f8b230b322f1400d8b1703422bdc0a38569116e001c1af834d0d421a7c066878911421df4040820b03f630e20cdc2a703352c8e56b860707762c8c0d08b47819e0072591cd670e9e1d341af834d1645181e3a7874d0ea2344c55f835f069a33042cb8b131ace181c01081a11647373c441c1fd1105181e589874f0e9a33045648acb0c0e2c8a592c02b0889181e303837896472afc3a7874d0ea2344c2cb83e50af615d470484ab19f61d3c3a68ac915960db43038cde95af0d7c1a6857f088e08243e848198852357a3c1c40b005601222b5c7830ffa20622b4c0070e9e1d343a88d13157e15ac2b4845d08aa2bdc66f8019002e010c0208bc5162e2fe45a482a705e21d5a45bcabf0e9e1d341108223178a006457b4883841630e23e8c74f0e9a33c455f85f118711e4e445878190b61e023c6c22308ba01fa3b1c8a510b61e34065c14501951c2e3a8874d0d11181e01b8004892f38bc28d8d8f0a12342a1f2c79307ca29dc3b181db0af60d6c1a68c4f0e9e1d34565863b0ec605646878ac90aea00148d5802b15d600dc5a4851b16fa2bdc3858d0a87cb1d3c3a68acb0c761d8c1f28d0f03b61d446898abf0afe15ec1e48cc10b2e49221f2c7930ec6076c0ac874f0e9a2b245658abf0ea21d0c2bd857506d612a467d8bd30cba0dec31a863307860f942618d0b1a0211d46888d1b1c76181c24b47938ec6076c3a7874d159615fc2bd879307a233042db84a906f51e4e3b181db0e9a1d3c0ac8ac915962afc3a887430af615d46c9836b095233ec5e9865d0c6a18cc2618d011a220f9468584751a36180424b43e58a320f94002476382b21d3c3a68ac9159630ea3b0c4a901511c2e55f845d0446051c3a7874d0afe14ac07281111b0a1e4c45c877b00fe10bc028844519e1076e0ac863b06ce343c5b2802b007600dc0ed870a8ebf075c6da470b8e9e1d341aa834d05aa326c65d8cd91961076e31d8abf0ea21d343a1835f06b61d845a38b2515ae087417985c5028e117438588b7117a1d7c3b1877b11061f44041923303b6001c2ca859902aa070c591476182b218ec55f87510e9a1d0c2bf8575028614dc17a81171a2e1e542e085c50ec210845fb883b06d612a48d78bea96cb2d948e14d1f8b0e197a68bc53724692d9655f874f0e9a054c2c58ac913ae350465585c516c9343e55f874f0e9a1d0c06f802902320014564896313ae050c2e28cf899ff0d9c1d88378910b051415484d9019222143544cf98a6e0bd4388811319ef22fc3ccc85b0f3133ce6f9809d1c8d33b6319859298d71d4c3a885b096830ec40114b1f98d62d0459680f1163d31ae6358b5d01ca324266cc74f0e9a18d43794cb199620b341648df6998f03c46cc4cbb8aea146a3b3c7670f4d32c66cc82cb1af532ae3a9874f0bc91c2e3a7874d16921d0c2ba87110e1614a4363851f168131d62cc82a718e3462c3054b97957e1d443a68c990b322e5a635c0eb01c62dda5b2cb7b16c9311e16681ca988b373c728827d1bd900e62e0803898830bd429b870d245a1a925fac2f50a6e2e860a181168f831e2c44487c08eaf05143ab4b7b8ea21d348e24b398686032c3fa8af391421e22577c7f506852bae1b0802724292afe3a9874d157a2afc002802921cd2ba63c488a10ef91d960a288a50eca336241ec76510791f8646287e0822b46dc08a4ac785521a940668885914a201642d878c8fff085c30547f383ea373a1a0c1f51b8900e63a987510afe15ec1a083cb0b5e00e2218c1f51b8500e62ba8341086215ec3a680390afe0f2c2db84ab19550d062bf857b06ca0d041e8841d06f11d560a880048d47387c2148e2e86831d4c3a885af06ca00e43a987510e9e1d342bf857b0aea0d045628cf923ae04ac2f185b90b76110428c8cef1a120f5c70a8e371c56142c2198d8523ea35821a0c43100721a8c3aa8341083a331a1a0c59506d60d943a987510e9e15fc1f9837d0bc616ec22085b10fe61ffc3af888306821d3c3a983f30bd6) (ReplayFast.packedGroup 6 0x3d628d5c24102c143660c5817499e300b4678507fa1ea46ac83f863121b146ae316862f20d544a625a8507225143d6314862b0c4e41b243dc58521ea21ea106c1f51e19081e10383490419364e1fd837094ef29dc6c94c6198c22d2445b51919c6a12d4715518b90be0572665c7510e9a332a630ca290ea21d3463048b18ea21d3455f8cef0b2e32a2411c6e11162208a8c4cd17085235828b3d12507b9456e316862f1bd532061cb8b9197220e12593cb2706e10df63a7874d06f9310e6218c9b190144fe715913d813a379a641cabf0ea61d3c6414c818e9e1d346404c8399061b3467551079c4a387c7138d7b22031ca455f4e4f826a48026e9c74f0e9a145c31b86ee9b7302746f04db7872e360e248837282b709640ad4d8180c21dde3f7877698c746440bb4775909e1dd25c5cb8b177d28a63a8874d18c644f45144c638cd619d46314c098ea61d346044d7b8bfe38825cec6950cf52e2e5c58b9c9a87064c0ba489990fa2262457c87d115d2e2e33a8b8a97031d4c3a88b811842166460f4ce3813a37ca5d5cabf19de16645d54c6198c2338a5bfc75116fd34f616a85170ddd30ae0c187b69767389c5d98e6097632ec46ea4c13813a37025c3d0f922f12dfe6158c13170e165c5bf4d318ea61d3c60f85c518452ec66e284b51b992e763a88bb1173934be1c48d2790161f1a68dc1d70395345e21784331c29344e1fd912e976712d47254bb18ea22ec48ad8bb2973b2ec465785991739344642f81609a1f343c91e8d8c9a1f142c2838d8497731d443a68abf1a1216645dc4ce18ea61d3c55f8d050d9a322a660c3890bf232b440648638c421bf42c286df230e218a57ac7530e9a2bd265fd17f02ed32b644b887a8f5322a43d4815c915b189c39488ac990f31941ba48ad8dc244044564c2b8ea61d4461541638316058a637c89710f617ea634ccef184217bc6744c6198c219b46704c5b8ea61d4467e866d18d12ec63a98bb0988b2efc6224c598ea61d443a78cc09787203c1c44bb19762456c6564bbf8ea21d3455f8bbf1786166c65f4b838ea61d445c14c138b32166c6094c2b98662e142ce8c10985304d40604b8398562e0c2cc8c2891672d243a9874d190617bc64347cd8f9a1b843f788b2981330342f68c0890cb21942c24b8b8ea61d445c58c6f18b2166462d4d0b9bee2e3e04e8e4a971b366404c8df697171d4c3a88b8d171e165c5c54d01a2a205d267dc74f0e9a30946118c2d8d9a1b2c8b84bc38ea21d345df8bc2981f1ca42fd48b78ea21d3445b4bff8ea61d446108c1f0b2e303a45bc8b7185a19b43358bfe985b1d343a888b7145219bc6164cf1826a01e2673c81d0bf621e64558878988b0d6c1a68293188a28a2672c42307b9337e0fa8dd499b345a40bb4bb38b2e2eca663cdcd04fa37aa661d15102ed21a6434858490c321842c24cc19a1a2ef42ce8cb89977189c3178df299371b6436980fc8da31b5c36880fc9903310c67386cd19c931fe1f9912e98a310a47104c4f87e60f6a621c74f0e9a320464386cb190930e63a7812b18fe1b2c63e4c3187f63602600c74d01fa30c43698c0c979715d428c4bc9979617b45e44bf797ee0f625fcc1c50d9a308a5fbc823109e1f2c5f5c1fb03912f1621783dd1046213c3e58b7d83f607321b0c35f00a20d34104835505b60d8421781fb18090d861ea85750a3e0d8402891e30e9e1d340fd842f164630946118c1d0d9a331a5b5c39706e12da62f78cc296cb44d40e64b53a26a072a5a4c5f30be22afa591c7530e9a2dac5b485ef16a52c5e6698ccf0b8a2f7a58ac585220e0e1257bc41d0bc52bd66078ca90bde3292066c143054a0332575c5f907b22b5e899887e916f300489f8c2a81b7036c05643cf88e208dc04b43cd879a15e41e7488388ce14ec2c1484d8cb6150439048158e9e0adc32b86c08fa30bd438747a789ba11842c1440186da114c20047898282113402c87118ade2c540994607899e0db41d2456982860b9c0758112892f04bc287884d0f4d045e0a38535022d0f960a182f1022d0e463a3852f0c921c4207fc2a909b215bc57a80c881fb03f401380fe86fb18dc37841698f7a05d207fc74f0e9a2b24565800481fb1d3c3a687511a262afc1af835b15ae03f407f81690f82359c2cb859919822f141d881c28337490c1b9416981fe35741f28d6b0e9e1d342bd85750c0e359207fc74f0e9a2b245658361069a03fc8ea813c81ff2b5c07f816907760d843a6874f0afe0d7c04b8af7069a2df40298c3904161d3c3a68b7d01fe2b5c2bf835f06c205a41dd809715ee0154678838b0182014c61c817918d505a607f874f0e9a1d446898abf02d216645e280fd06be0d6c0e18ad70e9a1d3c00d81bb07ca2b245658355069a001490290e10fa209cc1c58c43014d05a607e83e51c9e36d43a7874d06b60d541398ded04b2314207fcad706fe1d3c3a687511a262afc66084590b2e135407f83a7102a22243c58b131a3a05a458b82a9019905a63a6874f157e1d446898cc10b2e03fc58980cf1a7d03fe3a7874d198203f43a8875306c215fc1af835b000e025c57b800d178a16bc0e140fd8e9e1d343a88d1315922b2c55f8575000a03f46608b130b2e475401584971c7503f63c480c30ad22b5c1f287510ea60e4c07f83af0b62060c07e8d6b1aba004c3b787ef100e)))) (q (q (ReplayFast.packedGroup 6 0xe322b6cdb303ea0dac36388610b0a43fc43c9133220621ac04d81cd0582097c1ec83db084610bc27886f50bfe15b43f4c3af07191bd62e585f70df61c9c379c6f50b0e1bca2b6cf5f1c9e3bf212fc1f521fe440c0e481d903a607342c28837013612c442e886110f243c41fe85c70b9217e463985f707ae1d14244809d0f6e05dc16782990cda1fb43f487e5107a468c8ef825f0ada193424d52bb8cea17da6d9c4ad03ea21842c290ff21e221e489991030392074c0ec92b7096612bc964874b0bfe18042e38db325760f6a964c5f70cea05da963c1d7258b43fc8819152a55f06240ae52a18e0e4a9a8f5c1fb21ed224644891ea89ff13fc21683dc874b17fc1d28c7303a607640cb4f5587b20f6c211842f09e214247aa8ef2832f0ff40cb4c7383f21cd42fb43a58bfe072c0e485cd0b9e0c3c0f7853305d2065e1fb87fb10aa1a74639859f0b42065c1d24f71875e0e3421192ae91233dc40eb88910b0a43fc899910310d6072445483f325424b0e2458894a54f10a41c452a18b0a20dc430880b013a12241eb8389200d39f621483829123161444883af071a108c95348a987b217c42e7489183ae43fc88181c903f607b40e582c10b0a026c258914522660dac4548007013a05740c18890915339f445492c29ee312d495084ad03ae4adc8f3838f08460ec42c290ff096244cc881914507ba072c0e484f10a120b040fd92c31c9e39f67b8926b1cf94b0e786926b1ccd4aee27992bb02ed4b063d28342a57f4ac42118cf0a57b43cc0e4419187fa0fdc95d817702ea07c40c887faa57709fc13c87faa5733e2c79388a99c9e22a467852b7875e0e3a7aaccf91ea94ad63838386a5674ac41c49016a5630fec8a152afa54e1612956cc651b254aae2d985af05764aa626f86c0a54f44cc462c8c507b14a9604e9004a54709640b052a1813a401a94fc0cf0045448689083d8a53b0a4c15780baa5370e4c24591caa53343fc0f9910303914a5e0c487b6a52b0dd423e83daa52707cc0e45291810a0082947c39d070d4a36211928b871a0e4c6c9528984ea060c0bf528787e6171c1bc83930b454a161cf8e80a507026c7c5464f8d2a193a893c42b224e0f62940c13500e549fe8418f9d07f61424897527985a249e2133c267033e496293ec423228549ee2358096a4f30b4c1b1527789da02b293ac26b02d51b8e3718592a4e70b040e5489d913a48ac386527188362252937c48307b949b61fd849106dd49ae0eb9260a4d30e641c35267813a3f42932c67b04ea05fc0c185a50b420e4c2e38c5b98b60e32931c09d1fa549860ca815ca4bf09d40c0525d8306057292dc4ad24af108c8f35255a20645149185251830605f2927c38d07260dc2924c3070e49491e0c0817f03da060c0e49243a2ae057238ac6350e2a1bda920c7b10f9648c291ec2b506c548d61fd9137a26e0f62919c80310d61742918c15d039248be0c1922783da05f290ec029242b0d94002520b86ca4762902c09d201d47b634a8861067619ea8f2c09d2353026c7b446098c12074c2e7478986361e22892c6fb0bfa172a67cccf11c9e07b416081cc99cb0d9c63ac15123a9316e21183d8988310ac1c3912507b12d061ec8ac7872623161f98378917300a408c810a91570d9c8ea48a989e23392448d00511223a72450c42b0711225e08c80ae9123033c5a044978282125a447c22118e922260a191e4910b1d1c62040ff828a03fa43ec749158d21d60a18cf890b71d1c91340cd89a60332427cc5b157d205e3a488848c0f114c30344018a5a10023e8c7470fa11f6e3a487da8fff1d2c3ff4039807203f23fec75123511aa63a486a88d4f1d2435341138286044a088c14302211cde3a2873680fb051c03e46a58e921a92041c147010501fe0a3807e8c171d2c30540c7828a031a064c145019103160a280c48e1b1d1c38647098e8e1c22387c7470e1d1e6e3fe879a8fdf216c40b47a590b61e923ecc7ef0fb11dbe3f7876e8edb213c3b6482d911220b2422c8a1108920ee450883a90272284409484991722122414c8b910511f9e45c87e6908f2314423486d90fa2242435c89710e9219e455886c8ed722ac3b5485d9152223a42bc8a910d5161643385848adf21742b7485590ae15ba429c8550add2146429856e8ff321442b743438ff20d0a3fbc7f70685374e1b2910e825f05040974131828204c2040c147010104ce0a08132909b16f46e9478d8e9e21321c8c2ef072115a60a3878c8a5714ac2b451d78e9648ca8e9c36523a546ee27191d6a33f0acc8f651978e9e465a8c0c2b3233d2ea65a49180812f053c04b437986ca0de21f6c36907d918663a986188c2f1d4c30b46158ea618521c7c367071d0e361b3838c87d70da41f543f186d20fc20bdc15302f505f60a9817c87df0da41f747258e9e1c92362c7510d8905fe0a9817e8303054c0c047418e9a1d02361c7510d851b063a886c08d7f1d4435f46bd8ea21af20b3c15102cd05ae0a8816a827b052409e473f8e9a1cfa39ec74d0e791cee3a6873a8e471d3c39147218e9e1c8238fc74f0e3d0f3e0a783ce8feb0d945d447bf83320d0c3fa88a10f7d1fee1a1856f23761fea8f7cfcd23d702747e351e98316478e0eb918a8fe30d0c16787e50fe1477e3f88342a3b70d0c3fe87faa38b04d403a51b7804e021402551af9c9e) (q (ReplayFast.packedGroup 6 0x55436392b3013a47940fa817704be026c9658f8084bf43fc88181f5039232b41fd85c72576097a959c09d26724d2c959534da596413a9a5c1f526420632959d349256610a480352b38b0a203c95892b3202d4d26672818ca56f4adc1ec534788520f629a2c139040201e29a1c1f50f6d4ce699c90ff266e06341b28151000a00a401393419dca4cfe04d8f1aa67306341b281512672001299ed22b23a14cee2ff859f0cd617d299cd0ff01324cdc0148027013a3baa99bccad103e440c21781fb266b49540e4533383e64c82998c5ad0cc14cbe13e8174a65b0c9416a532b85ee0b52994c2b505564c9e09e80b8a50f0bfc11283629b1b161490c9287210d36266c68d8906c54c9634a85a4a30705448c1532384fa05c288dc1c9039e446c0b3532198564c6a98fc4690c354c761d881c0a637059c87bc1cf21ed4c6626180baa62f08c430b5315a1fe161440f880f25d14c4e1fd92949f174ac41ee85091f154c4604e8f16a61f033c056530da5623b0c1ce8384a30b4614287530b81323c6a984c1cf03954c1e88e8ec6a60b44747525303819e007a980c3991d0944c62c2921924fe3e2c9588423223a364c7404f279dce3c9c2849130a5ff027478a52fd896a0e1a97dc0991f194be6231838ca5af068c0be4d93873e364a939c1cf24e53dae6788f6aa593027480852b782a20fec8878f049b6736cc412525587b2171c2fc51af87f6218443390ff195a0dfc2ff8f550b420e4c26a838d2592108c39985f4918b108c2f991e7095a19f20c6d1af031a231492a8feca51b0724440c75d1101495621492b11fca36be87f8585103e203c5a04dad82a6374a462d1af031a161490c928d10c2219c87f8cad103e46bc0c6837f1b5a36bc1b59255118a3fdc2ff92cb0bf2108c216838d25920e4c34d859ea4ab0dac430833b10ce43fc40f91af031a49547e6837f1b5a36bc0f6817d0302060c13a92b7095a19ec33e85f30e660f644628ff70d364b2295bd2b7071e3fdc1c98f54a4ab46bc0c6858524324954946cfe5250f4a349585255a35e06340fa90f90392218443390ff103e23147fb92cb250e0fcc0c98cff1d2946be87f881f03ae21ac88181c911520fec0fa818d235e1f9480d51afa1fe207c0eb9103039207ec0fa81cb031a46bc92a82c11e16408c21483dd201613c41648e4f1edd46be87f881f03ae21ac88181c911520fec1f981f5096245140c687e525ae33fc8d752f78786472a96ec3fb25b94bd6378832d0e814bce0bc9246a5e30c0c39252ef85621b02972d2e500914bb604c8fd6918b0ebc462838ca5d70e4c0c19244a5d310ac5a052e78eb21eb25a0cb4107094b9618281eaa5c703c403052e181323d7296fc4ad070d125e2a98496a5bb4ac4927c585084648649274c5b8726316a96dc87309614b6623684e30791231621188c4a5af406c1d78378a35f40b49358ea4831b06348d79295a1fe161440f921925294b3623e8374a58f021c023526f84d2198291ec029023222e408380a9015e0b44169814924793dc61c9838c831b06347b852678b0a10ac5e1526583560a140bf51af831a0fec7b8d2c724cd369608f81049b470dfc1fd872721fe2184881881f10d632b4433833b09fe499434d83a4896710a48a144af88d2185a0c6cda3095e06349638f7102a616141b284b29b47063496384af1ee20d940a984b523aa026c7ac4d718b5e33e62318616895f4b1c1b58d71095e0d940c681530b0a12ce407809b254e4b32257c4b5095e12cc7f78da31b4a4b2487f91af2206207c0fd83d907b63bdc21184f10a1233e47ac4d719ae2026c0c692c702a643fc40f83d908460e341c992d710c2219c2ff92cb245e168a6b8d26f031a0dfc1b58365258e054c87f88610e4e207c433833b09fe026c96b92650e921a6c96491d51ae14b5e4558f5e9fc708b40254727a1fe2184881881f10d60cec0e481cb03da0b040c082750cfa1c9c2f985ef1fc60f72937c4ad23ce108c87f881f24dd4b560c18f54a5a7027477a52cf901e0e1a966d1d51eb14b1e92a818ca463075c918525583ae12c48a2815d0306075c87f9103244e07227f1c4f10de61bec2e64f558bfe168a0d3c1a702f93686083814b0242160a6cfc09d23aa3de2448c7750f951f9687f925509611bd604d8191813a3dea0c6c18d11223d5436381f50322026c430858521fe21e419d9133220621ac1ed83d90392073427881d303b20b0437a874b0bda19f413e827f04f20b3c3f291df117235c20c8c4ad0b0a4b3c899925707b1063644886c703223d541fd825f07f6367c6d081f5095a12d425784b31fc64b247f3838f07760634747436f87260dba7aac1d7258a22460c888911f920fec2c290ff2266440c7aa48918322075c2c290ff2266440c43581c9112222a2959c4b5256522461fd92a48adb108c1c9913683231b1c44892c70ada064496692cea5a308a410252cf83ea161489983d9085246ba966c36b04bd06462b681f5096a06448d7c58521fe44cc88183d907b6073421784f10a120b048d78ef6a59717fc430858521fe21e4899910310d617dc1ed81cd0b961c9c27882c10df61bca0c8c4b51b4a368c25984af03ea0dac1f992c91fde1fd4748818d90c243fc3db90f1220606340e481d903214b2643090ff10ce21e4881886b074936ce3ae81c898e70ec48e547ed8756) (ReplayFast.packedGroup 6 0x46240fd810295ef1d4c3a7858b15ed2bb61f985ea875313c416086f2807334fc2bf84410af600e457a83d1075210bc21491308753420c3a9874f25160ea40fa857f1a7e11045d4857b00722bd41e887510e9a2bb40be87f31bae4aec5d54aed83f607bc2bf8d3f08822ea4003801900364adc95d87510e9a2afc6778aed161e117456fc081055213643be8af301950ea6841857f0af634fc220803915ea0f4400387530ea21d3c3a68743184a307c6118c2107522e04302801900362b7c5838147055213648f28bff180a0ba41898b3897ff278c1b287ef86aa0d348ea82da82071d3c611874d184a278c1aa834d0d9a1b2c6028c1d05b6040c00243a98afe34fc22083a8807334fc2bf8441072649fc214803917fe0ea667d91e51ca500e693f842921060dac2bf8d3f08824ae401c92b3250500e62e087510e9a11642f787ff19de222c26a87ef0752001c01c52839ca60d541a69282a57315fc69f8441175249fc214839321060e7445892b325724aee36486cb22754ae66a592b783f644746b752b38ea61d3c945c5b915ed49fe1c9908306ca15fc69f84410ea61d4470f927f17fe22c41a085ef02a633a494585b92416164c71186370d2a3892945c355069a389c941c2d7190549fe3a9874f169246bc2cb8abf186a479471386c90d9a441292fd103039947963a9874f0b72178c2f283f3039e49fc0e451af96921d4c3a8874d186617b461b50838afe34fc220857b07922bd484191159c5e38541cb8dfea1071d4c3a7908307e646bc21491e51c12445472985b90bc547962bd857f079234fc2208af50b6e2ffc88e925ea35f15ec2bf83c91a7e110457a85b71c3e46bc8f28bfea10715ec2bf83c91a7e110457a85b70ea61d3c84192550b72447492f927f0392073c2f2527f8e9e1d343e59103226643fc1ed861d09e21bba92fc57b0afe0f2469f844115ea15d40fd91af1ab60e5c6b352559c4e38441cb8e52a10715ec2bf83c91a7e110457a85b7210644548d78cfb23cb10bc89851af8af615fc1e48d3f08822bd42db81fb226344746af51158af615fc1e48d3f08822bd42db8429072e33ec0fd911d1acd420e2bd857f079237f4704842917fe22c41ec8ba91a3f207c36490fe8d9f1b3c36a80fc979f1d4c3a8874f02ba057c0e782511a3e17925e4cf8f17922f3a7c7cb490ea61d345f285ef17d130462dd802b08220fb257ac7530e9a2bd45a48c110bda30526dac02f06d2001269fc5bb0ea61d3c20885e29a5b4af40b94b27872e2c9c1c24d2b810a05f46968d2b1b36064c6da4d2d9f1e34fc0c58d2c9f1f06240ca8dce9f1716ec1f64f718a72147a7b5c22b0c2d3c9e1038e018412089c0bf4dfb865e04f26d1c49d1b3f0eb48e54d7d8bfe4b6c2e74d5d83f635fa6adcd5b1aba160a1d1c6950b41065e0c681971afa0e8a6c6c3930b6535fe87f9103103e32b499a4d7d83464b5c0f6931a918b0ca4393c2af05250e8e0c6858524320e8c39392b1084610a427f928b20451c9e1d1818d2672406c27fc1f526410e8e98990ff195a207c881818d26720e8c0e49255085213fc990901689ff4ce41b3809b031a05446cf43a38b0a203c87f9337103e4ce40c681ed03ea3c141d1842301363daa1d1c3a3202e0e9625a838887470d9c95b4197a672065c27f83a507f64ac421483a325961c9a1d1d2b10852108c430833b0b0a486487f933703da1c9c6c983a3260e3cc2454c099207d1c9e6c690a2874b13fc99c819710c2219c87f8cad10d6440c0c690871c0a38042ff87270bf24b2c2118429085a0e94840869b1ee2167a393ce011c0a161440781ed0bea4204214930d0bef06840be45f583da218419d90ff103e06040be8275030623148d783d889ff4ce40cb8585243243fc99b881f220617d427f83fb25620f6c2118727259607340798fac89ff218443390ff266e32b44359103210e3814700901b1e5617fc0fa85f70bf24b2c0e4873308520fcc1d281cf0d36009c27f45f5a672065c2c2921921fe4cdc9a485f507f64ac421184290e4e4b2c85145f5a1fe32b4843901b0bea17fc0fa91148e4f07b40fa8f0b205a364c98245f590c2219c87f9337195a21ac88190871c0a380480d8f2b0bfe07d401685f92596072421683f3074a073c34d84ff8096168404281931d850e8e462825f83da497a0cbd33904be065c87f9337103e0e8c27f83d907b610a42848f2724fe44c40f692ca89ff161440790ff103e13fc1fd872689ff37e47c543a3813a0e8c87f9337195a207c0c6815106ce13fc92a842323ce12b404d85f52596443c77645f587f63e3c6be8d7f1b4513fe430833b21fe207c0f6817d0302060c13a88c507b2171c1fd90ff195a207c1ee85f50a121d147c78d7d235d0e8e87f881f10d6440c0e488a907f60e8c27f872788524a0a27fc3dd0a123de21d1d0ff10d6207c88181c911520fec4308867195a1c9c25691e7071e108c1c983dd267614247c74197a672097c04e90ff195a207c9a483a3032e4954214934d07f640ea0cbd349074607640e9886110ce161440790ff103e06340f681f9032e0f64214903b21fe4cdc95f8f16832f13fc0be81830342065c6fcc4b5254d0e8e06f91e4832f0fec2e38dfb210637e475f8f550746065a8f2d0ff266e21ac40f91030392072c39381ed11520b0425a83fb2571097e43090f1031a))) (q (ReplayFast.packedGroup 6 0x12442444159935a26dc2f7899480231d343a78c1d02b216e437886ef0aea146c080802906c200441b387530afe47542f185e5008601cc222803913c610b64fa85ed13dd0d863a6874f02b216e460e86f100220d9c1aa8153030247548ca4159885a0d840ac8c1d00221d4c3a8835f06b6384471b8dbf16fe31ac2d783bb03721f945c0ccdd1cc11f9661787e496ff0d840ac8dbf183a00443a987510e9a0d7c1ad8e53179e375c0dd81f503162dfc5c28bbb171217b45c0838b0d122e0c3358e60979f10b41b0801102fa060c0a981591c2236fc71b8c1d06ce1d4c3a785930fca2f3c1f985eb039e05743d69103039207ec8888d6e979f05642168e1106c236fc71b80111876200c403881f0f660f640af8bcf235e18fc72e4c3b8afe0dc41c9838d222211123f2c17d03061d4c3a7858509621f9490c9145039e057c5e785eb1cba0fcc8a183750c8e46ba1b0c159085a307400883670ea61d3c0a885930b72384461a858510d248648b58c691ca630ec0be81a11a960e7c1b883f306c130ee008815906ce30740a885930b7230d4434916b18d230ec8818e370ea61d3c1af835b1bae07d40e481cf0bd60fcc0b39333228607046b78423223931a663592530306375c622c1f502e530ee0ac801106ce30740a885930b7243fc61ace4b0c6237da37fc7530e9e440c40f83dd07b62d2437f4c2f8c5637da60dd103103e073460acb4907b930260a885929803073c5fdd24303952bb61aa834d016e47fa37fc6ff03911c060e785ea8bb31d3c67085ef0bb2301a37fc1cf15d91a8691588508d3f475c3c985688d33122c34bcc6506e517662f78c2e82b31b1c1aa834d05ae056437f8df31c6a32ec16586991811076e88c87ca82b30d54216835b0cce1ca40ac869f03b609cc07e86c706aa0d3416b87510e9a15fc2bd8575095614645fd8b491886111472785d883b71ca4333842d00220d6c1a681db0526494c3638355069a0b5c3a6857f0af615d40be81a107a60e341c78445016e146490085d99962343c64841db80220d9c60e81510b261b1c1aa834d05ae1ca431385750302146434b8c0082b3307400883670bb205640a8920d0b2505660088d41183a1d443a7865f0cba15fc2bd8c3b02b2076c0518c6b188a010c00e83d28bb33074008836702a6164c0ac85d903b51a7e39486270d8e0d541a682d70e9a38cc904869e885b3074008836706b60d541a68af70b2616e416b87010cce30d43508275052605f42168c1b182a37c260dcc1d0ea61d443a7865d0cbe306c0b2841d0bd53056394874d0afe0b2c60688b31ba61112350c1810e0230d431386a100220d9c60e8af70b261ca460a8697969207d434b4c37813a309261ac01106ce307457b85930b72342a216c7010cce10b2604cc09186d1c0667986ff983a337400846a180221f04926469f981a1a665a48c368d2f16e46eb8c371b91180e8d787530ea21d34634442d80220d9c60e8af70b2616e43e08697085a38d434c8e36885b00441b38c1d15ee164c2dc87530e9e10b4730861f0d2a21a443284b1235e1d7444c8857228619e41f985eb039e07242f7859f07260de2216c7530e9e188434c8d2110d21d7461b8b49235e10b40e686a10d3e0b1c30186cd0c0b17b461a46038e862afc07e86050c061bfc38087fa986f161489988690eba1d4c3a7914307ba0fcc64d93090bd51a6631086950e5219e444c88648d2f1d0c68e8e2f1ca2394c313872910ca2afc07e88990dfe1c0433c867d0d321a5c25692570c4e43fc65685852266450c1ee8c0f08aa140c0fc81ef0ff5309e04e8df097fb12a48e54bfb97fa2fec6134bfd8c8619245fe4c158f821d443a68c37157e0d7c1ad85990b2e2e2498e8c14985f1b346174d358e52338a68bc3df0a3133ee26091e699df13041c74c3b83021d4c3a8835f06b606ec8e683bb0b5d2fee3228bfa984b391c3948e4a984307ec6b54c1d8ea61d3c2c385e50bc6163c008836718752ffe72987291ca12f2690f815c9033218443385a48edf10a4385d16d07b1040e2178818807307ec0fa8d54802300443a88753007216c40c185af072634fc2bf84410e9e040c38581b3223a0f0c3b781f502e62f243dd87b51bfa357c6d39219228a345c1b98bcf23ca33ec6118c210c8639723b7c0390ea61d442d785b102061c2c2bf8d3f088244740088dc5085235540fd8cfb23ca375a385c7530e9e15fc2bd835f06b60f2c0dc841d06c3079c2f5410380221d4c01c857f1a7e11043a78a77083a178c44a85b91b5a040c6af8e271a2e07ec67d41038afe1104214810306ca054c8ea410386aa0d347b882db18860d846b740118ea21d4c01c85b1030616bc1c9857f1a7e110470a8103169207ec6b0911d228234d403d8011070a1dbc40841039a7e00e43858103039e38543a887530b5e0e4c2bf84411792372453b8dad23120e1469381c897931d443a985b106be0d6c0b69163037244748c441039a7e00e470a87510ea616bc2bf84410e9e15ec2f585e50b1216e471b841d14ee0f2c6e4911d03ea46240814bab8ea61d345e4470b9c2a1d443a985b1030616bc1c9874f24a637240fa81730f761ee44079103070e12b458785e50b0e1c2c8c84b0f839e0722583d0ff059a497a01ccd3f210600e470a83650afe11043a9874f0af610742f183790b720f4471b911d1ac2) (q (ReplayFast.packedGroup 6 0x15ec2ba851f10ca12c42c2883510e644cc2e585cd07e6114c1bc8b791686074c45883fb07fa0f74211855b0ade1f3c1c685b71bfa001c8b280831ab6021457848b18b2a0e4c1f983791161147e08a83930b2a2c441f985c906f22d0c5e08c151bfe219441a851e982b21a42c2875d226630540e44bc1a22a16141fd913321d237f25a1ce3707f63842588d12f022a38dc1c980110afe15d4588842123962f0424587510e9a1a5471a86370d1212b4715915509112c4608a8e37072616544328379106a22c688a8dff0a3f0e3c2568e2b0ea21d3c2448361091645747194115872600443a9857f0aea1b1c4588abf185a045436586c90dfa147c58884210a32333a588d1cb095244bc719472d994e1e4228fc11511622afc36686c70ea61d4428f8c591925147e08a88b1157e1b2c363857506aa0d3439680df0a3e0b64670472d872622c41f98115185a0de437e8abf0ea21d3c396855b0e5648e45a183fb1622306c7194b43957e4aec6ff4b11985a16541c988b107e604542e48379157e2d0c36483fb222a34441b380290eaa36aa396cc2d07260fcc08a837916862de426a84530e061d0c428872d231a2c425bccd1507f634625a1cc311b092c462ba86c7116230b455f81150d961c0c38285190ea6044c59d472d985a045438184d50e86114c3fc879d105e0fcc37e88b1157e1b2c36383930ea615d4588851919c20de407b923916e21cb40974b11914a1b1c2ba86670d4a0aa415185190ea62c4404f8c48822b30b44588abf0d8e1d4c3a8874f0e8615d468684d50a3234143678c9b0aa2343c2588c9501be21cc2e585cd08a6149c08a8b4301ee32a45bc411582860bc408a4ca982820c7c3b44ca78f3a04ba651c7670add31661aa834d05ad30b645880110ea61d3c7188c2d18b234142838e3e98b31b1c5e54c2d802238c44588b0f157d306e12886330cbd2c3e36486cb0d9a306c87f48b1802217fc62c8b0f0726165c61685ff0b0a44cc4584c99872600441cb83791c1522c6008857f1932314422092bb116132663638355069a313c95d83dd09e20b5c67946778e5219da635c01118b318b471f4c4f88460e32616c597161e17fc36380110ea21d3c2ba8e3f0a32141c6834bb990ba12c20b2c16503d52c3e2cb86c700221d443a7857f0aea0d541a68b0f08422ee45e58d0719360b5c64b4bb9802238c436385c302561b2c5e58cd0961f00447188393161e2ee42cb839310ca21b48e5848b0c962f062548e32977318b47154b0f8dfa2ff471940119a7e00445874b97859607325c2c62117092d968b783d895ef062c0b94011994600421bec3930ea21d3c62c859b0b2e2f02008c01103da2bdc1be91e51c4d0df657b8c4f06fa387c31086271c462d947124af788522bda589c1a102cd2bde00881ed0ea61d3c616801106be0d34888820886fb0df41c98b1286fb0df457b801106be0d345c7cdd304110df6008837d06ce2edc002801106be0d345dc437d86fa2e3c5cb8d3f0d452e5e1be8b8f1a7e38bc00881ed0ea61d3c5cb8c2d8bca32642f14b978af615fc5c783c906fa34fc717801103da1d3c3a685b90882394c6548c2d194d2e3e008835f069a328c53b82048da3187c2c2437d98d60df469f809d1c550df63688b9718d632ac1be8b8f0c5e313a655cd3f06aa0d3416b809d197638aa635c355069a31ac16b8d3f1976379a635cb970da234fc00887510e9a0d7c1a6837d1bee31ac10281790d16379c30e8c4e98d70df469f85750a322e525cbc6d100221d443a6835f069a161c345829104092d9669f801106be0d541a68b7b16ca16e4102817905ae2f2c6a04b658ea21d3c319865f16f6165469f801103da1d4c2ba8cab0bc60fcc5cb8d6109e214641be82c118d602745b28de698d734fc6358e2a9ac31d3c319874d06aa0d3437782d71a832e546854b9782ca4382368cb9719761b4269ec4910d2d34760c5815d1a1345d40b946ffa2d621c2368cd090da2398431485751a7e14645cb801103da0d7c1a6820910d243fc3ae86ff039a14241608e4f1b3134263688e4b172e32ee00881ed23c931ae2dc801103da1d4c3a7874d0c6a32ac2f186ef039e0fcc2788db307b52e5e69f8b0f9c5634fc89e46d198d62e5c36882c1197643e48bd80108da332ec69f8b0f189e38d434a87290da132661f981cf17a736cc1ec4b0f997634fc00881ed10d2313c3ae8e33161e1d4c3a785eb06ee2f4a368cd3f0ea21d3464c82cb0da2313c6f34b979a1231aa5cacb95172d34262bd857f0b2a0f24651c011176e0d9c6514bb9804e08225dbc35f069a054c1024b97972e326c5dc4b958ea61d443a78bb719361b2c64a8c970b322e525dbc74f19c234242cc8bb70d9a2e4a684c7510e9e341c3668c8c99e71d443a68d091936326263dc18306be0d340bf820498f343e40e34c6b8d8e34fc2ba8355069a146463582d718f131ae3638355069a0b5c64d874f0e9a31aa63cc74f0e9a31dc65a86cd196531ae63d86cb18f1313e2c2886922661d7400881ed0ea61d3c0e481cd039e326c62785ea98d30d7c1a6820498771d443a692df0d1121361aa834d1099307669e86f0909b0df442682d4979f0e5c58a4bbb8d2a19da5ced22106e12e2640783848f9b1f340e64b858c5e37c25c1c6250c4637aa008cd3f00212dfe30f8b9c8fcb07f40b943618c46) (ReplayFast.packedGroup 6 0x2c4422085ff085226bc5754b118b2a15fc2bd8a4507a2147c2a88e2307361d4c3a784410bfe10a467585c90b7e4a348e74a458aa2147c1cd83a11c461d4c2bf8441148717fc2148ca48c13147c1cd85510742165400887530afe15ec2ba84210792290c25686091c1a0fec2ff8c9c8c1315fc2ba8011084215ec2ca83c90ea21d343048a451622187430f868924712c463a7874d21fe305488184f103960b0464d86f31685290e1d0839b0afe15d400884210aa2290c28f4a458ea61d3c588460980221d4c3a8874f06be0d5464e8ca1193e1824322859917b22de461f4a438af615fc2ca83c91706388c70683fb14862914620910f1ad52e0e5c188610b0a202c90c83871c3a49b46fe4551802215448fe4b7b87f61822588c5c70b9232e2304c7530e9e32742e28ca08aa30e8428f85510c12075c588809d23e63672588d1f31b611f3e2e38ce08c130d541a6861d0c6618d416b886110161654008857f0882441c2ff84291cfa320c5d94551874215fc2a8861d0c1115462a883a10afe182622085950afe15ec87f9103039207b42df83d115e915463a8874f0cba16542bf857b0aa212a41e445bf80220d7c1aa81ed1f1e07ac2fb911d007115461d087530ea21d3c3048551197a2dec65c45518e9a1d441d0874f0cbe15442df8e250d12147c36487cf16f6170c5888c9e8f9f00443a9857f0aea29543e784211bfa0fec64e46098742147c3a9857f0c122dec214844119492dee1d087510e9e197c008835f06aa16645bd8bdb02ca2e7a5bdc7510e9e197c008835f06aa170c5888bd916f305945cc4b118ea21d3c32e80110afe15d425484208f9f0d942bd84c31a162dec8ea87ce8c131d4c3a885ff196d16fe3a8857b0cce19c433484c3195d1546008874d06be0d545df816517b9147e28f8e35222e385428f8e3510c2202c43380111c620e842ff8abf0b3e19ac1c3451f9c2a004471883a10aea0d541a6851f1876187431b88611c6e0b5c28c886725aa2e5228fc7510e9a2044405916b10c2187434582750a3e43ac6e4451f8ea21d3430e889e8743182408a837d0ea21d342bf835f069a11043018205074218dc44f43a1822a0d7c1a6837d0afe110430182050412054c30485950742374c88a43a18c0607b400887530ea21d3c1d08c51229210a42ff8de11a1a18ac87f92cb220617240e443a18c0607b400887530ea233a42ff8e571bde18ac1d043a9802239641f983791685045608a8d0b0a3e0e6c1be83930aa20ea430e8deb0c56337472343a987260df41cd851f0aa218741d4863119ba37ca2a8c7510ea617fc55c8c4f21fe21846568867239e16840f6818302fa07d46e6809b1ae64ac490e84308a3f0e4c1be8e2b07360ea45bc8e34875318a42ff8c4f21fe2184656886706760e3c8e785a1095a07b40c1867b02fa05bc0cb8dc887431d3c3a688690b0a1d7489981cd07520f721cdc01123f90df608a839300221d3c3a685970b3a147c278839b06fa2c4472c437d8b7e0e6c2cb8abf0a3e15442ce8115072616543a1835f06b62f046918c351bae306c0e08d4b06fa14a41d04c1b9c6e2bc493e838c978313c43a7874d16232c443794b798c6e3372588c59506aa0d3416a8b1106ce15fc1c691f508892bc61f98cff16850e86434916b09aa16741d0882f0f6e05d4466831d15e11a16008835f06b60d541a68e5903ae36f22dfc5bf03da0e6c1c9838d0846045400886851cb238dc61a8d7e8d0b1d3c28f84f10e9a1bcc16085bf07360e4c1c681ed0846165c0e687c70beb21e42fc45bf87360e4c1c6857f088a0e6c0c08393071a108c1c783670a3e13c42ca85970b3a2c4408a874f0e9a16fc3798355069a47d416a45bf86ce00443a18e591c6e348c61a85bf0b2635fc34285f51cc12bc633687368737147c27885950b2e1674588874f0e9a0d541a6839b0c121bcc31b86ef0b12475416a49af83da447461048b183f6307a34ec7530e9e33ac31e91428c130454685439b822a0e4c2ca839b24aa39848e58695095239721cdc39b0b1a18d4458869517c50e6e3a7851f09e21d3437982c10b2e2afc3a886ef0b1222c434a866d0cd20e6c711865f04a221a43ec824f1bc10e6e2c488b107360e5c2cb8abf0cd219ac34e857f08821d3c28f84f10e9a1bcc16084d5072616542bd857510d2218425885850eba202c43991330c1226bc45081cd06f207b42db911d1ab526be1c983792229182655f855100221d0c1f993471c6234642e586090b9e1cd429482f30ff522c62bf84410b2e2afc28f855109aa04543a9874f0e86348471a8e2522920e6c8af8ceb07e614a4575882f063a233439b451f8b2e2afc2bf851f0cd222c44d78e351c4a0e5c1ce8e0f1a8e0d948af83f30882452457581ed03f644746b649af9162147c30e85950b2e1674588811507261d443a68689095a2bc44d792551c4e0de41f991271ba635ba44dc89b11861cda4d7c51f0c3a1d343a8868b0b2a165c2ce8b110ea60d7c1ad90ef05221f3c8ea89af23e606ea3e7c74f0e9a15d41aa87ce95e338ac3188de69163147c2cb8abf0cd222c45784b118ea60d7c1ad815102a606ec4d64af19c8e18c46f948b18a3e187466e47cf8a364654379451f8022147c71883930f9e16148998c4f07b91f3e0088e2118fe326228fc597157e135408a83930b2a1d4c3a787430afe))))) (q (q (q (ReplayFast.packedGroup 6 0x1a8c10585190ebe141c10286c90bb1082e351857f0aea004408182db0f821084363820b0a321b3a105c6a30afe15d4008810305b61f04210812b0e621cbc3a987510b5e44fc3a7874306be0d3427c850d0d96335c66d85ef0c0217b460c8cc5041601c41c5805116c633340a081310996328a367c12b0ea60d7c1a68ccf0bde081460b412b962204aa351c2db24a615fc2ba801102061f0421086c706be0d5436781eb0a321d4c3a786a317be2fbc2e18bec8d9f040c16d87c10ea61d442d78393227e141c36792ad1c0d1a8e0e787530e9e43f458b45bf8bfe44021d0c19302e50b6e2df913f05b6141c27886a30d9e0e84363886110ce1b245ca81831eaa004471f475f802238fc1fd8e068d93040c1b387ee8d471b1c1af835b06aa0d340a8815305ae06ec5ca42db8d8e15d428c913f00221d3c2bf857505b6108435183db0256347c66946a385b644fc00891fd07f6381c31686a3182a0b043e742db8ebe1b1c1aa834d0d9230e453482da8d9316fc53b86c906ee20ca364c3a1227e040c3a7838d1966108c3644833a27e20cc89742dba43a0b6a419c7510e9e20ca53bc5bf074244fc3a8874f0e9a04ac65a8377225e20ce30e865d17091d7e89f810300220fcc3af8b1118d638fc44a90ff0b0a122c40f883707ba496c244475f87e620cc961875e906744fc0088c6b17b243fc58791870dbd1d7e3af883322b61a8e35190fe90671d3c1af835b06aa0d3416686cd1b122ad490e475fa27e040c3169155091212b48f3842322751a8e8c391030396172436f45bf8d8e040c0088e4d0b7e108c8f384ad242629dc57a8b2307e62c4444a848b179638ec35184891066440c8c3875e96472bd4909912f227d2bd63168e3a94ef484c08185bf08460e341c980111c9a44fc89c8e088b7f44fc2df921107b916fe89f86c70aea208441288af0eba146471d862d0a0e1d7c89f8e3b0a0e18b42ba86c70a321a8c2df475f802239343638355069a1b7c0e585c505ae3382351d13f1c76141c2ba86c70a32040c1b3874f059a1b346c78ab523a916fe08183670e9a2adc37082cd23aa363a2dbc2cd0399147e17487fa87ef0fec5e9410382060fdc873816d0afe0d7c1a68441040a33c2081c3f7227e15fc221851f020605b41af834d040600443a9874f0072458c60f8c231c42171464c4103820644fa28fc3f702da0d7c1a682030afe110c28f913f0022393435187f31a622bd21fbc57f0882147c1fb8dcf0b6e1d7c2df8a7695eb0044726835f069a359c1048bdc94ef004428f8e4d227e1d4c2bf8575084238241fd812b16d22f4a2dfc75f0b6e004428f8e4d227e1d4c3a7835f06aa16fc0f58be717ca170c7c78bd28ebf147c35145bf8b6e054c1af834d0b7e2e3c2fb45bf8a3e387c89f857f0af60f441bc83f31ba6359c57a842b03da2f4a2dbc1530a3e0d7c1a681cf0ebe2c4c2db8dd304122bd22dbc57f0af60f44008851f1c9a44fc2ba84211c1216dc5bd43f7a27e1d4c3a8857f0af616c42d783f714ee05440d983cb1646374c6e280111ba20d7c1a682031aaa10ac2df4b2387ee37140088dd1069a0d7c89f8b23040635542158bdd83f63272591c3f7227e1d443a985b114ee06cc2bf85af0af60f2c0a88dd294ef00446e887530ea216bc1c985b103060d7c1ad8d9b0372075c1e18c3f1b850fde1aa835f0022494c0f587530ea216c489f83f718a22f740eb92f317550fde89f87530ea216bc1c98a7706ca0d7c0088153069a0fdc7108385101a207c1ee91d51ba604f46c8820901de2c8a1fbca7706d6494c3a887530b62060c1fb880d0f5a1f4c6d381d702b91f4e3a987510b5e0e4c1c243f786aa0d7c00881eb0e9e1d34881881f07b20f741fb84f10fa60b0464d86f30d0a3e3c0e447d3839a072c1088ba903ae1f4a64ec7530e9e308c64ccbd30b86307a57ac51f1c3e44fc6b3842b002239342bf857b07a2110c57a863d06f216da5c1c0111705324e1659104991f075c9234c83805a471263fc6270b092e1e165862f170d31662608292967f323c0718b3e989314341669170968700445a18e5897c32f8466a4c398e9e04ac66986cd18712c5e3a9874f162d1b263649142988312ac0564c3f87f6491261dcdd3084130c689987b08ad715ac1d34c2d90be057a5f0c7510e9e336c2e28be0984317fc71f4c1b83b6072a5eecdab0852369a5edcc0f0c4e21ea5ecc2cb1bdd2f0600891fa977f00a408c804c9767075c9144b9fa5b617425ccc7510e9a227a3afc0110ebe39325c1ce5703ae36ea302c0fd0ea61d3c3028c2296f321ac2e74b5d8dfa309a588cabf0b8603f2522ca450c56452a522cdf30c5237aa521c77500c126be3ba87b09163073444880608e171b2c5ae469d8016317231ec57f06be0d3410484450b7e0fcc5fb460990ce3d522dfc1fb1a6115461f9870a8a3f15fc22085510c12147c1cd83a10b2a1d4c2bd85bf07a20de41f98a4300221d4c3a8874f1af632e465b89af194916fe008875306be0d3434e85bf1af618f46af8209085e22c231ec35f069a29122dfc7530ea21d3c2ff842919d233ac2e4863d21fe32b42df91ce935f1bf431e8b492596340a34ec01106be0d344d78d7b0d3a10bc6af8a45a23a36b4102469d8ea61d4434e49af8ea61d442ff84290d3b1a7467445518a3e0e6c2a885950afe15ec7118a4507a2) (ReplayFast.packedGroup 6 0x4ac2ff85c50b7e071c1be81eb17d20f7c1f0437da41e342c92981f5059637020e3cd0b038e0df40b880fd157e15fc87f91870b7e1c0c38285c502560d541a682d70e9a2f5c3708043008a142c0fd8ae50d462cb22e5cb490b7f0df487f91030afe05c455f80fd0b8a07222bfcbc1038d0dbe3d9815e82e300440b886091bdd05c60e381710b7e18cc685836f16ba15fa1b7c5bf038e0df43a987510bda17fc302863d06de483c2d785850726172a302cd0b06fa1b3430245cb895a203c1c1809d098237822bfc57f020605c431e8cb10062161c1be90ff10d632b42e585f907e6108c1f6457f8c7a0df42f790ff10d607142e6436f820605c431e8cb100620d342c7857f06be19a4102836f0d0a470c223468582060da48fa4669999616fa31ecd0b0e621cbc1aa834d0b7e0b5c3a9874f06be32542f785ed18163214102820902da01440388b5b05221d3c3a88c970cce315414e828302661e943f14609813a071a2dfc5bf038d18162e285ef18f1071e0e38d0b002205c41be81030ea61d3c1af8355069a38fc61286331c860b5c6f586fd0596218c64a858509e217bc2f685d9101e310c6058e3b041210fc3e98e1c838f03f455f8d0b00220df43a6835f06aa0d343028e3f0b8a0b5c6f582cb17ae21a40f5875d24a643940e346059c762afc2ecc011184116fe69a8d0a87d32cfc5ba43e781ca2caa0b8c3e7002205c46858355069a37bc16b82cb116600440b88d0b1bde0b2c1be910487cf00440b88d0b02060da41aa834d1bde0b5c16585bf02a6164c1f383e903f635a404c8e4f1b210fa6081836902a6164c1f483e7084605c400880991b22342c16587510e9a07343e38879181e395c3448aed0d1516fe008810306d21d3c3a6835f069a08149018c0d13ba302c365859307ce17621f1c87b0bf50f863a68c9b0d9a2fc21d4d2e702c105c6685810306d200443a9874f06be0d541a6817119360ea42c9815103d60b5c4df8a390b8a28f21d4cd0b02e2326c1be810306aa0d341d486cb157e04ac2e283e105ae22cc63c43a99a1605c464d837d02060d7c1a683e3075208141b783e1179a073c63c43a987c6342c0b88c9b0ea21d341d4889f0b7d0ea63a9874f06aa0d341d445bf9a1603f4394837d0bfe2ffc9298b8318f10f8e68580fd02e2326c3a9874f06aa0d342f783a985ae32521b7cba90c0905c6685836f0dfa03f43948355069a0b5c3a8874d10c60b2c6f986890d1612b41d485ff0bde17b46f687530ea216bc1c985b10306342c1aa82cb04ea12b41be80110e9e0d7c434858522d6203c0b883831b8237849298179071607ac5fc8baa8753342c37e837d02060da43a9874f19c22aec2c285931bd620dc1f1836109124b0c6ed436f86aa0d3416b8d0b0ea21d341b78689075237cc1658c3702060da43a6812b148232441f1859287531d343a8868902060da41af835b069a16fc3948abf01fa04ac2e283a90526081463083e107be2adc2c943a982060da4008874d06be0d540a9859307c632445f882cb03d6494c6f6436f8ea21d3c1d486090cba122c685836f0cd20b2c31e46698af637cc6ed85bf0cd237b21b7cd0b06fa1d4c3a8863d0b0a0b2c90c8df30b7e1ca46f68b1106de16ba334c7c1098518f61be8d0b115a43fc6f99187186e1b82304cd0b1cb6482445643a997c61d443a6868b06aa0d3416b874f0aea0d7c32e865f1732081405b83a90c1214746588c068c13040c01880a502090ea60fa8c1321c90df68ad8d0a84172c341b94115834205fa081c3a9073618f410581030afe15d4008811508421f0472983f306fa1a146be43a9841618f4081861d19ba30bc730437d8c7a082c1be8102822b18f41058103022a0df66728b8c822b040c31e820b022a2d0c3e0839b1ca60ea41c98af11a9604ac1af835b1b7e070c58b837d24c21eac8a288670b4a12c4105863d020618743348b8086fb1d4c3a786c8822b18f41058c35022a0df430492071c21045631e81150c12082c31e83931c22082c31e8c35240d182631e820b02061f3c61a837907261f04729839b0fde073c0b381830c111fbe31e820b020630d41cd87c11afa394a2e7c5ff0b9d1f3e1cd863d0416040c3e08e5319fe1d4c1af835b03862c5c2ff8ba686fb18f410587530ea20e4c1be85af1ca51b3e3a9875117c11b262e485c7177918f6008835f06aa18f4364815100021fbc0f587cf00991b2636488ab02051b261a6874f0e9a15d41aa88328c7b040c2bf8575002210843e0839b0ea61d3c1af835b0c7a1b3c364802702a2054c5db87ef03761f3c0238d2b136626b42e289928c7b040c2bf8575002210843e0913f07360d7c1a68445041218f48f38d670982180c2ff8d6d15ea2afa31ed13f0c7a0e6a58cc55f063e478231ec42f0c79045610581030ea61d442d78c9f022a394a58bce531a9606546df46098c122182587cb3116c2038c63e4af58cd2065a53bcb1916a203ac5a7483385aa146c37947ef8e9e1d342c5858f0ddd1f3e3a7874d06aa0d342c5858f0de203ec16a475f8b16163c37781010de11d0e042801e8d9f00442bf857518751b262bf8575002210846e98151242d1a8e08985690cf71dfc3cb460190ce0cec2d292890cf50b6e283912e84170e6c2bf85750022040c16d87c108421d4c3a885af07760d7c1ad85b1238e1b1c89f834d0256)) (q (ReplayFast.packedGroup 6 0x30e2625c6570e491cce0a4814b01c6310c58f814f15b61174173857d027e20549778b0316ea1bcc31d8e5f0e1a22fc399882e98870d2c61fc6810e8130ee3868b74986b002c06540e781ce30d261cc009043e2ce261bc34b0dca33b43a04c358292052c58ec0ed163930ce8ef87e1050130be4298c2b908a12da1f3c6c706961cfc1f34b738f1e032259ecb3d01c62dca581c0e30a6e2dd257dc1490296053458180e315f5309e2c0835d0b52186a1f3c14902960f9c58f4c258efe1fda1f3c57706a61b1c3918b5b07ce05245ac814b01c22ca2611c29b18434b040994b5b8292052c36c86cd07d10f9e0a4814b0d960f9c5ad47158a761c52522cc131489307e1cb92b4983b07ec2fc4c1989a2190c3524c17899215542b74c158046025a251c4e70955127624e84a30205304e1c7846123cd303631b85b90df1302e1f7845f07e1301e2dc86350e261bda5ffc8670f552fe61d8838e97e716042bb8421029e052c0244bf186b205241a5814d0172316405d4bef829e052403a4bed8292053414880b897d334e41ce8e3897cf053c0a4843f00e92f961c9801e97c7062468492ae97c345d40ae4bdf831249125eec6ab0cbd2f6637e8621173d1cb6396811297af05240a680ba97a303245798aee979b0bd43864bcb8d5616d25e0c30f06852ef657980c8976f09d405c4bb1855e05fa5d5c2b3055605fa2c3c58705fe0c0c2f44b2b873e1a541b98b2b0b492ea60f3816a974f14e428d4b9984020b525cac3bb07192e3e1559258971b008c00e84dd08de040a5c5c433228d2e160018233044e01da5c1c36706d21b3a5c0c0cb15d202025bdc053063604ca5b4c4570a5a214a5b1c36506d21514389842096bb0aa43524b5189c6136c1c74b4f8ae611125a4c1e503be03f25a1c1dd03c603f2598c32d165b1a1c3a0478d86061e32595d21910dd21ee017843f07d90dee1b3838b10f60de429f837a96471ff497c8618962f0e348f384dd07a52c4611586c90ffa0e32586c7fd0c3211c40104af58e261bc2578c4df0d792bb6145818095cb05fc19482ab0021290e521887e957f1d0437c4a4587a60e3a459c8b3145310bc219904a916f0ccc09e48b39e2e10a478c489f865a1cf2441c22b0c3521ee0e3837b10c7136c081484f8d421c32426d12106e920ce0b582b302cd06c60d892588ffb11b430c47d383421f4a3f9d04f073241023f7c53f02051f4e0b382ff24b11f3e26080be8f83068c0bf47a788be11123a9c68b0d22137c3624751857202e23a7c1ad02f91d3626e82dc8e6310bc1ee472f85223f7a382c22d05f203f2381c1a30b691b860a7814d03420072367c46308811b26231822b0c311a8e407886e8d0b17a42f284690c3119a623686148c7b0fec1ec4609a1e2202c1c3866f02e9181634192ee8c07137c36145d985761ff22e5c30d052e47422dfc5370b4348ac8c6870f059a044a2c1c5370b9215fe0898cf70e1d15ee15186450d4915d619686870e7910c62048f8a87c30c1c2f087228747137427580be8737048c053437da47e03221b1c4ed0d890d7e20e837886b70134024822f012d0d560d5828702fd00460089286869b004491e43418022368216fc01124f10b760088882838f00443d3417180224772081c0110b0503f6008836280730b741a282de8023071c07e81710c6a309c1cd80fd02e218d408180110ea61d443a7857b0aea0d7c1ad8355007207ac1398341069a1a542ff8bf3189634342e486490d9e33d420584aa869b00e408180fd0b7a2134522839b096245143a9875106fa36746f681d724ba16c21a0c35b01fa05c431a8355007209cc1af801103d6040c2de884d148a0e6c25891450ea61d446f98b831b76056c12c818317a216c42ff8e508073071c08180fd0b7a21341ad834d00720a4c929924d19c60e6c2ff81c7007209d408180fd0b7a2134522886106762dfc25a84ad0d2a219c2cf8393071e36e201cc39b020603f42de884d148a218443387530ea20f8401c83410d2a17fc1d18c7b18650d060e3810301fa16f44268ce2807307b401c81810b4100e60f681810d2a07b40818039068210fc3014341838e0e6c08180fd0b7a21342bd84c3068212d42ff884e87c3040c07e85bd109a2914430880b0ea61d442bf83e10fe616bc1c981f5169210c46e28bb1070510c60e3810301fa16f44268a45007216845a4802f0b0a20dc3e0843f08620fc451484f106c1168608180fd0b7a213466f43e18afe040c07e85bd109a29143a9875107c237547288c2b0b6115fe0e3925324950f8608180fd0b7a21340e3857b18d222dc261924b038e040c07e85bd109a29142c2921910c243c43a987510b6216bc3e081830726360c6ed93231b850df604e81c7820603f42de837d1c3a15ec42684c302e218d472180111c7e2914430887910ce391c0e38e3b0d2a1d4c3a8835b069a17642d0859f19fa060c1c983811716473c913829286fb040c07e85bd02e218d472180111c7e2134522886110f2219c72381c71c761a542ec859f07260e34627843f239e07ec6b241c78ea21d4c2d881830022040c07e85bd1c7e05c431a8e43109a391c6f58a4510c221a487887b3038e36c49298dcd198e05d20e3c1d702b505c608180fd0b7a1d3c3a68355069a3072095cd27070903f60b880fd157e342c08180110e9a0d7c1aa85cb0afe) (q (ReplayFast.packedGroup 6 0x323677484291dcd322e2148b90991310a479e4c85824a02ba63ec14d0296029a63dc29102fd31e6114809698ef0be40274c71a21a1d644014c6b86621cfa634c1e903c203f2630c3991ce53166232844698ab04942554c53835a008a625c1f515ed310e16690ec987b0e641b94c3b876e12f41c74c398956139c0534c37a5a63bea61ac5390a7e0fba5accb591e15309e40483869847030c0094c17813a3c7a606c3bb071d2fde0af86470b492f9e0c58bd784b2057a436c1cf177d11e62c2921908f20dca3d7c86d0f5d2f361fd8c86971f0fcc5df4b7581363bb25b8c3970d2d2dbe78c83fb1e3d2db61658b6096d30b2c0e54b6781323b8a5b0c1d722b2346a5afc09b1dc92d7604e8f2096b70e640c4820a96b302747814b57881e040a5aac51d00492cf63a683f09677073c02646018c3e180259cc145184503360a280cc9653051c59d4b1f828e30e258cc14116310d060148340911f1d244474563861a158a58ec44f182d2c6e0a38b688b970b8c2e546778c4e19da327c61f0c9d03fe3a480fe90fb051443e4b0f855a2e3a2c1c2f30b0521d63a388748dc7195c37140e189b203820dfc537179906f60df835703792c0e26c8b5c8fa314dc3e84afb805e2f9a573c3330e79176627485d886c70af41b1460589be18121f0c54507c1182630485a495b70e7c1b94a77860e1504391498786ce054c2c948158a5a0ffa33ec6270cf91cce14881808de713542cb86a68dc70c0c15b87210ae21b122eac225040516fe0f381668ac70b8c14b87f6886b3ccc2148f3a82f3089c19481790405042606582830fc21e12070c2a90d4d0096084802501e6009408480e901c104b6065849b10721e1a070c109004a05240a580ef1635033626c82a9167100960a58025165204240a48b1c804b0424070812d019a0b1401243e982f20812066c14f0292042407080e3019a052c3a5874715ce2dd42ed85dd009d04b60a78149021203840718adb019a052c1a5821b044629dc57385d50bba04b439f87410c6e1bda096c14f0292042407080e315b6088c57380cd0296086c53b85df16c2177458183e905ce170409687d1117e1e6408b40258292042407080e305ce2bec09f814b06a615dc01285630ace133426984d909ae2dbc5b68b3d16be315462c8b1f23b630ec3638b5b0caa1c82012c149021203840718afb019a17040a5843505360aa41508b57167a2d546218b1f0b7e0fa458186f316b61f4445f88b511861b8c2ab8b6f0d0600943998ae68dc7053c0a4810901c2038c56d813f105e117439b8ae70cce00922dfc0cd0afa0d4c2bb88150cae30343904435829e052408480e101c62b6c1738afb019a17042be813f029616048e88343100a30d45af85bf16b210d43fd8b030a6a14c458780cb16da176c003837715ce0f4c2ca8b3a886b042407080e302922d7c0288149021203840718985130e03340a58581069610d45b38445088e16ec1c58b6f0aae2c7c39f87410c6e1b8c37b4b59827e038417391d10b7e053c0a4810901c62d6456d45bf829e052408480e101c62b6c17380cd0b82052c22b845d161e2b9c2ed85bf07d12d663fb8b4d8efe01fa070c109029203845ac4b3b844611746384b21a3a246d41304ae78292052c59d80e316e100960a4814b02120d2c39e8b1f0afa0d643618afb029e05342d485a7004a2c845eb8009001e2b9a590c14902962c840718b4c97af35243948d44967b042459e8c8c87d304240a4814b07d12cf60a4814b16792f5601583ee8c031a5430046e38b721b8a5e8c3f3190d2dde0f69104967f22042fd467d8e5219f2585c5bb005610441f74b098b0215dc1b4836508412b8e2608bd6909f18ac87f467b8cf6020a066c0cd021105960d98166821305240a5810902c91e0635585ae8e171aac2d843e7885e2fda0b2c34b06a60d641ae8d89013a35da096c12d0da61b345bb412d8e162d62073c7990225033607380f30199039e06681490296039c0748b1a81cf03bc066c0e70b020d743c0814d01ce2c2c0668c8d09b20aa4584814b1652053c571814916b204fc1a9857706ba088c22e812d167e1c8c392884f07ce0bb41788c3d17aa317400481651725213e51a8a3702922d640a5831f186e2c7a1f3c22317a104b611184d905520bd41f3812d17a10f9e29b845d01fd033658480e7029a2c2c0a58b29029e2b8c0a48b5907ce15f41ac813f06a615dc62580cd054a0a6c1508b9318a630f46138c4319162c7c22e855f109e1c9436085d9167e199c63b853709ae2c62427c14d1616052c594814916b204fc31d86590cae322459f853109a6213a584c0e70b020d743a587818c2e322a066c0e718f2312c630814d1616052c594814f15c605245ac83e70afa0d6409f834323a21e044028c35245631dc6358b93001203346448c690d8a169c5848c8a98d7039c63c8c4b18c20f9c6354c7982922d640a5831f062e2c7c6218c529897052c0738b2902922d641a9857705da0bd461e8c4b167d31ae0a68b0b02962ca40a78ae302922d642be813f06864744402922b186a31dc2ec8c691912134c0644c35900a135c61a4c698c76195459f85370e1931860a78ae3043e088c5c98c27191531662be8149054a0a845a68b550cb2176261dc57d06b2052446788c10e6e199c360863b0caa30ea62ac34b18a319fc3a04c39854a) (ReplayFast.packedGroup 6 0x12567c027159d098e45d91a304c52b3e0678ace92e325bc4b88004959f05140a38141159e00fc0a38141028a2b3c57e91151602071457f8329227308a4104513185f60b5241ec01d055a20f2893d22d0d51448639f8688a2370cac6ff483d860a03f4116883ca22f03dc88ac2fb232920f6117801c8fbf062c1cb8b27070a2e444048811101614b48a2885722d6057c2d2817505d60a742688647047a09843ef883d0932444623f8860999f00ac667810316ae32c2885c31b026132961558ca49feb2e9c6034f778eda486400983730186122c0564f6d831245da7adcf6d1ece3d742838f5a9edb3fd4286850b1fe5375e6eb90351ede14348144dd79bae142c2838f6c9baf375c7bb50eb986a43aa883c81d10f2303a3f5c8870fd53d8e7b086fd1ec5440615a80b8a1f30b8c87c50fd88e2186287cc29f23bd43be194822b01f943b62f385e3060e150439050eb89b63262431c53910c543a6232838ca1cf137c3569070a1cb11c4870c1190091435e23685e2a14304942a550838b6a16bc11a91c6a0e31aec27680bf017640ce1958292a057302c8f84fdd85560ac432f4fc580723e3e16b8325020d3e2e08c81069ee30acc15b85b48fdf0c0c13947afa3960de426d87ee8c9b1ebc3264f3d87664be42d74f2193de26e42e289f29dd3054c0024cc383ea330a773c27124b1398608c8cd296730c5c59c47898aba1e22594c74b16512c663a28b189cbf054c8d04e5d82a633b259ec36916792eee30f8bba9cb71d1c91b4d238c62348a6b3c0311acd34860188d209cb304640824e57856a09ca729c06109e20b04094810c9ca3145c45c4e4d86ce443a725c6350b72261a723c2f905a9390e38986ee9793062c5e44e3f877616d271dc36902a616f48ec4e37835a05fa71acb950776123a43dc02f087e21ea6f9c1531b692f763198bdc9b1b37cc6c64e338e2646b2718c1ed02f538be38985e49b1b202c87883851b1a05ca6b3c5bd1acd34862de8d209c5706dc15f4e2789b61a32712d25902d6067c5a14e23851a388610081809c3f16d470ec2350c2d385631986ab0cb9384628590a09c1f1c4c2f14e0d83ce460a705ce0b0b7216ec8314e0ba0f216f482e4e098466025a3e6c7290f99381e23783d29b1b060c6c64dff855a0a4a6fec3330e8137de011801f046606ea6f9c5fd0bf137c631a919a9bdf1bbc37b832705a936c63898db1180d198e38986629bdb09f48a64deb830605d26f3c1a302cd21f626c887c9bc3060c2df4ddb8a0e0b2c8b84b55908212e216cc34b0aee0d4c16c8b549baf14248154dd58c5618c48194dd19f8a18a46d34dcf845e334268fc1f51b1d21ee1c6887b23cd2db612c8b6c8dc3094468f448f8d561e042da823519f11236247848d0ff519f643288990cf917de37085f695f718cc57d4dcd8ece233a59ec5bd23412bee355866090f72bec21f8b3d10f534b61388d2d23053726090835a9b8b108c67d4d2da4b2073c0c18d2c9b8707d488d4dc18d561a2253bc62b1ff91f4e3308a770cbd17de3e985f703422c4c0bf9259044a0ca45d580fc9b7f0b2c7bb4ae5a5ae068c92c8ae502cd36f62338b169b773c943108f209b732eac0084db38d1a35143444db18dde0c9c3a04dab885e0f62301c2b70c05144e2de85129b4f3ecc3138fb49b4341ac30f90689b3b189c7c44d9b8c52418264ac2851929366639f869091471a9c1d3c8a3074d290e2178a42883f105c20f4d919af634626c7c1d7039136160eb92ae97ff2ffc7aa4d7b87f6316a6b9c43d0205316e90c913318b60dc26b7c517161535b61a481ea9ad707cc57b4d69885e44ea6b3c51707dd3596316905696f32de41ba4d618c52065a6afc42f15d53556042804899bb1c3467b8bf48a2735542898cdc97c3062c0fa8be09487290c8e74d5b859243b26aacb5707dd352e1dc838e9a930ca41014d4783ae342a6a2c32d0e7d350625d838e9a7f146c37c48a18856459c45047638ec6038269ac83b093134c6412934697c32f8457b4d2b8522491a45ac8b50e1d349e69384b08f1f1e3c460488d83321f0c44648b5916a211c2884d27a23e2daa691c6250c5e435a690c51707e1347e37d8cb89a37419431790cc9a33075c9204d158d261692687c6310c4641c2686c07b00bd342e16481ca9a130e5c74b4d079fb2064c7e34bf7832a2fda682c6310c52411a681c399070933f600f92eb003933d63178f4699e7188c3188fdc99d7188c3188f2099d315cc2204b7996f2200a672c22901f9338e1cb9145223e215c0ae8b6b0b8e168a20fc41f0205313e1c98c4e99c30e4c256838e99bf04640544cdd80562d5c081843907d9336e22f842099af15cc29f835a99ab08c411b804a99a7011c93d804c99a30bfc0f54c6584e60c040544adb98ca2b6a667c14b029e011a630c39718c133361488c8e99530c0417f8ca906a20c0417f8097008d332e0ca815f00261db43d84cc785ee09ca662cbab04e51b7e37e86de997b10a489d4cbb824a02a265cc1610ba221ac3d64cb7896245148854cb5882e024c0254cb3883e32c6092804c995f1d043784cab85922d82654c04d08d6011a652c32101f92d5e2038b5699470ed400f4ca18f6607b4928815e993f15cc5a78b16993b033c06880b502fe060411381c299370fec2594c999816040a64bc2850ea205fa64ac1a902fd)))) (q (q (ReplayFast.packedGroup 6 0x37460678e549b9704d405d4db9820e0bec16b4da9885e441c1ee4da7819e02ea0d4c1a5035203f26c4cedb1d2e096475a4d7788be0ef41bc4d7386f2117c3d741b386ce05440b281b32476358e1dd802098b337443168da6964b019c232813d068a0d1c1a4832b012e2d145928c589a73141c89d4ca59f6a0b2c7bf4ca383e622c264cc09d1ef13166232809718b20d9c3aa8c988333066448a8817147506666518199038a205c4e84c99819e326409280a70152129c1394ca39216205c4f84be997d20fbc02080a89933033c25e8103076a43a46514c7d8b7a21ea0b9d16902e500960128db895fb009457e47af804a1eba634c02522292436012890c97e700948774bed804a445a5f4c02521d52f96012902a97bf009464c4863804a218a5ecc02519492ede0128e1097370094712441f804a107a572c02515c92e360128d728a2700942894b57804a2d5a5a5c02518d11276012849c968700945a14b49804a2d22577c02517191d36012874c86f700941bd4705804a1c12008c02500210b7e01282de85bb009416e41c7804a071a081c025020503f601280fc95c7033c6294add88060de23dec74506322bba3c1c5b91cbd1d8628383da8dbf188436f457d841206022bbd133268d0d760e78e3286b310ac5c44353a446206a1a5c6370d190d06312886085b306240af414f89162e420a5c7bd02ed0096012834082931c4c32f403d97e645e2012c149004a00f40a7814b2381009628b8024829305245ef8d76829b10241bc414986b20d4c1a58761176e02745f68dcb0aee0d9463e827302a22b8c16c91f502920d741ac876106a615dc63e8273176e0b640a6814b01520ddc2be8167007a359c012458188660e122bec14f029615f21aec35906a609cc1b28e41029e052c1bc835d0afb46048e0435d87e6059c2d981cf1b12177c7248bd91c7905266b18d391b960dfc2be8359029e05240a5858106ba38e45f483d10382064c56e8b4b00aa2e6c3c1844285b3054416c4ae3829e05240a680b90176007413a84ad03662f9216ccae305b1362631b858106ba371c30b4d4f89b22fc615487650d491d861a5837f1b5205240a680b901761a0c256827517da0d2c1bf814b013a372c71687611a712ede1a5837f1b512b8e59e8d4e8ca716e4676434b813a05240a68e19176e2fc45718e4502a60d9c701814b029a0d2c2bb80a918fa194c2c98e29004915de2be85770956052c0a680a886972fc45718e4502a6380c1ac814902960d4c1ae834b029a026405d8d89095a31f405488d309523904139803d02ce068c8f68e38804b0b640a4814b06a60d2c01282d700620412714ce4b0b7a38f40cb8e289c0718ac3188e031c8a34e4716c149029a02e405d8275052212b42608dcb1c32053c0a6801d003e060c1c981689c0718c43128e410c5639140a4814b029a02e405d8275052212b426086831b961d863b08e19000e15f42c083cb1c060e640b48183032616d471c4e138c6e371a3e6c6270f9937a60fd8bda9aa710bc0fd8c0e807b354c01e4b5387e62d4a5f2c359029e0d740a6818303822f940b44dd9a5262fce879914c807b00f40f3803d02a248545f9402586a615dc1a582d70a3200926e3c5b9181136a62be8149029a4c6201ec03d029e052c0248d538052353e2bb851b0681076e0ed81c899fb06e42d94bef83e6347201ec03d06ba0d4c0f5841d1bb202747014bdf813637a2584c0a904a2122c59a47ad820e0b5201ec03d0f5a079c58487548f5b00f43d683f306a60d740f584110bbe2f7a3d6c36b039e0fcc2c0857707aa10840f3803d19fa34943d68d4f029e05242c0844100e91eb669283d50b020d741a5844117de08240be818302ba1ec43d6913322060f6c0e584f1058200921a0c57d02920d4c2c0834b004a0d0416a4d2582a6470a67ec5770b020dac1ea803d0842079c1f9814f02920d741a5820500e6073c6a78cfd1a49353e1f38d4e9a4b0f9c6928d5303ea2f8a67ec1cf19f934ce0fa842917a52f7e0e78da919fa36a45ef8153238634cc1b5857d0b020f2c7098399248a060c0ca8e2c99fb053c0a68cfc97bf34cc6d4835906ba06e46e38bdf07260e7c716c5b31c5944f606984a10151445e88a92711b3e040a88ac49f094a040a86fc2bb045a07027ccc4e524ed38466338181065e03f2672c3971805319e0bf822703012c062dc92f495f306940ff817c95ab13840604ad386462bb2568c4dd21bd2b3e78484291e0d2b3616682cb1ead243626d85410205242619580be92070c0c390456b89aa00342ce856b010123fe47f8f991c22425a47fc8ff215614347cd48ff8a12141c7d248d386d2319a3e1c3d70a4e214442485108067033c0a18145006623f447f814115f21f0c195883da3aa04f23e1c143028a00cc47e8147159a050457c88ff00c6001207ac0f502790a1648a819992122434002413f83321f0c4534033920602c40a281470066021401388d311a20012019c903065604fc41e8091006603f408f813c8067240c41e8091222e00cc01f832b028a2454567800512120a141014acfa1c6243648381c51215242648481c5121924564898915000920f6481832b028a04fc0a3883d003a2b440bc8ad3038a2b5407b813c920705140678141159e00a44814aff8726008a57ec32919c92b3e0678acf02820514481c9031202) (q (ReplayFast.packedGroup 6 0x5444a089570da623bc20f840f1eb60b240eb907891df000409286a70a7620ec085847d0ae2107c477479591ee000409286a70a7620ec085847d0a9618ec00b85730ae2054472d85c10b8a1e5451a8ccf03ae3d6a3cac0010da62ab43ca804691ef11f4179854b0c76148c66e447d8d4e14ec092882b002e0df44e989c711ee11f249fccf7037d20ee000883a91ef005c41589d3024a24d417a86a70a76272c2c7854b0c76148c000858b0d8e1c5437781bf05ee0c9c45f82d50f322c0c083447d800211f44df883b85ee3f1223ec9cb126a000416080eb0da6042c23e8fb48f2b08dc30b46a7802e0004658454b824a0544415801706fa163c000858b01520ad413982f70a961a9c37b454b86fa49c43ca81430a9605441be80a9056a09cc17b82e1068a20ac00b85710a46000447b853b156a042c4e58a91146a1d1c20f804717421e6c49f898501c632944778f631076124437e8f90927f15cc2b88523027a019c06780b323ce2a0454f83cb163a294247bc0171831235609a81048f2b152c00b800112ae1a9e29d804c8a97005c0008cb3000205441be80a9056a09cc17b84f10216162c2c7882b0dee0d4400b854b0d4e1e544e38a99146203ac36988ee8f2b15c415a86c10b16054413982f70b1e20ac27886f7002e1e544e98a3d01d6329447784750db22a9433f8ac88f2b15c415a86c10b16054413982f70b1e20ac27886f7002e1e544df80e902a223bc3658f63148220ec33f86fd146611d47d7479581d611f465246a7800213c4085858b0b1e1bdc054815302a224d44af894f12821b4c47780f1125e033c05981b912a624cc23a90351ffe062476b454b800205441be80a9056a09cc17b84f1021620ac2a586a712ba257c321894e8d4f0df441582f710b6162c2c784f10dee0b841a88345002e15cc0a180eb0a561e543cc91b911aa274c5608a990e92134447786d915921cf43338ca508ea2a942ba8a25053a0c341a186a7043a165430d8aba91df05447df81d71ecd23560a886d31f7e3d9c0eb89c70c86274242dca3d1476190c518454b82a20df405482b504e60bdc278882b0a960d4400b857116ae0004278810b0b16163c37b80a902a605447ad8dd711aa216c49a895f12821b4c0eb90dc90b7054c000815101ca03ac4b880cf016602c40dc885a91ab3ea47d885071f85216e51e8a3b146228cc509899b08ea0a740c5885a9077075c7dd482b802e15142a48c188e3b253c1b689468d0707d44ee438b8036471a00bc38b002e15142a4871d1b9d0e2e1be8151233a0ad465d401786fa005c27890a10ae205441c5841f19a10e2e341882b06fa0bfc2c7865d056e005c31d85730ae20d24107822f044a08b4207883b071616cc3618cef11aa11043ab48d597ea1e5c3cc877f117e06fc36386d305ae266c51c8a2b08ba0034041483b91ee2fd43cc88bf037e1b1c36982d711c50e2e17f801710561a0c112822d081e083c1a481430a8e13c431d800107162fd43cb87990efe22fc0df86c70da60b5c51c810b08ba3924041438b86fa49c431d85730ae2148c54c8abb0e9611747168aa50eae2b441c5870b09851d5e4f98abb0be22a1a341c571083e151c415895b12be1d1c1be894f02a20bfc2c7865d056e02a400b84f10c76148c0a9800119a249c4021840f0692089411688d51c7224e4499814708ba38b44a9883b12861a0c3858293127e02cc0b781070ead1a0e49c88d50ae615c42c781530b161b0c56886830cfe252c8a0893f0dde015c0b78f12907724cc46a895b02a60e4c006859b004216cc75380b502de24fa415c1510462177c66840179076005c2a3853b12ad005e2c7837d0cba18ec29180010b1622540928dcf009202a44a789470b82178c00b882b128520ee2c7837d0cba18ec29180010b16043c05488ef156a2a6429d91d314e2373c02485c10bc6005c52c882b899e0db4200849b107620aa00bc5730ae2005c2d383d291df043c17f800102a2396c5fa85c10f2e1e64668877f117e373c1a4822f044a08c40df853b11de27ac55686c70ad20b5c0288053021604f44c24e2d8a9a11d42638d3510a51d5e0a9858b05aa1c546eb437d8eae129c1be47578a8614fc2e08dce86fb054405185390a86150429f858b000230d471685e905fe46748c08347052a0adc0248e3d0eae0df4490892917ea1e6445f87d10d8e1b4c16b89148eaf2ac45608bf50f3222fc3e886c70da60b5c51d437d828615cc291858f0002162c3a484d906fa29c455a89b30eae1b1c37b82d501be041c7208e45150d1d5e55a81530002054416b810b147a3d6c6eb82e703121d5a1bec37d17e93926363815302a21b4c7ad8dd70312266a71ec5730a4600044ab895f128e23f44ae8747028a136471c8e3d11761c3c174894105aa037c0838e411296391603384449c83153c22687c29c7b13645de4e398d8e1b4c16b89409c5b150c29f8dcf800205440248dcf009938a62b98c68983300040264b038a56044c4df80df11b70c9499543b9897a2d440a98151071e0ee427581bd132602b41d1838f09d6241c27489d10552479c5a889c7098a054c0a882ab01760cac14986671c52236c00480cb100a229460c8b0313a618ec3f74e2980ce337c09e4e259d4e3b7413e8eb49c330a9c2cc86a69783085c5e04e1189ca02aa701c223010100d606780350039) (ReplayFast.packedGroup 6 0x96c4a5895f128e0f5c2a782ef1169096e09388c10a8214fc00b852305da044c3cb8799105a22fc3e88a71150e0f5c22683fe824f23042a185410a72005c2918ab512ae0bbc2bf40e98b1600044608c350a86150429c80e90b1e042c37b825b01d628d208ecfd701363d5a075c15108f9005e3ed80e9002e163c000858b02a203ac2a3853d07de281c08e81271bde3d6a075c01701d602ba23ecacd02a23f841648f6681d703a400b858f0002162c0a885390a8611f44fc80eb02161bdc16482cb1ecd11f600b8543127a14fc29c858b0f2a170423e85e88f2b150c29f80010eb301342a5c00102a20be441d425b8b1e00042c5815102161bdc7ad40e9802e163c000858b02a203a42e0825b0a961d640eb89bb118214e429f8543186a27f4024822f03d60be44fc810b0dee0b241658fab07f612947cb475981d217042a287948a97005c2a588c111de03a42e0879504b6095412c85230b1e00042c58151091614e42a1804d009208bc0f582f90dee23dc1fd875914e233744a348f7894e00042a185390216096c12c84a521261f247c948ef81d2170412d82590002162c0a888c10a72150c61a804d009208bc0f582f90216129c04c8fa89183005c64247db802e230212dc0170fb6096c460c5410a9202ba3edc0e9002e075c4dd87db0a97151c2a547db82a2170400b89fd0f2a283c2e18a0b046207ac18282f901d614e405740eb93f224f4507858f0002162c503810b0dee03ac3698f888f9314342d04795800205442a4804d00920c1c3ed45a1859a28d212dc017190a168412d475983ae0fec8868a7114d2200c36987588b431b1c29c85430a7e162c0008c3501d215cc2538c690f2a1bf45388ab50f9241640eb850b13a63df42d0810a8f930fec283903e8f2b411482f906907f6141c534425b8b16000461a825b0f2a129c82f47959c5214e424580e90b1e162c253904520fa075c3e4425b84ba096c07481d70a72150c29f858b000230d424585730a46163c634879520da416481f87c98dee0b04638479583ae163c2c586230f2a418c3e486f6907701243edc22f03d51e5631181d702a61e5496290048f2b075c1fd809b221a2de44a388030e96050c08991030f32072c5e081c8824b0fec3118c8681d30494074447d8b1e162c17c82c50dde0c9c23e40e9802e029c0748017015e14fc15c8001009a01241168015238d182e15080ca8b430be4162450189aa103e15187db0c8a449a163c41f0bc503a600b80e90a8202ba0f8c30702a2177411881ea830f115430540e9802e000420787950a7e14e407482c7141e24f44cb82f5028606140c3850103e20b1417c804c83e3005c50787470a46163c0a9858b0d8e1bbc38783271182476c0f8820513b1140600b893d06920d44162847d85aa037c23e42c781d21e5429c853f0b16103c29182c702ae14042f489d3126a0bbc41d83270b420d4416282d50d8e037c2bf483b9396274c2c7858b13ae1bbc365803920f2037c12c88748b430c9c0a982050a5707d44dc45018b1e00042c582f9058a012436386ef045e0c9c16a80df0a46054c280820503ea24e2280c2ed02261e6445f87d102a608140fa89f2858f163c2c589b312660bbc60c82f9058a1b1c377870f064e22fc16a879901be044a162c0011f8903a63ca8539081e005c2c780010b161bdc08580e9132e26cc499899b135203ac3698f8904b21402074c187030a14e400b852301d2283c49e89f905ea14ac16182c481d314e40c281870002042c2c5858f0dee30d41638a3d128228d472d825901d23df47c485071efd03a60748940858f000429c810b0b16163c37b852305c60b1412c82c90596129c7e142c58002042c2c5858f0dee0b1416387470a56255c369870f1bea4cf2295c747028616848e842c792be2ad40a180eb0a5635e48cc42c5858a0b1c7c4482b82a6089410246a7877633ba280c9b31cb624ca23ec017141e0bd429186c70afd039e07388be881f005c0a9840f08fa02bc04c84a7202111f60a9847d201e0274817447d8b161a9c2f4847d02a6026c805447d839e11f2207c501081d1e5600b80ae8d4f005c2a5c53f015d140600b8153000214047b9900f112e11f429f8b3a8a03005c2b881530002162c20f804d0bc6073c0f4823108fa3da444b80a70a72041c085832501a203f223ec0170a460964507893d05ea2e843cc88bf0fa20b2c0e587c5228a4a8a207c01702a602bc253837da59240c200bc5710d4e107c00b81250b1e1a9c2c5854b081e1c5417b882b06fa197415b853b0dde0c9c07e850108fa075c3ca82d501be18ec0a98001008e08cc048883b240a062404e8eb6907726cc43a89328f2b054c000902f008e021c114823301223d0476881f303122652280c6a70b16152c207871505ee163c415837d0cba0adc29d86ef064e03f409280170ae200040a885011076107c02380871ff208dc11487951df520ee04e85010d4e162c2a5840f0e2a0bdc2c7882b06fa197415b853b0dde0c9c07e8125002e15c40008151083e011c0438fdb046e08a477a879583e63c82280c15302a247ba207c001024a1a9c29d883b021611f42c7882b06fa152c32e8523081e257c54c8a3d156a0bc40758113194a23bc3c8850108ea1b643ce8aa5159219fc39e8ae7061604bc4c6440f8f2a000409286a70a7620ec085847d0ae2))) (q (ReplayFast.packedGroup 6 0x424e31186311d710cfe3be877f15e6215419f80ca8fa3050c29b86a10fa116ae11a85ab0ff92166267836d10b10e9e2cb83a70de540d632a86c4a0630d441a2873f0e36185a815c6b70205404618480a6a01b176c30b50058cd61cda7edc6550d813a4e1a78e929f8b014c7ddc2150101191e268864690270504228805510252c6e23a854d185d204e2ae87108c0f2c6c40986069f5714fc7d4c46702053e4601391b7060a012263bc2fb18ed3d8e27682bd0d813b6e1c084b89d5319fc9544e998ab21cb2701c45d1c0534d622d82a10d3922ee3868d3511753a4e1a88303060e05ac0dc4e8b83f63c2a72ac2f7064603f216dc62d05b534e63168d389c7b027404d8f7c804b05f40bf925902ce0ca40124e25813a026c7c24bff832a2ffc9354dcd885207d48b84d298c521c1c97e4c41a57a05da357c4e908c2040a062c0c50d5e005c15b82bd1caa040c230845f06f2005c6204c719bde37344684c4d93c62a0c2f78a8a970322cc11d81268ef7162c00083f115023894459428580020a1235eca1902de278a062c0c51d25063e17182ef1479031635e82b7057a03140c7890f0ef6003c46f846f13f5031615e82bb0f7a15e435e86af002e0adc0628c7113f62e04238846b141616cc1bc89fd0b363b141b684ab14052e0615e82b705761ef4062890f18e227ec26b82b113ee112c35e829511be313410f90e300a22e02638c2bd056e0aec3de80c5056227dc35e815306ae0d1c2378205189b237c4ff81530002276403b816f00ae399a619c15317a70d5c58fc34704091ef600e846f0045063e15e82b105761af43de815302a2063c11e8d06831f0af415d86bd06ae0d1c0a9820505621ef40c780010b162f4c1c9846f08ce0ecc03b83ed163e38e411e88b2963f054c004891b163e242a5e9c1530002162c2d9838d08e211a46f7807707da246c48588d1163f015c56747bd922231c4004846f11c1063e5e9816f001e00244ef846f11b9031615882bd017e0d1c0c78c5102a60d5c1a380c5040a27d212bca210d3e23820c7c15102a61abc0c786bd068e05bc62882b1018a289a0c7cc331d39031635781510d7a054c15882bd052a0d5c1a38b1f1b1232c4619818b031e34a474c825702a608140fa890b13b61ef457980c498673aa412c8e8a963f1d1435786bd02a60ac415e829506ae0d1c2ca8205163e278c50c891b062a084c0b781451d3a3aa412b87be963f1d1435e86af002e0ac415e834f0be617b448589db13de0c6423885a70c1a23744ef872509ae27cc1778b1e8d7b054c15d8357068e30cc35e8edb13451af672a8c3305761abc626857908c2118c2d986bc986730cc15d82bd120a0a5435a8f63189a11942308463089623644ce89ad09ae38f27b1c2bb0d6a0adc357801705620af405680bf0cfe3e4c081846908da0de42554c3385760af44828145056e265c1588999052a0d3c1a38e931c92268c7b186670d663e44237846708da23644d089ad04461d2c7c9867f134e13347cb899b04760c341718c329f2f0b5416b86ed01be1b1c72089a89f2726b44d185ed136d3e464828e49134605144cc838d133a135c00588d908e211ac4d689a106f21d2c3f9823b13360b5416b80df0d8e39044d4810101713d8e15d82bd120a3a4c72489a302a60d5c1a38edb840a1d044ca85f3136d3a4e6268e55857a0ac426f80be9c93119423088d91c8b002c4ce4e3d84463172714c00100951abe35786bb0002162c0a882b7057a0d3c1ab8c4d08ca118c22f80ad0caa38a271cca4708de23a2683cd07031206548064dcd801a245a5e0c3f30002073c02546af8d5e37345e086b90d7600042c58151056e0af41a78357015a12a432a83d308ce11b4714c5e303d6012a712ca1f140e08ec51a4e0783163a4a658c151196137fe75683971d5d37d60a98e249b73062c74f83971d4134267488d091d1d32c66588e8c8d5f1abc35d82b1057a36e26f7c009001e23926e6cbc10d5e1ae435d82b705620af405684a91c0e36e61c684c3017d32ee65d87f31963054c6584cf78fe63ab475783971d691fce3f98ccf873a0e7c81d4cbb82a23a347e9839d1fb132c674e818b1d6932164ca8157137131c64cc800f1429313600b8102986b250c4a98381129522f641688bc97eb4a9480d4bd3920a05bc4854bc1857a0aec35d8017004600745bcc46f02052cee0a98dfe963b04bc6e6873696071d2c11091de8d4b15642af8aa88c8f191c15186a495a3075c5e94a25818202ec190872693a7000401c83231b7125060a98206926b1ed4878914502be0914430490981a6040a47bc017071e12f45c648ef855e0cb414948c582a602ec46280c08ef7054c0a88007001600244fd89970b5a06f222bc4570a6601fc387922b0ef523066268160916b005c00080490232146a41dc15102a606f400b8001002a0ae406b81bb020608b43edc45f00951e66000858b080e0fb43cbc46500911e5623384690b5d037606e80a88aff05441e682ed0afe3a3c748839708f915fe0a9815105da064c7e4839f08fb295c2cc8a5485db26b44d8859713390b1611691c684b72a141c08a5681d3242409e40178002230429f854301d2005c0264127948217cc4ee40178b1600044608c350a86150429f8539002e15cc291858f0a960be416285c10d8e1bbc024832705aa037c08381271c8a) (q (ReplayFast.packedGroup 6 0x4ae5f58433025510e60348c788817187c2e4437b85560a4c1a2827286df09f46a1425f8c56189486a41c18572070211ec18b10c212c48789145047a05d2035c0c505121a32017c099013a00bc7c6806b04be472c44a84670836040c44a80d316d602a212fc25f013202740178f8d00d60d943aa425f86f60dbc04c809d005e3e347418f9b073a12a47d886250056097a1bdc09d013200bc7c6837b10320de21dfc44d07190dbe04c809d005e3e341b783bf18d10dbe04c809d00d605440178f8d06ca00140678379006e007a035c43f013202740178f8d1eba01ac1b78bfd23963ec4312825922aa3a0c06784391b4e008c00f8eeb0252060c03d815f135e016a1b7c099013a00bc7c68f5d130e20445e4806b1f3610fc60f8fb30c56102c24584a918d23ec41df864f1d06224c0ca836e881722541f9840b09663e9a5e4c099013a2f22408c393013202740178f8d0b2a030c06980cf07a23a0c2338ccb112a09644084c1f813202747ae802f1f1a02fc1488f6f03162bdc3da914502be2f261288259015a20462548fb080d7027404c8f5d130e3e6c21f802f1f1a0d942ca84ad17920e4c26e8387102245ac57b8f6f02a600142618733052232748da80b900d604f25e4c09d013200bc7c68379082a1eba5bfc0cf0171261e04c809d005e3e345bf8bc9097a0e341c983b107563a0c6348103112a151c4c380a89793479c5bfc099013a00bc7c6844d07260eac6348895075a040c2a383b101523a0c4c3c0c301a6332c08182510a8e02ba226c3792396117c634443f813202740178f8d087e3e6c2268379112a20661d58c688b931a5440c444d813202740178f8d087e3e6c226837b86ee0e341c7845f06f5113604c809d005e3e3421f8f9b2396367c639839307563a0c2e48fb10c4a11344c34b6b86ca00ec3aa4987815e02a412880c319963d744c391470025261e0c18193004a3dba2e4c09d013200bc7c6843f1f3631cc74191cb0726172405780a904a209c40618ccb1eb9172604c809d005e3e3421f8f9b23960eac6cf844d8a8e040a21fc099013a07ec775843f1f4e37cc226443f83da026404e81fb1dd610fc3158fb30e6611360fa8f6e887f45b404c809d005e3e341c9839d23963a0c21cc0cf003e0234634436b90c2202c2c0425fa2da3e9a017c09d0132097c7cd844d005e16f42dd8fb51f5e18bc6528601179e43fc69392290be6461c2e486dc805f027404c825f1f360e5c2268369005e108c1c28809102245148b5836b1ede10fc7ae83d380561d521b5c09d0132097c7cd802f08460e5c1c2880f06d611341b48e5f1f6618ac2c2402f86d6027404c825f1f3611341b483d316d62004403911f21e21ecc21c8eeb005e1d547ae843f1ede397c7d9873d8c5612c221fd0d9031608f221cc09d0132097c7cd900507a711341f9802b07d90dae04e809904be3e6c2268fb50c5e2f3c21184331a4e3bac1f9802f07d9097e04c809d089a0dac2ca825f084610e421f8eeb03f618047da873d1ede15b47d98cef09822cf431b83d3002e22dc35786888e7b027404c86011f6a11341b5859502a62cf439a8fb31f623f044278861220a1dcc19d824700c22dfc09484ad179118063178c9284bf026404e844d19f63ecc31588610ada3dbc8f3838d095a0e4c3008fb10e6a3ed4652867d04be441239ac5bd0c6a261a2b6c62b0e79113604c809d1f4e11347cd87350ada3ecc3158c0fa49e450a5e4c3d3071d1cd604c809d1f4e11347cd836b0b2a0fcc1fc87351f6633bc2608cfb18260f4c59284451c9a009c0a8815300963d747b781cf17911cd604e80990c56213c3b98cad0e6a3bac72681531ede1cf613e8cc28e6b10bc0fd8d69181e17ec0308735092d0f4e6d380bb01a60f4a395c2910e6637ec06045038e7a140c3958c908c030cec04e809916fe180413e8f6e889b027404c8397089a3ecc315916c889b199c1cb809d013247147d78d8b1b0e45ec1f983f923a21134317824d048a18947da8fb11c66073c0f383a91eb911361cb837310c2307c40584c708994746400880b239b10a41c251c5813202741fd91c50c563ecc2b6917b1f3515b6677856d19f529161d18a44a38b026404e917525ba3e6a6f5c2751bd53f0631586251f8146d6576828b065e02e2617cc2f072e4c02617d2851f3911361c3838506e215542268c2ea33302b405481b7233108f611e815ea35f033c8d15191831246428d6cc9d015a02a45d59198a347008c00e846f0791319663280aca3330c04139519184fa46225dccbb90c9d462690f815ea3030d441ab8272a2f710a4593517788564ac28bac3fb1a4d45be2178f30a2db10a458a516789820a4405f83630d19459609481069a9712f46a5516387e6359a8adc39722b5457e7f68259214d45763838d02a2b70e7c763515983f644128aac195185932de12c8cb6a29702747f251498c4a217a8a3c76b10c1338e27080a8984f0e7c0ca8ce3184d44fe0f681c8a00b10cc5934bc983162f240ae9145049612c270cc557200919ee11a82ad01f90f962e08616853319ec1f24283853205bc141413f8b3204fc70c488d911a475a893c2b90371445e2208447005e0fba88ac53705ea044a883c3170aba04ca877c00b0536135c06550eb868a0d4410450e986421c1261cc365187202ba86ec62d0c623e22850c0032389) (ReplayFast.packedGroup 6 0x252e11691c89293350c76748bb866601e2409c31b10251f462aa87d08a4718d433187130cba0adc38485b91262180c37888bb0dc60bfc29191ee91771c4c2dc86350de2198c384865d056e22ea498c7130b72178c331870905fe18d432e82b70d5a103449880fd0e721bc472182d30a76146a206c405081a040a4a2c95b127217c44a5493183c21c2247cca1f14361c562928e2c8bbb258c49c85f31295148e1a48e4689371c2431a87130cba16e41b4836706ca23e429185dd093616e437b851b0ae614ec2f186a1846218622eecae108ce435a24dc70911f2126c1928e468937148c31a87130cc6197438488f906ce0bfc2e0863b0d8e0b548ca83270936011420b80a923e61a44371449b8d42050405c809f0bba126c54d8acb14e61d1429ec55f0d7d126e72d895109362522291c6350e26198c32e82b70e120d9c17f863b1c2a1adc4a285df0462169c07e8523064e0c945e4917d098614f2350c97f131e25e44ba849b899e0db424d453d9306299c5538a8f149e2aac0a0855f1261148e331870905fe251411886350e26197415b80fd0616169c30685df0d6e38541b385b90b8218ec36386f70de22e0c2618dfd0e2a148c29e85dd0d42260c5338aa7151e29fc0a0855d12631d1c35f46a18bba13244aa893102821a824aace5b147e263c17380e31d311e3e0a384c90f1d251638985b90bc618d432e86b7083d24de2dc82c691f318d4389865d0cc60adc38482ff0b7221d42f188f91696000c1938333008a041247cc5b90e2618d437888bb85a62d2a43ac5b90e2618d411882df01fa1bdc37887390a2a1c542bc860d0d851c5681586188e1318d4389865d0b7238cc2f2846920e20da461f91fb066621d438a81030d5a1d02350c95112c225544a2894d0e8e14bc3848555089e1a8243acc3f1c6641c41b491fb066616e438985e5170618d432e846906ce47cc1b280030cc60adc2e0863b0d8e0bdc37680fd0c1e08d4115823715c237f403b86ad027a040c06f80f70a4647f443a895912a224dc4b0894508ea133c17988ba90eb21d452d8a8913aa26d447c84510533003414c51fd954e396c4aa51fb8b721c4c31a86f11c8614ec080851a987f18d4389865d1c6616e42f2846920e20d9c8f98469018202ec2768c3f23e2390a61fc32d187d47ce26f91f11c8619fc26151f18a76040a72ac00300f201d41148e5495c313a41e4449b8a5e126c5708708a0e338cc2dc87130bca11a431a865d23e214ec08184df0d5a164c0a99070a3e338cc2dc87130bca11a431a8db10d5a44928f7c0fd17920c9405e47d1889e1f42892c103002e164a74fc52f11751d965828ec503163a7a070c0e109b21d9288ace15224a1e02888d2cf18fd0d2e67784c105221ccc63d80c10b5a0cbc1a54287851a0a1c07e4fc1885e4b8c3984431881210c468bc89506f2118463443e9844e0ca41f4468f823247021a5c4c106961cfc3474cc98fca43cc5f54b73875e3f0259bc3851722202c888488183f62fac44091ce9667232442284b8907f0a8424c8b73107d21462b88d168f1f116c428460b830206ea1c8c60b0f1e0e42324c64910e92cbe59b8b2f0a5e14c45994b2f966e2cbc29b8cc8966f14b42998535166d3e661b3836900ce110a416c0651bf517764a28e5b14b502ae2ee8f99015515260a3882e815702ac1b281030a9215042ee80ae8caf08dc87e45418caa150425545dd86060adc32b86c50ae24bc42ee882d02ce09ca7e4c303222902ae7e480aaa3cb050435f4fc9800218647e48614a3c328444ff85f313b1452e642815713ae17cc4e14fc98bb63352747c1571759384611a81ba978f113c3a2855b0ca12eb65828d09073e0e647f74ba58432084c5e3460b89a6182a582ce8f1fce064c7e4485981d202ea42ac4cf09ae2c12416c2350c311b8e27682bd0d851afe229852d10b1194629684cf10aa20b420045d3a2963f42055c6bf015618dc30c835106ae194436285710ba61c92055c6bf0dc62eb4319836301560d3c1848e110d8902ae1b186e30e4215042a480aa8ba7174c2c946bf974a1afc328c651175b164c2e98614974b0d5c30c4ba39746149c2968bac97472e942928ba2a363055c8d845d78a8a175c3915115856e195c139493f863e1cda124c93f222908fe11f82490751477635783eca3b311a408143eb8b7a0faa8e9c81d10164a9a331c6350cc5474631684b09c8718d42dc8e42a1bf09c48c18ee721be19828e2c68b230f0c9c39f51558232029a5dcc61f17710a6610d8298825b134c0965147868e0d3c16b50d588c211bc03a5005897e040a5e1c58508662f0a7e0c38f071a35dc3d74e27819e1d0a21cc465087136967118c6701f9367e1008aec9abb395419781049a87027475a4cff9ce202747344ce788563572665c3cf012e327623585e69927009c9634c9199ce1cc263cc579088500de0d6803698e704a48be4c6d81fa0b7c6d245cb85c608ec2e58c1f8fce0b3a5ecc21905d60d0a444c53105e22222072c0e502251c1619187048a2700ac2894bc985ee2f625b5c6e7237d26be22f810284c719241318390930f13a43604893981a4bdc67f8b9509b614fc6bb810290331aac3198afb0a82197a408c3670b251d562728e26806f0d941e187f5004200dc774464f883a1fd22e4c42b070911361b48c6c887f18d435d84a124dd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40c4d7844b08c611941bc807308920f542a081590b06165435587250b82179c16280070bb224fc46388cb10521dfc44385dd102a279c7e288ea8bbb29b43ff89e08bb32af452e8a75153a1d2c3284583822620ec05d40ab822600042c191bf015601cc23280170206169e27680ba8b07044c8df80170d5e0e3a29ac0a1153902ae8df8171022602ac0c186a5028205447e480c50cce005c000858b0d8e112429a83ef088e1bac8ee857908ca16cc01090350b061d1418f893f119a230c3d2817916f617bc479458386f229d452e8a9d0ab70db42ef45358d4a05040898151237e05c47e4858f0d22199c000858b0d8e0f7c37c832105aa037c0838979142227d455e829f06361d2c09787a517b201144eb40ab88c602ac2d38263871e111a089c151237e05c47e480c50b1e1a4433380010b161b1c08986f905fa0c8416a80df0a6a01e413191e102821a944bc8a8b13ea0c6c02c812f0f4a156c4db829f085a07c44eb914b1aa22f622adc3210ab514d60a9800115fa01d4103426392f626442f989688227163c348828f022505e64ec89950b06088410c89ef03e226e2089c1710dd605448df8fc9018a163c348866702a61b1c089826302821a940bc85350e8a0c7c49f88cd11861e940998051040e17748f0830901fa083c2c185f3145e43e44d1458393ba43e44ca4535948228444b189b706220b8c184829f0a6a07c45f9856793ae15960e289f48a6b2a2c0a08153157a2c0c3ce813300a2016410389f482f3098c0b891bf018a163c34886c702f2258c184853501f905e6352858f0d22199c18f893f119a1e94099805102f21774184855b8cf610b2131c151237e05c47e480c50b1e1a4433380010d8e25c44c08991125e25ec4b583130aae0c2439b80fd1186098c4b285358cf6089c2164263841e1d1418990f9028e17b446b82371311044e8df80bb02e21bac0a88fc90cce0004363810f0286098c2ad87450aca155c089856712e20c4c39b88c30a6a02ba2b3c66702a61b1c18f893f01c6233451787a50be604cc4ee8051040d14d627680c50caa40d405185d90b4e25ac4b28989044243e2089c6c70cce15942ab826323ce00044bc897105ce0c4c39b88c7231a369c08985350a6225dc8dd897c8ab705c43758aa9132229042ac831105ce038c2ad85670e59156e3758a4101c60c4436382e715521564097879f0fce0b3c3d088450cce12be04e84b684c7098c554899114822a2c52e85590622038c1c084c9025e12e442287a084c7156c2b28263145612bc4b94565930228cc257c0e312f1098e00084c904c625c44bd831307022ccc39b4263899225e449f80e3119228bc4228eda82e346fc2c786910cce005c2c586c70de21bbc19080bb09da05c44d782630ac20b742ad8565095e2964552898d150e13241c08b33127d159649789530ab630d44a1893f09922cca2b0c0fb2261156e2b0855a895f098c00b858b0b1e1bbc8df80bb09da05c44d786670d8e14dc16e84af0ab715942ab855b13aa2932257d1bf0b16163c37886ef0d220c8406280bb09da05c400b89af05ba14dc17a814304c61d1433386c706ee25e418f893f118e233491587a5037e1c3c099863b0d8a037c16a8e4706a201442e0815302a235242578f210b6617cc02981b9002a23a21bbc98112f6152c4b94263802e162c2c786ef237e1a4406286f1064202ec2768171135e479c3338aa913222b24545855902821d1c2c182d51c8e0d4417082f705f6275c50889630a6e152c52e8467071626dc14f815712fe098c54e837709563704570497f8b82171455e85a7263d152e2648381089e152a2c1c747002e26bc54580fb05ba040c4b18a5d089614dc26483810a972d543fc41718b1e1a448df80c50b161bc419086ef0cce1b1c2a5817106a20b5406f80fb131e25fc4bc89d712c6160c564498f92ee29d44bcc6a5063e2c720b8c58b237e03142c786f10dde1a44190854b0bd202ec276801702a605c45e4820512f210b408186af182611941bc898f0d5624da4c7c37902a605440dd8021147e263c2f789b514e9263e4c789e0947f054c0a889ad14aa273c7478a0a885b313421685f30be22af24eaca7d12f62a2c2648b18936b2f044eb498f978226e24c1c151198d25fe4b3898d0b0624ba4bcc0170002162c16f8cf912b70fb428d4937895602ba2a5ce4701f62d2c2a548898a6614d44af471da2a24362384c8f30b2e23d2331c74b0e922ae214cc8950bbe1c7429a845306da271c14c88ea8bbf05440a98bad0bbe06540c4901c8bbf054c0a889511d89126e4ce89a1134a25944d389b11266264c22985590e92222205ec6350e2616e432e849b017a177c231859302a6005c87381028bbf02f43318709046218d4389865d056e126c17f80fd12b62f241928979126e0c9c2dc89550bbe170431d8593007e17740a18e5b153229645438a71178e2b224bcc7090c6a1c4c32e80bd0462169c3fe49758b2626844d189a5133a2f1c4db495b8b721c4c31a86f10e72256435b860d2249256630c85790d85255619883230de124de3318709017a177c49b80010092027c05c49519b72342249bc6350936466a498cc110a351b8e1928101027902f638986350cba02f435b8713126d180e0a0814715b1148e1908292817b1c4c33186350cba24c437186030a4637f43a0832d0179) (ReplayFast.packedGroup 6 0x1d1c5068a0312d627ec32191e4831f063c19e85c30e1e22f41ff433d8e8e262455c8a55152a050432286be8533163c32e80c101760abc0a98151071646048ce8da7128e250c893829909350cde2c7865d0002054419b838b233a013219bc669066e050419e898b12fa25ac2bd8643113919ee26584c7152d19be2ac855512f50cde3a386690ade214c4178767237222fc19b898b0af625aa19bc12f066e0c4442d870c8cd314bc2998a628807005c00084030a36028408244038af2005c2c780010b16028c32f84ab0806345c1f645dd8156054c33380c111de02ea2ecc58b08be118c2f145a78452080a2b2c399133914c60a98001040a081c11480748a57054c0a88df685cf005c1734169802e05a4173c531020505a605580c101760abc6d38981065a054c14986670d022a8c29589e90636112c3a48141000205440b480fd03720b844d382a705ce1fdc8ed877f114e159c2d38aa10aca1bcc2ec90d51499169e87e87fd11da29340068fc48acf16d423685b082d327a40b48567134e169c2ec86130b6117660fd856b82a605442b58193032a3bca2d3c001011e01ca2b5c15302a23bf40c48f0c8acf054c0008151046608b40de8795009505a61a889e9182609d44c08153000205442b381830cf608cc0de88ed00e616bc02983931cce05a4736456793d2304c4c08153000205444d385650c261844334846308d2293453e807906f2254402c8e728acb269c5518153154216c42cc853583ea3a9a295c44b04ea054c00081ed040e0fa410282290456014486a8075134e083c4768aa1149a108c153856b09aa003466c813e848307ec120438b8b1e054418091a504e50b9e0a98213040a27a20bcc00105ee027c3d640ab815614d208bc9f50cd627c2089ca410cd628ea055c2e7022e044c35280ab0b1e054c2c58151118a030405d82af02e20a4c378830b068a0d24295871303d615942b3838b1f9205e44fc438b8ace09440bc89dd024e17bc5178cf9147105e63a28141059204bc3d1879d0efe169c0bc89b9238e0e2c00a800713be237410d845b0105169e0e285f30bde270c67c89ce8acf159c52045658b4e176433585651481176651d81c513e114ae0a980ab018202ec157829306920c2c0b888c505ce045c08986a5028205447b1837b0bba369c0dc85d90e8a19ac51d89f113620b2429545d9828229044fa8ac5136e0b243a4852b8426329c87c42e7822e02ac0a9853505ce12d446280c101760abc0b88293068a0d242958da70bb11776508866b141917660a9900b02a23f5c0dc8eb30bb206244db45d98cd607d44f845a793ae19ac4e8452b8b16163c37884b502a605447b1871320ce07ac7eb900b03ae14aa2c1c66b0cde289a2a4cac50cea288a173c535022e02ac2c781530b16054446280c101760abc0b882930de20d141a482e71fa615244fa866b13e23d8c389905103d6075c4dc454982a607d48034535955202ac2c7858b118a030405d89e9055e05c43788a33038a27240f885ef154114c606980ba8483054c0fa8f02822f0304055811702a6404c08986c7118a02ec1578171048203b4341424182a602ec1578293061605c435280011f0e25e4097810514821e7c04f87e714220b8c16741178156045c08980ab0d8e000404c809d1f6625e40828a410176090404f8a1085cf0e3c27582e68a47028408342e7802e304c0814113822625f44c889810aae02ac2c781530b161b1c46280c1017625a415784e7063a05c43788fdb131619ac2658e191192211425b809d03ea404a089c0ab0b1e162c1738113022e1be2173c0ab0b1e162c08b86f082e3054c291411782a62892089c9811322000436386eb12e20c4c089898b0cd6386446388c9231a46e4323896b0176027c49782e70a622e82089c99100021bac4b889810156054c0a880c5022619d44b68293118a02ec1a2834912d23d8c38981eb038a259a089c6c7132226042ab80010dd625c41898737119a131c3a280ab118a02ec4b484ed0a9217cc4bd40ab8b1e000436386670d2246fc0b88113015626044c885570e8a045c4be84c70a6a1bac4b883130e6e23342d38549802e26bc081897708961194296854911ad14d626389910aae163c2c586c70df2261417e832105aa149423a80df0a1e30ac4254117815626444c08557022605c48df858f0d22199c000858b022e1be417e832105aa041c05080ba822f13943a281511f9225ac00b80010d8e1bac4d78971020625dc18982e308c6119439b898911ae231c4678223028e46348ed8117054224bc05089008157044c0b891bf0cce005c36380ab017613b42ec85830a6a1abc081846306c6177454e851b01be25e22eec0bb09da031481a85b31b4e089c8e345358cce163c34891bf02e202ac19480bb09da17642c180010b161b1c37c82fd05aa037c08389790a69176600b844b0205160e2c78691237e03140558329028205c4333858b0d8e160c37c82fd05aa2fcc06f897915522adc55e84c70a4a1d2c58d4583a37e02ac05d84ed0d4a050408981710cce005c36386eb135e040c23183630a36037c4bc898f1552290455e852d098e0c443a5876886c7054c21d82068157044c8df8171002e054c0558717017613b41b186af0206118c2d980cf1d2502ae05591bf02e2044c3528141018a199c00b80010b161b1c357838f0b4e)) (q (ReplayFast.packedGroup 6 0x12ac63240e786ee15e42c781510d1a039c7e482830a5e11bc23583790a8202ba297c0e70506163c0a883770d1a3f2427d855b060e14ba2adc001008d14be29780ae8507162c00080e70dce302c2c7815106ee1a347e486e9018a13ec05583331826054c363830901fa083c1418207116e112406f877b0ac61d2c2ad822f0a5e063c45980450b96190c0a381791c8217c44f484c713cd190e470823b11c5172e50288df13fa280c26381471c81156e1bb84fb01ce163c3468283015622dc1998153040e031418480fd0ab608cc347418f91d2051c0c7456388922a0c5108a39141608ec459455b818a0ccc18480fd012a08e2141c3770156039c37386e909f604d4141452f818a15e400b8655206a15043928d77077a104c23942838b1e1a340628333061203f40478051041e05447e486671826112c00b8001017e0284067852f1056011411681e100ee1c94230863b0d56172c321855b028e01fc3bc877f0fc2158c3a5833913de0a0c510455b912a239c472855b11d5190e44a8a65149a156c5464563912a23e42b1871514d2156c52845639462158c50145cb91b226b44d3899d134226944d481470e96153435f452f811e083c000858f02a21a347e48c130af2112c025845f08ce107c20a8077232e089c31d86ab147e1d2c29788d9134e26944d481470e2914be3a5815302a214bc2ef8bad0b3630bc2e585dd8732062481245cb81363b3a297c8e5142a270451589fb028e46c2073c58f06ee1a3406280ab0666162c07382e70a5e172c89886f68b97005c000858b0b9611ac232895a8b970004025856f802e101c28d452f81560b9c45b83330b1e00042c5882b060a03f41178e4700ee10ec37b804511690b9e2c7858b01f20b9a17ad0ad07323b62073c58f06ee1a3406284fb0cce02ac199857900021b1c07381830ade172c415804908de11942d989450d8a050c31d82f5154a2aec5388a8714b21d2c444852e8b971b1c055837709f6163c34680e70ade306217ac53705ea33722b7c183018a15e4000845f08ce11ac2d986c50c76011c1998001105601dc4a288b701be09243ab452f8aaa152a073c00101ce11bc233804881cf0004073851f88be1e5a073c58f06ee1a3406284fb0cce039c23580bf0a3e26b44d389a113462674499874b0aaa22240a1854a8a3f054c0a88233002a06e2073c0ab0666147c0008077116e037c05583330a3e02fc06780e68a53020c111821513dd147e0a98205040e20ac64940e78b1e0ddc34680c509f602ac199857900021b1c03b88b70a3e03f4073822d0d1d039e06285b3126626cc36282f501cd147e062835105c2471c2d9893313661b14073c63b01cd13ee00080ab08e2118c1998377080601dc45b84f700d603f408d8469009101ae2c7806a89ef00042348cd48937054c0a8859d175a075c76c440382a608ac10243779bfa02aa19bc2ab01590a660a9815105310b9e07b86f685330ae40dfc01f037905e650b8a6d145a05e44fe418f94322a0c51789ff02f31d2c18685ca82d304d405540e7837e14dc0734057844e081202ac05512d2015c46b405580b2015446e410f8702228a072c00100e6119403c40ab8bba0b9c609844b02d202ac2c781530b161b1c06080bb065a0abc1498681021e0a6437b818f02f21d1c07289851562281c0a08559099615ec1518645114a221441789570a5e028454840e58896054c000854d0a520cdc07284cb098e0cf41bb90d508de1e4410388f50f3a2dec4f840e5828214a42a687470ade214c58d879b23720ddc2bd8a03014224f417a80e486ef14a454b8a0d05de0284072895c866f262c4b584cb05de15ec322889c8533162c0008c0b065a1b1c37483370532119422480731056012a14cc337000214c414c847105bb07c402542998cde00042c58c0b08960a6426589f1150a17c455c42998cc600040868299000201e416e897b131217c44b442dd82820b745178a5f01e20c44293876885bb050416e89dd13c203c43e143378b160004605844b08be119c234846b0f2a14c419b833d8996132452b43378cc6000403c866f021a0cf4558898b066e2a1219ec00100f219bc0868299067a25cc4bd898911ae25a42cb838100ae3cca19ec337145e23a44f18a83148e03c402985971dd90cde16e89dd11ba03c402a8c8c85bb050418d80590e22323427d84f71e710a665408aad0be227aa0c7c5790896163c2c586f7156a2b040bc87490996197c0c7845f08d214c43ab418f931a050400b8a710a4e2c6c54c84ab1a2e14c4543878913e5043e05580c102a60cb405d82af05261a042ee82e702d2005c00086c70dce1bb42018299031e043c08287990a350a6633d857908960b7422f846908d614c433786630eae0a644be88d70a5e051c1bb429982820cf414c8a95066e2a0a19eca4b13be291c472852f10250a660a0829913ce278c19bc52f0a950a660a0831b0be229e4474852f00a61c420c7c67b018202ec157844b031e263454c895f158229c40a085590a5a0e2c3a48853141e46e4323418f8cf6030405d82af0cd2063c2ac866f131624bc4bb846308c20e2c4c4897312d6170c2cb840e831f19a43a380c101760abc609844b002e00042c5833701be146c1ea83ed06c6118c23084650b5e0a640c7897714de27845368a2d13fa050418d82a3042e147a0c7c669031e) (q (ReplayFast.packedGroup 6 0x2ac0a98333017e0a4c333868122aa19a42bf80170206066425084ee833302ac23e80bf02a601ac19982930d021b1c047866722aa19a42bf82070c76005c081858f09c602f432e93170dd206622bfc017020613140008151230209cc8ce86190c2e0b84818830118ca16542e084e319a6001c335891f124e246c47e89170afe24a2335c0c701c21e1c560895d245614dc3874669a2aa01ac690808f002e162c0a8866904e64674180830318ca31a42f284211b9d19a6055847d017e054c035833305261a04047858f0cd219745b586e9117119a600b85c58942040a23ec08f002e040c055854108fa46fc276854989ca02a223ec0ab011e005c081806b067b0524141c0d3017d05260a9903280d701ac047801701b2040a035c0c5011e005c081833d09de31a403540e798e22364722890480d7005c055834f05064cb41a3806b0b1e162c073851b157d039e05580bf055603140738149011e0cf415685b500460e3c1ab8c110a9218642e28c7108fa32c4324c09d1d9d0cf605f82ab0c910a0e19e82830c93023c00b81030c8f138c05646458a4a117471645cb921e247447e864912510a0e062808f01560d5c141813500d616d41c7861906ae0d1c0a98203088e1d0421645c58b6a008c0a88905132e267417688d9001636220a4c58f029115fe3a487d081cf0d3c1a380ab002e15fc39280e700d61d022bfc08f002e10fc081447d8b62054c2bf8db908f915be49289070b8a24a22a4c06718290a0e15680be8203075c1fd8d3281cf0d3c1a3858f0b161bc4377810105a9023e04780e70156118c238828305bb11a400082dc880b054472b433d855602fa141c58f0b161bc4192828281cf023c055833d01cd0a0e2c781530002162c37886ef02021b8c996807706a20812073c0ab011e039c06285790b1e162c0a885490b9610142b786450bca3f2438986c105061a42322c58f0b16178437886ef064a040472345cb8a92117c0478001080e15bc0238583105610b22c1c151068a35b22b7c45f011e02ac00b858f0002162c2a0856f00ee04f41928d3e8adf02ac0478541002e163c0a9858b065e08141a8932d1a7d1526055808f01ce03142bc858f0a921a4436186c10ab600040a8804b00920c142a081eb069208b4112813d0b66118403b4549811e02ac00b858f0002162c1958e290a9201241828541232a04f437c843b0a35156e2c58e0e8a9302ac047832b1c5220ac0008077027a01242a0c58f0b1603e407b86f886ef081c216427b82a61502073c08f0156163c34480e706ee054c000858b0d8e09ec216832f040a081c1a8854908ce0fb404780170b1e162c61482d51a7d1526055808f0b1e1a240738377067a1b1c13d842d065e054c1028351040e162c2398c2905aa15bc37c427b8b1e1a241bb833d1826054c22f846104f61506038820684f716bc1bc813f0b1e1a240a9827b2072407c81383970a6b297452a84fb8bde277a13dc379027e163c344815104f613ec7f48ff1072e07d44ef427b8b5e04fc2c7868920e607d44fa89e913e227bc4ed89df0aae0a7413d889b0de513ee2d7800102a2062c17682b91fc6182a1bbc15306561c9a09fc13f0a922a8a073c08f0156039c19ec465085a08860a9832f25a1039e2c7808f0d1202ac0738117017d04fe2c18aa90cda287208bc32b1675015e0a9832f00ad039e04780e708c23e4c04787bd01ce118408b85b10b1e1a240a9815104422af455088f3124a19ac10f8009027e3a6c0c58eaa8443023c3de80e708c2045c1c985b10b1e1a241108599067a04fc49685ed123504fe004813e867b23ec2f68e38822f2b1455c85ed1509039e3de808f01ce045c0dfc1851572166c52b41858b32167452a4117811e1ef40738c710b62163c3448edd022e247c496866b124d045e0a88e9702a63a9c0c2858f011e1a2476e8df5089602ac09f8aa311ea288c1958293067a30cc0f98116827f3b74047813f11f619ac476413f82a63a9c76e8df5089602ac09f8a1d06560a4c6198adf03e627a209fcc131d9212d476740e78b62163c34489b7136223644d3890505da2674335800b1db9023e60980ab00020ccc1bb866709f6039c340808f116e02c403581bf0b621ef409f8423011201dc415804b08ce101c29789b1120a0bb4070c2a901c114be0a9815118e214bc2148ea11d92062c748452f82a605447668e071d4506fe0a9815107d206fc2378233231d06fe0a9800102a201dc23085af037d04fe09f8051089600042d887bd011214bc03b8535136223644d68e4904462b7a297c0710a5d14d6028844b02a6000403b84611bde0cf447288dd0e1214d219ec2a5043e020456f877d15462bcc19e80ca827f054c0a8891f124e249448d84cb08c2119403885af003e234448581bd0446241463882a703ea04fa24dc00f093514be542891b1506268c153859901c1023e08c808e833300040cc42838162029a047c08f06ee039c27d80ab066600043638047009220ac22f9141051222dc05880df128a0a0c31d824922aa02a432d8756850705448ce9154811f0ddc0738681011e1b9c27d852f08d611bc1bc82828a5f162c23585e31b9d023e27d846b0b1e00042c5808f0bc61d6437b42838af2005c2c7865f126d023e1bb80e708de11ac1bc80ab066615e400b800102a21ba408588b7016201ac04780fd0e2e) (ReplayFast.packedGroup 6 0xf960a88e971db232ac08c8e848613054c0a881bd120a26644d882ed05520a847534185830a00ca15fc49119c9063e04e8f0a830b12fc3a04143800207c42ed804a80ef007c0c78c71037e37d412b406b8b5e0a6202bc0e102320f940878033002e163c000858b05c202b4486805706661be45d38185080e1c4c2c1804a80af00cc1f280e1061202b426d810f002e015c392835f0955015e01983e501c202b4486810f027a01ac26d82e1003e023c0a9800102a218ec38986550986199c0a181bd00ae123c03b4143815a007c15f85b507fe31c465881431222244c11d890e828721f452b84d702850ffe4828d4f13610f96070810f0066163c2c582e7015a0f9432f82e104b7096c37842e1864a0b821f2c033002e136c08182e70b1e162c0c286ef0dee0ccc170418589b60f92070c0a70002011c024801701c217840c2924881c300cc0a886c707fe037c07b875f0152136c20f8cd1230218ec6fe80e10d4a199c6a743ff8066163c2c588db0de21bdc45b83ff10c602a21ffc151082e117c2bf8cd087cb2e9c56e84aa876f118c23483ec867b054c0a880c509be33f436242a38066005c2c58713017a38cc2f284db23b10a8613e8762831f054c00f81510b5e06f44cc899d120a236417689ad23ae222c40290ee82f308fc962410f821e00cc059858b0002005c0e384dd0206119c1f6858f0092012c18281790a824cb40568ba70df105e60008033002e1374081846700960cf40f0846d0b16178c2e08049060a0a8408780b30896071c04786c706661ba437380fd057e05e409e805700ed05e619980b30d7e162c00083ed02a6037c09a85d50e8213043bd8563042e05e40c783d70545085e10b822311b90a8e0bc818f0a4e153c15183fe867b0004019801709ba040c233804b00920c140e381510b0607ac2bf811902790a8e2888847104d0a862c58001002e00cc0e384dd0206119c1f6846d02a2012402583050542160c0f5857f027a31442a042a1818a00cc00b858f0b16156c5a58ea9064a04dc69f425b8666314207bc1511f920314019875f01ee3aa2087c033002e1374081846708da071c000858b02a2043c12d855b0bce46048ce8347027a02ac03b425b821e00cc00b84dd0206119c0e3800102a2012c2c18cd10afe04f20c2c65b0151043e019801709ba040c233800121c103de0a886591f920b9c05440e19252092447e40ab82a60cbc102408f816e00ca035c43d071900ce055806b011e005c081833d01ee163c0a88033071e479c5a883b709d613a4074868918fa019c28d86bf01c21d24632810f0c7619ec48f891d11a22484322892481c3163c055806b011e005c081833d00660e3c274868909d62d440878926806702ac035808f002e040c19e866701ee13142c78669066622dc340868d016200cc08784e30942096c37380e10546295a070c15302a203842ca852b037a0a840c282ec854300042c584030c2a186411b85db222e01da12dc0f7015619a4199858f0d8e01ac047801702060cf4340868d01620b84019810f0942138c45b8667098a054c2c581510dee146c1ea825b055203840648595100a14ac0de88a5054229644ce857b030a27ec8c08618854316540a885970b3a26b44d986190af646044cb425b80a22a8c52b8a3b15820ba415080c90f0a1e2c418877f04b609ec03389f111ea116c0058fba84b7295c542825b089e155421b42a182a6054415082a5141a26c4052918108b206ec00385950b5e0f9433542e185aa0bec17b80a6854705440a187ef014d050e18480a501fa283410780871a6a23d2087c0ab0b1e01ac047801702060cf4340868d0162199c262815118ca18ec32e86e717e22ac454b85251546153423a810e806702ac07b858f00d6023c00b8103067a1a0434680b10cce13140a8891f0066138c632891d0c76197437389210a9a11d4292810f896e126441c884280670ccc05889270e92247c45b801702061314277891718d212840a18459003e14ac01981b5021e2c942d780fd0546246c818890f0aaa0e2c494854b0a6e23f20a1c917124e054c0a880230b6a24142ce8cbb0bbe2eb42b7890f04e6260c052919d23020b8418182050c32050a2b7c1511b1209641cc90ae821f245c003801f0a56019c2ca891b089e043a22cc15302a2471c0de82350b5d050e493890b122e23f44828925122615bc0a18459061e223a340c4ed0d0202fa334c0ab00d6023c00b8103067a163c0a88691237e02c427283b98d5a31920ccca1913b617cc51340f7815604d41dc80f7008a359c0cc808f08890ee6047801702061b0427183b9015112e609a84468773023c0b4c017121103de0558135011e066422380f7011e005c081838f16a213ac05440f7811e005c48480ab0a820ccc03580f701f2066406f808f002e040c26281530d8e1b0427181690cd202fc1bf8c3b07720a4c333827b088a0f5436181c5146628c425c8a348d8727a44f589e70973153429284b90a22212442146bf828e1afa360c0ab03320e3c09a86688d7f05144684669811e111a0ccc0ab026a06622bfc001045e089403b447d8b1e162c0f8823105be1bc20ccc08f002e040c06980ab08fa0ccc047806b02a61b1c05f82930cce1a048aa86690afe19ec2ca81988d4b2b04124895c8cf7023c00b81030c2a19be25080bc83331b1c047806b08fa)))) (q (q (ReplayFast.packedGroup 6 0x3a9c087cdd904964b1203fc0170066040c22581c700ae0004039858b0dce1d046288bdf0cce050c22481fb06fe27bc46e89df13e2003415384d5074d014e047830703e2054446c8053044a043c0f54053935a1174111805712ca2654029807f0ef21e740ac86e90dce266c4d4855301e2442a106c1530419043e04781f1135a236402b89650066005c0a980010b820784389810f132a20ac103834700a201d4362869f038e0bb2087c9ad11b2005c029869f0be2268c0e38021067a0bb2047c057002e054c00081510d8e040c087846919aa118c236804900ea0c140f585c10c1a081c163808f068e0a641708b0d05ce180c4d989a1136226744d182dd0e8e13547cb42e782a6000403a820702a201542b580651cca062c73342dd92ca23644ca89b31342266c10a805305d2115a047c10f0002005c081846900920c14231815119aa07ac306846d071a00cc5a5808f0e72130a047c00119aa054c0a881bb161a015c03a82070b160fb42c786ef08fa2e9c16e80550ad6023c04c8e6885bb05440008049060a07ac2e080570b22163c2c5860312e90b1e00b810302a200042348cd503d618342c5846307da00cc2c780c512b21b1433f80bd10ea2e9c377410f802e040c02b803302a60004163858305ba043c22f80750baa0b9c628842c85cf117c0a981510f2a0614116829903750b761638583002e040c2258057006600040a886c700920c140f5820f06ae08b411282e118a20e2c16e42e18b1e162c37785610de10b76170800100e6163c2d8865f05ce0bd417782dd14de27f42cc830885df198c4c48ab911e6282c55d814106360a9c03f82ef18490b762c7865f05ba283c50685c30b323d2216ec3090b3223d416e8ac08613054478e8efd04b23d2a17ac9d913de27cc46e82dd13c10b9e00b805503f6071c4ec89ef13e627844f889df037e14cc2e1850085c3259446c8995136626844d6899700a60b7617785c308ad0b1e2c582c6850b036c019410f80661374087425b8976040a0c2c0210b6200040398055028626544d685f11345050e0df8064821f005c7d440e1820624342708c64812b25bc471805313b9023e0a981511dc6398c0c48ee080ab01540fd89e2811700040398151004216cc3628159037e01940fd89d913be23740068d8880cb15ac739405781c201940458057002e0004087810308d611c4047804d01f20252047c0e100ae005c087810308e201940478095905a22dc216408f80ae00fc0708033002e043c081846f071a0254045808f0b1e130c09b81430dce0c1c34580c501f9050e019810f00ae005c08180b308e211ac2c585e31b9e029a087c08b0066136c270810f01f202a2088cb2f0b96031c3c3918d105204444a189470802253a087c03309ba138426f857901c2019404586e300ae005c2c780010b1604f445b834706921bc428d809707da14ac80685ae81c3015c59280170066015c03284650206022c28b80e08117015c01980170116119408184db09c202a400b803300ae019404584650206162c0208bd501c312f463c408b8116015c00b858f0002162c08782e70dee0384081846b08e2178c3ac40e18116043c01982e701c1043e08786e91172022a087c58b002e163c37c810f0206015c0328325028611c4216414382a6169a087c08b0a8200cc070c0b309b602a2045c0650b1e162c09e88b7064a1be2032c033011e015c0338065021e022c27084dd0e86021c0a186e90dce0ccc26e84e109be136c262801702a6054405480ad0246010401f83ff01fa06f414a8269097e4bc42e08185050a032412d878714ae2a5c0708a6e84b71d240a280c90f0e201441482dd001e167412d8df5142d0b7650a8a2b13822e9418682e50685096e200800f0b3a37d450d4185936226744d18905134226a45d184530a9e03fa0a1c033021e138426d805700ce005c2c780010b1602a417382e10082256c37b40db89c2136c056408b8066043c26e84e109be136c00b814315de022c2d7852b0566036a045c0570286022c019810f09c2005c577857909b6054430c8617036e02f4632414380ae019c0328033021e13742bc84e109be136c21682370c320ffc056410f80ae005c044810281ef16bc0df82f50bbd015e01980b300ad0386414840080fb237c34f8a0a80af00cc2c7858b02a2038402b80a500fa03dc7e488db04b501f60878153003e054402b83ff037a039c070830104a2023c2c7800100fa0d1c1a4833304e61a2c05e858300964c7c0a1899905da37d20a1ccb1037e0f9203ec10f02a6007c0a8805707fe06f407380e104a2023c00b858f0b1606142a0868b11b604f4378805105ba040c262807d196210dc0a1861480fb039c482899d11b2031c22d8ae900f90b768e58153003e05440de80e7082e0b7421b899d10aa0c2221bc153003e05440de80e700ee06fc2e083e4830b043c8e58153003e054402b83ff037a039c01980170002162c0c28103086e126426b846908c6123c1f6852f148d135e00b8103082e06fc3244499898237f2247c0170206043c0a9801f02a206f4073808f0002162c234846307da0e344a88ea70a5e100c35e4437a396005c081841702a605440de808f0002162c4ce89a510aa0c24234846307da26841c689a306da3b042148ebe882f054c0a881bd19623ad44ce82ed25f237fa1ffcf712105) (q (ReplayFast.packedGroup 6 0x37c000805700f2014c4c182df046608dc07881d103e201f412c8a0b0be227fa03ec15302a201f20f8c15305b907464dc896913c6276c4ec899513de050418b855d052e0bac581879d026103c60a88ef5048232144ec40db802a3484000805700f200cc00b805501b60254106838c81b7015c00a800101b60b0472c40db802a07ec06d40e380a626e41078219043a0b7c4ca89ef079e06dc87e40db80ae278c02a8d210066005c219842f041a0e3484e80598c4a441200ac00100ae01e4019801702a2005402c805508e20f3c11b820d0206186426d84df09c246642da405981b6000402b807900a6005c0a880591dea090477289b912d2277407881d713d624c478f405981b6000402b807900a6016407189b912d2278c4ed855d062e0504172815302a20b247718ee11a9a04c413b81d12581038e0a982c903ea3b8a02cc9dd03ea054c5b3401581b6005421680590002015c03c80530b16054477a82411dca07c44dc896901e2075c4f58f1f0dce179202cc0db002a016402b805303e2038c4e181c513c5038e33180e313122ae44e78a2113de05042ae8317053a0b941088c2081c717c44dc896913e2276c172821d0282157418b829d04760d0c59c89d90f4a242c098809f01c624e20f8ca3913ba17c4517405980660314754842c802b036c02b8033002e01541068257002a031426f8ea90d8a0cd42d9823301f9005602b803300a6036c00b8055041a095c02c85af02a6054400a81bc80b316bc0f8808f043e016414cc4050171095e00b803301b6015c02a820d000201e4029858f0b1605441a28351069e095c18183010dee1bc462885af0c16306423591f109c2305212bc34f06a2005c01980db00ae015410681f100a6016412b84df067a1b142d98015802a02e212bc34f06a205442d7860b011e087e0fd815113ba321411d8fd881b700040298033043e036c216832705aa0bec02640db8002013400b800105f60b541a3804b130611c406d8102843f015c0198017042e0544235846708d210b41938c5105aa1e540c28351069e182a10bc10300ef138405c405993b227fc02c896a80a700cc00b805300ee083626e8b7883e325b450c805913b5037626f8102812b22cc12089e280ef014c03b80330126005c081803f09b6037203bc05300ee2504044803f0066163c2c5815110560d1c2c183230662255438986f9233a218c057407780a6010c1bc822f039e054c0a881f1079e025c03b80950b6611941c681fb13be27bc4ca8bad0b36177c2ee829883e3014c01f80570066005c0728103037f136c671407780860de401f822f02a605441e7809708ca1e641c6807713be278c5678095132a16cc032819312a102560a98151037a0b1406285ae80ef0e340a9815b00ee02541cc818783ea3c1204ac15303ea3c1a03bca550be2291a029c0570066014c2bc84df09c2137400f8077012a16d416282ad0171056e0a981f51ccd025600081ed00e6054c0a881bd0d42023c0fd820c80ff07cc73940778066014c26e84e1003e15e426f84db098a054c0a88077045a06f4162919f0b5e0d1c0f88617080627cc2e088dd13be279c48589d900160e4203bc58f02a616d403f82251056081c30c858306520cc402885c10d1601da047c1bf05d901fe07388dd13be27c44858995043e116c1538c5c80a7015c0a9800102a2025402981ed03f601cc03ec1f51de5014e04a8033011e07c4029801700fe071c2d78151060e16cc11681eb0e2618140628ea9058a001c2e0810308be112c7e4818308461654256858f02a6162c0c38705040e0d8c37c8051171a13c403e8257042e05cc7e5815b1f8d085e0a88feb02b63f4a04ac033011e07c4029801700fe071c2d78151060e16cc11681eb0e2618140628ea916960c2c162801f000e1704000810308be01242258fc90d26060c2ca86fb039e015c0a982c7012a0bbc0c38705040e014403e825704a608ec12a8643165228e20c3c9ef11ba278410b81870f2614a2177c153000207b40fd807305bb07d478742c7802e00cc081845f038e015c2c780010b160b1c5ef86f9064601cc22480a106fe09044b489ef11ba27d44ef89e113ce157c3a584cf0c0d0b1e00b80330206108c02b84ad02a613c4375833503da081c1b18b8d058e05cc0ed904a858f054c804815d18620f720adc23b22e1025631282590c9a056a03fc08f03e2015c0a9800100ea081c2168053011e07c40198017020601fc23985af0bc2160c628407f8002005c2c58033011e1b9c5ef81030dd2015c0a98075040e0154029830703e20f142338095068e2cb403f409580660b142d88ea918a2156c2c1407f87660f141c9859502a605441ab80c503d6159c2e0919f0ac61a7c163405380ae054c0a88053045a06ec156875080a7023c0f881cf0066005c2c7815302a2014c03f83470b061c4c8ce82dd038e0254194820706621d4c5c684c2812b00841a386c5037e015c0a9800102a201cc045814305321ba419681fb012a341c4ed823b13b101fe415808f03e2073c029807f05bb015c5a382e6858f237c71c8643116501fe02b800100e600cc00b81c70042040c22f807f058e15ac0fd88dd001a277a163c379000201cc0a98151053206fc0629035058e26244798a6d14aa2af454a855f12a21d14267837f0c0d0b1e2cd84fb14b90a66658815300ca) (ReplayFast.packedGroup 6 0x3e0078055002a163c019808d09be136c3308053054613742bc84e1087e06fc03e843908b2039c02b407d81c6007a02bc25107fe1164441808f07ca3ad2007c055002a00cc04684df00a60a8c26e85790f5e138426280170002162c02b89b913e2242c4ef82a9001e278421083df17d2237422d821b0d39003e019808d09b6015c4f3852d09ba277c1b684e11216137c4f882a9002a18ec21f812d000e003c22c899480af015400a858f0066023426f84db09c2198402982a309ba015c1598459003e14ac1198d7080ef03844808917123a46f4496853d1231015e019808d097a00cc04684df09ba16d402b84e101c200542c784db0cba014c15184c50af218ec30a8663011e01dc4b289931362241418d821105521aa445391db02b20b9403e4077811a15e401984df09ba16d400a80530546185404784e1002e2bbc03b89c101e2241a03bc2130066023426f84dd011e138400b8aef0b6a005402982a30af21ebc0a9815100ee03dc0eb8bac80ef00cc04684df0cc6015c27080e1002a163c26d865d09ba131431d897314aa295c48b831b0bde0aa43548a5d114e1ba48ed82e5145501960a981510bbe17745d64055802a00cc04684df00a60a8c26e85790f5e138400b838d00ca01dc02a8aef03f616d44dc89f11216277c24d899480ab00cc02b8053011a005415184df0b1e136c330805509ba15e40a98151056608cc0dd8e1d0b5d01de019808d00ae014c00a82a309be163c26d86610cba1c5c02a806500a2438c57e807680cb00cc02b8053011a005415184df0b1e136c330865d0df6015426e857909c2019405ace1f0b5d019612887af095a005c0328aef056614aa032c38d02a600040a881bd00ca01e40f688830cc6023c05a8ed9206e3db480040b582a605440de838d016a264c4e089c70bbe2eb41b68cb8816b05441c6815303ae3fbc74b8fcf1fce07640e9839912e6291c48b814b0aba2ce2032c15302a206f41e78065011e3d240eb8efc80ab13741c685790f5e138426f81530002054403a801f07fe06f407380b500aa019473a81d71cc902d60a9815109ba137c1ff81bd04a215e4441808f1d6a0f940df408d80a6005c0a08143016a023400a805300ae00cc00b81530002040c15180db08ce11ac01085b300ea0b9c103899481b7000406d808900e9036e2c5800107da005c0a982071372278c4f089ef0b8e036c1c6820d1c51050e0298017020611c42348e2880cb054c0a88993138201942b589508283000408184650fb5023604680b583da015c00b81530206039412081fb03ea063a046c01500a6015c01980170002162c0468141020602d41db89ee816b005c0818001016a278c4d78465009502d62fe8017020625a40a980010b16054421183ed08ce11ac1c688dd00aa130c3c081bd000e007c70180b50ef2276c3ce91068283014c04689b9002a015c00b8103054603940a0846f08d611c423289e113de278c1c685c701b7036c219842f2135036e0a880db1dfd050607289b902a238a43d3846713c601541c680db1df210a477b40db81b6075c79a40db83ae3222046c057002e054c000820701b6040c86a808d260504c6315818c81c305040a289008193033c295407d8dd2266a02cc4d90191005600b8059002a01f4142810280b303841ab8153068e081400a82af055a0d3c03e80330c0a014c02b80170b1605443de856701ca04c439280590286179c236846301ce01541738e65132e083c4ca41438bb6119c22f8184826303841a38033002a0abc598814281c300cc00a8b3100fa18140298057002e054c070834906a20a4c05a84bf020605bc392813082df0d240a9858b02a2184402c85e708ce1e5400f845f037a14c40c240e1802a014c01980170b1e162c0a8816f01fa0c8437886f90e4a03840f88217071a117c23185e6842f1d3423685e683e315e414784c283a3157c099416f802a01f401980b5202200541a28033016a050e03e813185c2029a03ec0330b1e054c2c5815123020aac1bd8bc904e61a1c18186f0802b005c019801500a6000403e804b08ca040c2708057017103c6007894881c7054c034820681b7054c0a88227163e06e203ec0570066005400b845f042d005602980570066005c2c781530002162c00a82070a6201d41a289550e4a085c02cc471193900560298057002a037c06d805900fa26e44b489e313b6237418b855d08a2086c078813080fb016406d801501be000402b807900a601f410780e305a202e420289ff12d626ec46f855d0422114488580f1969a1e8a071c00100f201f4107810501e2038c05c40f193f207144dd40e38602101202cc0db002a3484000805700f2014c019801700b2043408284f1041a0e3404a80f101c601f2078c017041a05444ed89dd047627648c0830104e60acc7b8809f018a2bbc4ca90fd0285038e00b820d071a054c0f8820f0c4a038c0788acf22763c22078c16f1859038e4de81c51425016602b801501b6037c16880f1052a031402c829903a10166160800100ae01e406d815101c63c0477a807d00b1038e07880c501b60054000805700f2014c10789b912d2278c4ed80e313e23214175855d0e920ae459c890a841f090412c81f083a3015c02989d913fe25ac4fb89bb141a050418b855d04221d24885879d23be0bcc50786e90be62842078c0db002a))) (q (ReplayFast.packedGroup 6 0x28ac51a866d02120a8414d8f95212a142c84642a19f4642d428590a885370a6c1cc839705410426084901f0732409a1f0c00f007229040f681270bde28bc2318a3882eb45a40ba43b392820f8420983b3001e00e40fd89dc88270f8402c800f0072054c7788ee305961a0a1d9c059001e0eca07fc0ff0be603aa1f8c0bb0aea02e21f7c127145d0f8604c8058876b016400782c9076702746524395801e148402c803902a6375c51a82c91b7d0a062d7815302a2007c0de808f01ce3ad2120c5ed147103fe554838114b901660078059002e1472075c9e313d20e044ef40a382ae340202cc00f0072028c51a80eb00b2162c00083ef0a02005c12089cb07c22ad436680ff156d028e00780390a020164051858b00020fbc1f98151050228cc1ca81ed18d6290436a86cb147a0f844df8b071efe3d5c23a81d7190e3e0c20e8f78872b0a04280800f0072054c4ee83950a1607d480543958502003c01c89dd02a60cb60fa8f68850301642c5800107de140400b80eb0db21b4c120828101ff03fc5f24281801e2b241f089d68483003c0eb8b0b09f503fe051800f0b1e1cec39f8db3065a0ccc27680b881470164000858b181614040078039002e054c07f824110f6096c05140ff8b16005c000805917be138426f83f1038e302c3d784ad08461404007803901fe3dfc86e910881ff1684000850b09fa141481f82cd145628ec48a839501fd0906280800f00723dec26b904d0a1628d2051c73b0482081c4fa89eb0db2277202cc501001e00e429082810f92003c28082810a1a01642118f7f21ba44ea02cc501001e00e402c8521050214340518a81084a109c3e48d791aea3dfc86e88650b0a344c8978835101e0c3423c8386861b0e0432884888503003c14040a38a02003c01c80170a1a28d426b838d23ce1374081815302a20ed41d981bd014632c44d4405980b2140400780391ef214b481e4059801e0164140c5210a4901662948501001e00e4290850d146a2a0402c8a9f23ce135c1c08a51002e14cc007852101460ef41e08102826746a480540a382a605440de8d0713510166280850d0a82028c503853d093e14042868a81001e00e451a80170b1631a43f684d70986109c2158059156e1b3455a871f082643b4236837880b3199c00785750cfe287c5588297061a0a043f188050f4a04cc4c280b300b22482051ca81001e00e451a801712062ad43668ab70a7a127c63480a3014a112c3f6892112ae135c2618537084e19fc07f8ab08a7b005c29e91ca8a83005c2548bfd0a7b225426e8fa881d7003c07545338a02003c01c8e7f1d6214b629087c88a53140428885250a1a2a04292800f007214042868a35030a10a426b450d8a0e14347bf45258a02003c01c8f7d059a0b8451a4511801e1482280c00f0a0241b2284c3290a61140604d8f8887430e748bf83a089f713ec16582c91f7d13ee83c82cd1f05014e8d3805289e7363c8ab926a89df3a94767818b1d2910ee21d8102887317fc21c430387c21c8c181816a89b33d1c37e8f4289af135c16482cd20ad135e7bd82cb1f49135623383c889a710541bc44cf82a2054c0de44bb83ae332221cc3a10dfe10e224dc60d255512662ba8ae70171123e1c9835e88fb0fcc16d4473a3a64d1a22bcc1d062317f48d342e583e631048a6803d18c60b943dd831122660f741ec85530a4e04bc24b879f013a307a21fc765160a10fc0ca901c85bb18c416e4451813a3e1221fc189160910e60c985a2886f39a40f98e9c882f026c202c09d1ead10067d4838c87cb0f941ffd03f01363de21f2c09d25f50f7e0a9921487a706740cf80fc84db06740cf8b9b04da03f21dbc0851f210ac630282b1130e0e3a1d6c40b19c208321d3cafb0dc23852065c2a901950e4631a87170cbd0e2e0eb8bfa86c7215c8a2839f032a2fdc5954343832a2caa19fc18b03e61eda07ac423067d018e0679303004608cc03181bb068e0acc07a80a6867f07b4678433d872633ba19ad10d07f648ca198c4331a5e2df218fc3991b050c6e7a890b308564312187c62710d106a60d4817c861300a472c4307808e01240e78b52860312a405642f58e361792179c5bd24150bbe0c98c4485db224402f42e9875a3502173c2b917610b86170906d0a1a4162170c5090a16418a16ec6230c5a41f2163c34703850b160c19290854f325407e42a38a1235a214ec42f11010a668818b7c830f07ec0c3429587f644341b8848b07264452142c259043509de26080e99b4e033c074425f83fa357a12ec39d0326219c304425783fe0a1c6d2421f8522030210dc19502bd085e1a48d5c8427051419f420f9fea02f2084c29b0211083630f91ec812b112404a41f1872e2cda0ecc4d3107d074e2178c9083a3333c6ff40e18b720382029c05302d5063e116921a830b0ec41df416f863e07420a5c2b31295050e1b483d282832144078412d8c62097a07bc2ad21d103c629d89ae81c7138c7d540e18c6a36c206dc6270cf9023635586330cba0c0c57d407d86be10740f385bf175216ac8d3805280af08b4972401988de00647044055962205f2029c167112a0de43c685ab0bd500ce0eb87b10f9605740b081cb03920a7c109825904ba0c3c3f8401587f6075c891910d09e6200c403910310d61ecc0e581c90ba205740b0830f04260ba4386829f2679) (q (ReplayFast.packedGroup 6 0x1e4573837680f3003c2c78d9880ef02cc00481370162003c2c78d99001204dc09a81530406016405991e70162002c0078ae700ee01e47888f131e0e1ca42168a8b08da03fa03cc009026a02c40598153026e080c0078ae700f101de03b807980b2479c00580010b1610b40cc81fb08da11a44fa89e313d203ac1f6842f0cea427a03bc05923ce002c000858b085a0664236846907da025413e8f3703ea03aa005c169001501ae04e8f3080d30024000852280cf01ac02c8323015614c2005c067002e0374034800b064a02ea034c00b001e01a2035c00f01f501a616b80e505f6029a005c017020601a403384df09ca0024000810d018a0544005406980ce002400b806901f2020a034c01700ce037405d40678012046400b81030152029c0a98151037e1284033837b0505019e007858f0d1235143aa406580f202e202cc07700ca0164004801700d2040c26f838f00cd01a6035806881071524081407780b2005c357406b82320022032c05909da005c0a8806b00ca3f2404f810308be17646e7406b80b213b400b80a1020601a6000851e80cb225c004405980ca0164034823700d613142bc80c30012037c00780170b1e020c00380231a9601dc1a782ad056606dc05c80bf0c3604d426d85c118f219842088b0b0e4203e4088407780d6020c061802300b201a411b8009001e01dc09b873f01fa047c04581bf017d022e2c780b70d12045a03bc15300b201a411b80c30106008c0a881bb0b2a01ac00384c50012003c00080bb0172136c25f8575167605c4185810d028202b400480df02a605441bd863b00ee031c40b8785158a262c3ce855f025d020e034805900d600241e7807f9b96136c66f406980d6030c0a9815100d2138426d801f00fe06f422c8f71015901fe035806900b2030c270801f098a054c0a885b501ce1b2403f84ef013a32c203fc0e7133a26c448288d9132a032c22d82150f161dfc041406980d615e40618009071e0194033cdcb088d0196069806a80b301ac069806500b2030c21180091b9602ec094807e80cb030c04580590042023c2d7806b09c2042202cc06b001e016403284e1097e1262032c059001e019444f8ae701810196007858f1b650166035858f00b2030c045808f0b5e01ac004800f0192019c03488f701a6008c6e580b9095a35cc13a81590a6a019476f80db1db9032603585790186032427082628193030c035808b019215e40a98c1506920a4c22384bd017d03262bc835701b23052045c0c30b5e01ac2bc800902a605440de80d71a9614ac15684b9017101ae06184230012003c00b858f00d604a409b81350206118c22f846506f201fc05980b1071e1cfc346813f01160ae40618017001201ac08184630b5e108c094813508ca01fc22f837901660e3c2c780b10d1a04dc007873f027e0324045c5af02a605440478021200640e484890b11dba06242b2407f8b5e003c0a9801f0502133c04780e71d4e3b7c739807f059622c2035c0c3002e022c081846308ca01ac0688021011e16bc084c28101ce1922045c08b06120022064c0c301921162045c0c3001e005c0a981510206118c22f84650b5e042405c808b037603ee1a4835105ad022e004800f0b1e044c17d809f01f6028416b89d30cc20c9c045411380020122084c00f064231dc16b40c3802e11840818009002e071c27580bb026e0e8c007858f02a6030c1558db30525039600780cd85ee0b5a061c4eb0c8d01ae062846308ca01aa040c00f228d016625f8688801702fc1dc814880130ed41d980e50012002c03c80c08017002c007873b001200e451783b30276290414d81268017003c01c8009145e03941d9858f00162904348807906560a6c0078039076600241f7800b801e000439f8c6b1175002600780390012002c48980e50766005c060807113ba0424069843a8017039406180be8013003c01c80e514660ecc02c8153000205440b7807100ce0cac4ee88e30e7e02c410a8a41122a1d1418e800b05262cec06282ab1336007451d811313f2002406682551d35002e007803901ca28cc000816f0162245426683b300e22774195873f14820c742ab806711c6085402880170b1e199c6d986af1456116c00580810ef2084c46188410e6e12dc27a851d146905be13a8423001e00e40728a330766014402c80170b1e00044b8855904821cfc520816f0f42211413d86671b6602ec276843b171a14441ca8a3511fe07d465f84c9095d09ee0a9929c8483003c01c80e50652277405d80d30766005c21d810983ea0e5203cc0010a1201e2072c00f007203944ee801718d62904084810304f628bc150847104810a86007803904f628bc07289dd18d629041d9800100ea04ec14dc403048109ee00b81090206003c01c80e513ba31ac52083b300a20004232846304f6238c51c89710ad21de43ce816e8213003c01c80e513ba31ac520800109c2245414d8a130632042214dc00f007203944ee8329054103961d98051001e00e400081ed053615d405b8a4112e2039426284e109be245451d82a902de2ef43d042a189b613840a984bf066e0a4a14dc1ed0766003c01c829b1226138405980e5802e0394081429b801e00e450983150766005c06180b902761cfc520810907c2040a084c059001e00e400b8153098a12f425f84db09be137428e853d1476) (ReplayFast.packedGroup 6 0x5dc13c862904ee141c432883510c243c40c4932f02a62dcc7bd4221818a09dc254847d112903260de8e811d1208dc74284b503160a045dd40638192018a0bbc47d0fe9054e31484b522224a6c24441118442044413e88611f0209747bd411184420442060c11701b201dc0a9820d1f5a3dfc0c580c082a708347bf827d02223404741818307864a7a089c429225103660a480c504fe049c062811700ee054c13f8177022605440c8818b1c4a123c06c4113822e031403b815304fe05dc0c2862902a2062c089848f0815044e7c281131d1105de314836501f609840c2818d02ed0986314827b04c109fe0a981b680b33edc74380591f3d05c60c5826282a7052408b8077018a054c0b8812684c306347434171813a2dcc7bd848f1a51054e06282611d06224c3fa8f9b07e605c40a98fae82e30f0c1b280fb1f623dfc13e825902e24622130c18904c23ebc131c1f5188a43cc6c7426186ca03ec7d88f7f04b246420bbc86110163e7c953842903ea05dc33a83e282b700041b2919a822f045c64c815a822f056c0a0815b027e045c0ad826118b2031413b819110ca20d428384b51a5212241b682da84c3098c08b815b18b2031413f8277061e45ac8e8914504c20a4c141839302a2453c128829a84c345140c48261265e0d8c7c0428385060e3214dc69709164c3a149c0011d0a393419f8e62850319b433a8bb515e22eba13fc0c504ee3164149828084f3027473f42618312044416c92af265e1edc13c827f05d609841088d791aea46ca140c30f0eba09ec1404293972a0a0e2118d388503085473f427b83124d0a13bc09d1f11098e202815b82b63eca120c1f50852090413186d70db617ec56b83dc84c710a40fa8dcd039a1b5459f424183ea441489d86d907c508de86c8e84825f0004097423384a23dda0adc11702b63dba110c61f0c4e3f0a10ac1f5172d084e1fd81d71a262e7c369922882b73d740ad820d1f6a3dfc1878ca50eba1f640e580a38146093a106c62b1b3906de7d6802f1efd05de7cf8429198607d40bb8cd90f7219c46374117822e05260a08fb2822f045c0a481b1827e3dba0b8c183253d05260b88148833306347c1417182e203120bcc4b50c524a820b8c629032212d4950416f990e48a41f9835c82d33e747d08be71ef5056e13e8f7e82a7075c69941498ada3dfa08bc1170292050409f84050c52054419f809d000239347724151813a3e020a4cfb3022e03140a4815102a63dcc0988f6882a703140a981598c563dfa0a9c18d1f6e08f47c141519ec204c47ab41499ede0d9c07d8f5d1f62187c2589145029209648a78fac8293000430f8f81067e04be8878ee4822f04bc08b8141813a3e1a08bc0c5022e04bc64c81410292124422841498c5212c488f910d023d050609f86290962447c2dc92c5039e02747c284911b0630ec6438393071e0fcc24d85e90e32040a09fc09d1ed104be7d98117018a04fc7d7812f031904fe000836723363dbc30e88611efe43c46f68e4d1dd504be315861f1f09045e1b386c7018a18ec07d8117024e36546cb8f651eea3e547de81d7002a0fec962915308f644d2093c629031a047e04e8f82822f0d9c07d80c5022e3e345ca8423018a047c7b28f751f7a075c0fa83f6823f2e54211811f1f5e063431e862b103a2094878875d1ed200040fa914d1b1e3934770411f9f5e063431e862b0ce6207443c832d0bf5045e1b380fb1efe045c7b28f751f7a075c0fa81791881045e315818d1d0e3dcc7b0811383120302088c1891a01043624580bc821337ec05c406f8002060467d84c1000a01bc39540ff817e060c61140fb800237c207cc4b524d103ae1388bfd00360c02073c00106ca00142548895007645ca072c3af19dd03765fe84a907820ef444a8e150a8a040a06cc0d925f9031e1d880c681b31a8c992406d800201b48e140c9a606032494f40cb896a0afa063d303253e031c064c233055a06ea063c0012386018e0318b7e818b38f47d340c380022042060d151265d02ee0c18c7a816f122c5b840ab8c7e1692050cca110d101b62608cfb04ee01b46d3409f84ca06c204ac0012385023e0be8f6b0e15022e1488e368107000459e86370e261aac3c0820f17ba16d43078bc905ee0acc345873901f9020625a820c80f3161490c8db680ef10147ae406980021132032c0010ca5016621481f50741005e23d83da801f139c271801e801702440d2801c80130014000c00100b2162c005806508d20fb400484711906005c236801f071a054c0a88207001e039c03489e3132a14bc306861325ca38a2034c1fb02b5003e02c8009001601942388c830002162c23483ed08da0e340a98207012a003c00b801f046a471c15682b3010206648f0823b170228ba032c059001e10b4034801700b2054c103822100c901a600780590012054c6418376801f003c39f8333002e003c1f84067886a10cc2179098802f01dc00580590012003c00b80010b16019c23483ed00d21464083809f112d01a600780170a3201a2033c06700ee002c041857900120004045810d16ae01e2045c153040e016400791870859020e03b8059001200042c583ed1f1601e600780170a31019e03b800b00b2002400780170002162c6788c8300ce11ac08683ed0a3101de00580590012003c0a98135016204dc059807709ee))))) (q (q (q (ReplayFast.packedGroup 6 0x206479e825b1b65036e0628f7f0c6e1b1c06d8f9b04ba3ebc14b82530c4a3ec214bc6370d56083c389865f15a64caa12ecd8b1b0e05dc06c8fb084a712c42c2914518f6060c0d6815f1d0609441cc8f7681b70d9c6c882951f5d031e06381b6815706543d8886f0156086a063c005018a3d7406382531f66036c7da41c58852340a06dc30f01b61ecc3ae923081b7189c2ca8729061e218443287b3067622bc12e81ed030205f413a818301b619e40af815d0996071445686dd09f2103a12ec30f0eba2e5c1798bda84a7031c7ae8005018a3e342908fb318b23ed47bf8ca504ba09d4127825304aa00e46c58d870516140c3948c7f01b622b4430910518b613e419d81ef03f20fd433c84cb0ff509765bb8180849f0b2c12e8275049e1f543eb91452206057c9178b9684bb05fc0c0818303da057c8ab8b9682b306b471f413f9f12354c77240c79eba031436380c7027e3ecc7c68d871b163ec40ac80d91f5d05667d88f9b018a001430f86d110c221a489988790f663dfc12c816102be073c0c1817d03da10a49a385f907e60c4209fc0c7018a3ecc7c68f9b027e3ebc2148f7f0c564ac209fc20f058205640b4411fa2663462063cf5d000a03140638fb31f1a3ec430f811f25ba3eba08fcfb11f663dfc12c85b90c3e21a42c287b318b605840af83f3039e060c8d385e902fe05f4932871b17e5031e0028f5d018a392c7c68d911f5d01e67ca8d911f7901de41183dc80b310a469c400580b2001409f40599ede0016063800500b21014110886121e2312a02cc0c700ee0542002c0c700ee01e400280c50c66047c02c8243813a0cb47c4405982b60bac12180e702e2016208fc079000a031c03b8185037a061431980c504ba148414b831521ba2184433818b023d0c5601c85211cf63d9c7ad8193159a2e4a14bc0391ebe3a147dc8f810312141c1658b9284bb0614319815b05d610140c58297098233bc60983931a2a097214bc87110ce1ecc4308631052d09761b2863304ba46fc372849d0cb90bae7af8fb71f02075c31892c484873d7c7ac8f610bfe07d421485f9198235fc43f84812231039642f8284818f06dc03bc077018a001403c80c701ca090a14bcf831b0a39fa121c0c5013a09dc28382111ef503761b2827f0fba12a404685d71c29031e31b815b018e037411088690eba0394121822104c7054c43042439a3e3e7a063cf571ec218c40fa8d7f084610a406342118852054c40e83dc818f1fa47ac407780f20014062807701ca031a03bc0c50c6e056c7ae82111f5e01dc7cd421191263a0c7d780838312098a03cc08300f2326208fccef04860e4c68a4079800a020c03c90dd023e03142028277066a05448e89145229e062c0ae82eb10c243c404e8af71a020b6c69c8d791aea3dec18a8211052e0fd4213848d16e1047e041811f19310cd66e28d38865b0274192cd3905e710a47bd411f810601e400280c505e6047c13b850719f633bc211839307ba206c88f8d831c490bce06282f3023f09dc28390dd0b0a44cc434875d07ba10a408f42f38c661aac121c4c11b6508562c29219106e360c89d838106c106c60eb87b30eba058412181ca82df00bc7d6408380f2020a08fcfa5042a3dea063cfb504823e6a041c08301833ed43178f7e8107329487d4079818e32640638405018a020c03c80c102a2047c1fd816f0c6245ec7bd416fa2ea2f34258848b228a447c8a78d9304a24c3c740411188fe0dca060c0790106031c20280c503621b1c31d8151031603043188d791aea3e0c1fd801503ae11ec0ae8c3107b503060c584b1228a057419f81d706323bba03cc083000a031c20280c102de0884088809d1c4a01e47c0416f841e0b0406281690c623dec0808f8082d302f4245816e81830d9c03282211c4a124419e8696810700140638405018a020c0b480c0822f045c71240c1836205dc060400180020bca191c00124290c86000883c863b000446943198002393215fc0011b690ae600091a08543000459e429b8002443a14ac00123350a4e000921c850700048fa4281800222aa13fc00119d909e600091d484c300046e9425d8002164a11bd10d006748640194169800a020c06281690361088631186311f0906c67128117023d05a60b486311f0605de0eb80c882d343fc2c2886110d648648788169031231120b4c2951c6a3a1a041c0010b7218dc40880c502d2188c3188f7b01063e120b4c0010b7218dc40888610322054e0fa842900c504968028b44822f124409240c7818e06da088cfa11ef645240b44101885207d43ef8d1c818f001406280c71f1a3ec40808f9b03ea10a403183411efd04060008637018a0d9c8cd8faf1efe189496e40d987f600cc90c9133221a0dc431e83db09261254227854f2309031e00280c51f1a031c7ae40c987f60e9c2458335244a1bec1288bdc818f031c7cd808302023eba041c0bd0106122c1c98c8a818f000431b836723363ebc71a81f51d06075c6c79157255d03067cf8f83085207d403187c710c209340e6407783ea10a46c787c700c721e46c640058362052406c8117018a01dc06085210442054c13b81110c52218487881510316141c19d8365018e032404e80011f0a102c002839300c5031e04e80c71cfd04463148151031609dc43090f102220dbc7c2840b07260a0a0a9c0c504ee) (q (ReplayFast.packedGroup 6 0x11240fa842913c9098e04e823d04c63cfa15cc2b900d20504002810f05023cc21b7c09d1e550ae604e806283ab027479c410f80d205040028063021e018c0348141000a04640f9802903aa10bc899877507ba0184278916483ab1f2c0e6824d0b09043e04e81f302da075408790b90b7215b485e82b9067b0dfc2198207089227920eac029012a425a0d3c2df026e0c220b8c0952145036e3158ed481874a7c6f58b4480c7018c06183771e3e05c478e40c380c601a406180db1e363c740c58be103ea073c0d381d503b633ac9a141db8b7238cc71783f30bfa2baa0eac42319f622ca0d3c3252685036e061806300d2050400280db20ca07f457b87bb0f7244cc88181cd05820cf445c40db8186036c0c581fd0f6e2bdc1b787ba81b7030c03180690282001421780db1a1e450c94c814987e621b206dc5b9017a1c4c24584a9208221341f98e330bc61a8401490e48187018c0348141000a3c6482d818b02921eec3da8bef243245140e7815f04a22efc44b83f3083a122c1ba903c80c7030c0ea806902820dec1bf88b300c63c7c0fa81d715a22f8c1f983fb1cd21fd478a40638d8e07f40319067034e075c56887c71882076c1fe877101b60182031c1fd00c60844243886086f7030c0ea83771e2e3c7c0fa81d71b1e1f2c3e29145255e39a44498d7b1e290dde0348141000a0a040fe816d040e1124459831286df121c8998730818707540348141000a030c14084491e2e22cc1b783631e350dbe2dc82b902da081c0fa89e486c705e479140c381860dfc224816d040e07cc215831393ca09e2061c0c305024132061c5b902da07cc10383130c6e0ae4061844911662792189c42f0b720c4c061861d258a450c87f81cf07e632b422b43618bfa3072189c1f303220c4c88284f1058222e2189c8b3032244ea167c42f05c907560348f1906c201a40a0905903e60dfc0b68207089222cc4f281d503e606dc6c784851a5d07562ca86c71c160ae483083a5101a1dcc8818cad08662df45f58c1d00be17ec18981d523ae1fac167436180d20d841b3904a86c301a40a0835d84f200121a1c09b207d0d068b08d02867b13c4398433b8c52188c83d43378c46414a19ac6290319050604d930b00d2026c0a0832d041b10ac0f9820d0ee2018407680ef22e108363e3881d066a45e20a4cd6b20b505061068069013605240a0809920ce0664832414182820cb40f9809920ce069c0eb87c5228a057495781831d662e546b1842300f6017c3b887c7103a073419ac0f307b90526034809b02920cb40f9809920ca2bdc3dd87b90eea44cc8818fc122f105262dc8141018618740f980990f6e4a5c0c181491d650cc60b6818909dd0cb604c9058864b18a43188f22862f18dc0ad4315814e3154056431180620252087c1d7021d0c3e0c59343049a44b20bac0d31b9602e4256827502e90bce1b4828285d700c4004429780620c8a12ec433066231cc651425b810a003a129c6251e85093e31190448487060c57f420d81364c2a0dbc1d72531069e0f98d8e8333062c25d41918c5218c482a416f9876144a0a4c3bb253d050604c904c827f12a405e40e7873a45b206dc317092d031e215802e81430b9c0e14079813a05ba017c4a917fa22541c98550800b028403c8005018a31ec399818303da031c06d80e7013a3ed45cb87c5228a00bc7d680dd17ae3ec2073c0c71efe3e24037832481b701bc39981ed1ece3d747ac8f570852376a063c06f0e6607b4148863702b6031c0d3809d191e3eba063cf571eba3d647b08631018310a46bf40a181423e1c04e813e8143030406280c70486001406380db041a3d747bf8fb1194a0964050910481b7031c06080c500f2050406d403b97fa12a419180e7112a119c1e8803b227905065fe87dd07260fcc13b850707b62074405809d25fa3dea06dc079018203145fe87dd07260fcc3b78f9a8183052400280c5018e01e40608141080a08345b981b701b634e462781908283030406380c500f22dcc254889507e60b6c06dcfb9005e3e22063c079018a04fc0cc814101b6031c1b280fb013a3dec7c284b50da2203c9534199827e06640a041b787620e345fc8b73019e007c8d6846518d106660628199027e036c063c09d018d06660028e4b027e036c2028079030a2dcc1df839303232184433809d1c4a39fc7c08695032a169209fc079018a04fc7d98f7f0c561614407913325d20984775413f9f3603060608078818f06647c340c19efe00bc5b98fac80f3030464c80c500f2030409f809d00b23e2203cc0c7027e01e40608005032202740d3cccd1f050646062809d052210a40f88f811c6e0a5c73f82211f0a0e6469e413f818201e4002809d00de3dea03cc0c1027e01e20b4c1ff034d04fe0628179028101e606080c700f20642093c20f058205a203cc0c1193203040a0807901820c640628c5910c221e404e813e81b718a43188f8680f3030400280c501b601e42dc8e4b028208847128491013a3e0434a8343190e12c45dc8e7f07e62174128864b012a1bec6e885e881b7030400280c501b601e6093807881b70d9c14a861d000a392c2c292191c4a360c1c9838d071e126c18c8444818f1014060c0c701823e32037c367052201ba060c0051eba06dc06d80c1049e094c7cd424f81823dfc7da824f04a209647d886330d56) (ReplayFast.packedGroup 6 0x22e2212c42508620f54002809b25d910c62128435087210c4214841b186d10e609a802d087210c62188e94887310a4681880d103e0f742788f8a886b104c2e94431813a3a32212c425082e10b69768f5c81ff0a4407f8c7a884b0c747f9809d1fa9106e0fd83991a0604ac40681cf0ee6343434740f188d603c464144138836104c2128fd683b3440c40f81d8884b10a40178cf306f5106e03484131fa901de31782cb0e5201da1c7c099071e0012209c069082602747f98ffb085218946d7441380d2027407b8ff2805700ac218440f8c6229da202c62f0c623ffa201c09d1ffe05d477d43fd886630721fbd17921e61f921f8c39d16290fbe014841b1b910fb667784c10522291202dc12900b5086e278811b020d0766398842f03f6394c5be40138026076410d41b3850206ca110c1d704c23d020d9c3d50379018e1f681b300c60d9c1f7827906ce0fc40d98063025e07cc9998d2d04410fc61f681b300c60d9c13c85f71ed10fbe1408f7e84970d9c70941b383660fb201ec24d049600f20d9c1b306ce09e403c423d8c5e08f21f6c06307c30d9c1ae425f8c5e18c484741fd813a3dba00dccef18f60a4400d87ce80c7037c0318e3d065a018e0c28062828336ac89983ba820310bc8a140638136018a036cc4920d9018e04c806306fe0502031c09b0132018c81f8f1b020201b42fb900b20d610bc0fe8bdb20da097c1728de10f6d097e0fe842f03ce076a080d06707f606cc83285f7201617fc12f406380c60264170810101363f5c8058f1b07c201b606f806c87c341fc89d8423172a0efe19f90648203018c04c809b01be01bc78d82e120fe35a2031c09b00c61a9c03180df077e3fdc080806f1f990efe031825b077e026480543bf81be01ba031c3e105ca0f041f686310c523f7c03190131c960efa1f6c3ed1ffa18ac7eb43ed84b60fb46ea900a87db0b947258d9107c7419c31590d087c3026c45480991fae096c80592dd20ce392c2dc8d4b192a033c1f0800ba36a002c07e43e18e36033c632839b095614e429f82f70b0e1bda172c2e502590f06682908d0c5640fa0d7c1af02cd0efe6c89076875b2ddc1d642c798ce05fc1638f26877b0eac26943bb8f761f2c6e143b98c4209ea1dac62f0c4a3d4a06cc09901b10ece0fd84f2875b06040be827503060eb2161c2c3092e01821d8c22311190cc60aa8330874f00a47304217868e085a19dc34b22cd0c0e2a2830285cb18c419d40eb81d63b9a167c5b91c5d063e159818e84bb11947cc425b82aa018a123c1fb1b5105d6165915882e710bc6f4417186ce0a0a080c0631fae05c47fe827d0d8e026408082cf1df5040618c810082e3040431b806306ce07d42608cfb19de108c1c981711fca44dc1fd82951ff105c6031831717f23fe421c8e948203018c7eb8fed02023f941cb842922da2c9c5c8862507f6122c7fd80bd1ff104060318fed1fae0d94214806300d21b1c04c800505063bec1728275048e097207cc43d0fd901fe62286ff1ea9018e034810102e202640028063005a0dfc0b9807f064603e408c8183066245cc12d91ae82e3018c1d3802d02ea05cc03f8170874f0404187c069037b0264002418b859200120bac30f020101e604c8078820305d403f817300c601a482c906504c2040481f417582e605040314173813a06f40b9818b00c601a404d80f900090446400811110c105ce0de807f00c601a404d800502e605d475a417380c604d4016837f00d20a6c04290a100e6108c0f683a703061edc2428172874f4a4486a8440874318a4839438f805a0c8a0dec1bd00c601a4191802d021d06f603f806300d205b41c78007031206f404d8005005a0c6400387f3079a267c004438f80c601a404d8005005a02540168eaf019e04d408c838f0e86372c3a6810681ef10a401740f3839e46dc768408388520dea03fc06301e600b4191806301e601a407b807f01060c1e0c482b9926a3112041c02d0106046409a8309020e0b042788515060e022408181bf0423034c6e54083813a3b2a03fc0f700fe018c0798ead010605d60c480f9826a0c240ba82c103da444a041c319207501fe07b806300d201fc0a08eb30422416203fc07f01f2020a0bac119005a04d46788073020e108c044851502ea040a131c3f3109903e60c480f300c6098c1f98135177e0ae4184408380fe01a41d0808320ba03e482f862304f503e61cc8713017a122c5ad837304a220045ee880b01f241821d0c06300d20c64825407f80c603cc016839504c60fcc1fd81351d6e0c2408c8bbf05a601240838b4b01121454068807f02050e560348eb0871f00b408c8d54870304d46d38b7f095a09d421481f519b103de0798063026a033c5bf808506121a3c07b801c86f7218489d880b09060e22131d29508fe121c891414186324132079c0f304c2018a079c263028201a400280f311520cb404c8eb30423062410843778da20d064078d02842310a41a08c4481e701a4002814104c60cb4034800500c6033c042801d0422060c079912c825b04b46d042b985823002131c069000a0264131831900c5098e826814180d2043e04d8004818712b41c980c280c7018c034814100cb0a4c002406380c6043c1b782b900d2018c08781d504c6019404e81011e7d0196312862b013a0dfc0b68f451e8605dc7a08065040e))) (q (ReplayFast.packedGroup 6 0x3204832408da0b210a46d6903f0b0a450c40783f31a060234759412781e6005417e82bf001205ec854862b1b5a420443487b3024e429c04c800508963b1c14284452145049e05e8127091606ac34b90a30896456a0bdc01501e60bf415f8009032207e40bd82e5037a161410a844504aa037c2c2880f21fe207c3638429197a4d1c681852707ea0db473e84c70a9a143c423844b047f34dc69d87f8841f083c65e4215842a32f40b4820f89e20e020bdc1f9057e005417e80f3032200242dc80bd0916095c31583c1085221341f98e331c1e073c11881e9047e0a9c002820f05922e648ca817b17f50a9e05e81ab089e432c96c86cf072e315a12bc009037a02f424581ab0b0a085412ad21916e230f42258ece842b421c073844b1d8507e615f844d0379064600490bd0c560e3c84288690f66064485d81bd08963b2c1428445216d064605e848b16e242dc0d5812681e7005417e82bf0012065c0c882e501e6425c854818d214903ce1728dad10d21ecc07990b92176075c9514197a09a416483384291b5a047c81f4191802a0bf415f80090322425c85490a50c56065a0c8cdad032203cc1f183c103620fec69840f3801243fc2c29103103e203c10a819703f242240028429268e342c68183f301e508568688c9b211907e62c2880f032e42242148d0308963b420c8c63b00121b1c85e90b9210a18ac39e81d705e6451442b887302c2001412a8445216e17fc1cb8b710b9a167c34d8e9e802f1b4410a921906f60f5c9664015813a0afc0048017002a414c0fc81908353388c2dc816906aa03f45a5871b0bd1064681d84910c461a5c04d800508963abc22287f2802b027400b8015057e00246d6903b035202f424585b90322321c09383f30356383c36786571905005e00b823783de020a0fcc44d021d06a6711819b85aa00b607783910385005e04e8015057e412c00b905f0c46161490c802d207a12446438c3d07e63ac4046c3b7054d00b6191802d1c79005e00480bd091636b481e80171c460b540468801033603bc758419b8ed6202c1cc80ff81fe0e1a046cc3d06e63ac41cb808b20b5005e05e848b20c218a45b88e3d0356416a00ac09d057e0024363808d033600540d4905120a6043c6ee8ddf01be113400b903a8353043c22684290106188c822811f20e9005e2488236802b0afc087863b013a066c00482bf011a1b1c0d48ddf1bba41446b0905503f2113481d83fb1a320054899801683f3075c226903b07f605dc6be904e8353027400482bf011a07bc0d4411f823e18f20f7c485090e44aa0d4c0830119066e0bc8fd2811b412c046905f1c7a188c2c29219005a0c8c81e8d830732112c758408d9c7a3f5482e81d7209607bc3149061089a40f4046839120b60e5c05d819a811b18a48308e23091611dc046905b112e309c5d5826f1d62095c0d441ef8c763f540eb8de51bc621a43d9875d2452478c0b081c905c60a7c0fc81ef1641113601683de8723388c0b483550d5603f4137839085ab083c226835105a90a9e57c8d9f054d11462dc8b010de20604100874083571c4c31a85b902d2113c0c0817f040206ac16f8cae889f1c4c31a8fdd05be2c02226c20f0e260b5422685b9041e391c342444d8e36083c17b8bdc88972be40168135192a367c636444582d204d493282df06110e0609a83811c9d070e09a81c28703325c16f42fb883a1f72179c8690eba351a089d0bf036641b2004c009022637cc002803905360bcc29082cd146e026417042f3813241b213bc09b04ed046e1668bfa822700246f9810e80130c64004407787023f5a004c009005a0c8c17d84f1026a044c1798445268a046408d830920fe0b5c17b82f9112e013424583f3190e421403b908e85fb05e47f64113805a3494089800981de002208dc44b05f5044e089802d026a1ccc64b81c303da095c08d810505820bdc17e8bdd05ba4412089c27906d2046483f802d0646027409a82fb1b3e0c2427882c105ae0bdc17c8897009a122c1f9811320aa22b482b4113990e41248238113207903be09a829116fd0026016800906d204d4077444b84f2163408c8135192e1ccc14883090386095c8e282f70d56111e057853918711116674851881df0bec0778da683871ccc63d8c9703fe070a046ce2302d20d5404680fc85f704d40168e4f020e0bec56982d680ef423403b903e887b021400e427f86d209fa21cc5f510c110963188d648827348c836862120d1023e0d68bcb078a023a207c39d17fd08d625a867682b305646068e3b0c0a38da02ac055046a2c8a1c0c1b31fe503d614882e680ef0b2c03b80f50f990b9e10f80bf05ce2eda19ec4b517850286148873318f6319c050810882f7060c0bd40ef8a3215c426140ed81de03b45e2431387320daa10dc0311dd105e60bc8fd725c205e4212831d1fe6086c7e681f507023bec19e8278843705e418e8ff31fae10940d28425019e05e4214840f062604d40168dcb095a325457c91b501fa086c895431388263f9421d8bcf1fed05e620b8425087205e421483d506fe02747e381f507021124103831282f3105c0bc81a5084905e621c8179013a3f7a21dc0cf1c6e06b43a7828b2272007221cc417013a0c747ea41a5819e0a443998c7b034a46d45bf8135041109fe2dd827e81ff12b407f4435a2c60dc2218cbbf24e6) (q (ReplayFast.packedGroup 6 0xc3c036933e820310ac1cc923480db0c3c08080690002026c759906920b240fc2158399226e0fcc1fd80ef06ee41ac3998c7b02f607b4113806d0b7218dc14a8ccb0006012a084d05f20b20c7c81e410180d20c3c000809b1d664164215810105c2104c89d4101a0b241a41b28001020203bc3c1835f20d60e4c1ac86d082030004006c1d717d604ac07d87c5001a1ea207dc43303f60bb45f540f39002202c06440ef8136419a064c4331a0502ae31886251da501be318825280633b4c1cc908a802718c43158f448003004c00080ef1fa50006009800100de3f8477a8fd70062018c7ea8507019202ac1238fde8193004c03780311faa00047f0806316e63f5c2838ef501e6091c3974031802601bc08e80311a4901be0098001080a100a028ccdf1cae225a009c01300a2000482b904d0dea01a4825850700de40ec08c8033019e002c8b9915509160bfc5c7912280df0194826406b8e660a44084405180d2004c0008099013a001402890ab0596033c014915504a2002c5b082f705fe429445c8cb30a310146000806901320014019c029023200cc45c85190ae614ec1ad403395a60b5c17c8351074d004e1b380330026014478d401380660004009806901924164836834b02e641aa009c033000201ac03480630192419482c8eb3032a01bc81f839f015641ac83f840b181e16144348adb07f21db43d9801280df018c75981950526001403782cd20d641fc1c583ad20ce0bec83440c980d204c2035c03306ce0004836805180d2056a019c069024d000603580011fa600cc0988fd680673f5c1b382eb082d00060358001209a00040358051207605dc07d904b0066414481d80fb02023c5a019cddd1bbe1b1c0eb83fb066a415406490530922026c019837481f7413471d90530c4612442c2921901f60dd20bbc00100d63c5c034904d209605dc8288101a09602548298623054647ac08081491ef505de0bb904e81f7458c37a405180d600048268365013609e47bd400180d6014472580fb1e3e000478a8d9100d23c62000ce4b1e3e075c78d80011e320cd492382911e4503ee0288e4b00d603ec71d813120ce40fc6c89058830b01a482c401b803602aa0b7c06900c503ee5b98051030a392c03580fb1d66419c1d9906481f70144000806480a30d9c03580fb07aa014478d815b81360d72028c0fb07aa0d9c035815b02de01446c89067052a187413c8005031b07ec217886901da36020b7c16f16e641920b7c3d500c63acc0ca816f062e419c0bbc1d7053905be834906b05ca0634205848f20cd056e07d83d50263026c1f040658136019207dc06b0262416407d8f1b03f616f4172886921fe1d746568d8f17d6419c0e78c110822108c60e85fd0bcd04c6034836704f238f207dc6370675039682181d717d502562dc842f03f6076c0e78beb07ce1f1c1f9887906c2383a035c09501de0254035815b012a0274072816f01be18ec363813101f61c4c08c9097089245bc4a68249151104c684b90a50262323c14890a881cb056c04a809d212e02640028279089245bc07281fb21d62792072d15f198a03920b7c15b037905a631290a682bf0e4c629415b813a02541b4809904363e6a0acc89709ce45520a8c4091acd025604a8069013a06cc79c4095812a049e1b3809906b9025604e809506ce026413c8f5c812b027404a816f0e6a07ec093862500f244141608e50824f07ec8648ed309e6433c04c8d6f1f6103ce163818081df02747f640e5889245bc50040d981323e6a05dc26f0735002e0678c95001502560ac8095006201e2055c34b07d902361c98ae280a342140d9903e80130c64004402d8136054200ac1d70ba1002600a82bf00120bf40468637005a413482c81970852056c81f817b00a202dc83480bb07e606a48db90651d6607441a080aa817710a49a3884d226e206c3208393073245140af82c51d6502de05e8e330916098a028c4290b0a450c40783f31a0646dc759402d811a005417e82bf005a425c6d6908100a2189485380b70c4a429c0eb83fb02ee06c485188770b9d014600a82fd005a0afc0468dad2102425c70b8e1b00121b1c02890a701b2429405d90a30132039400280ef1d8d02ee0bd80090b72388c31b816906aa06a407e871b0bca0a4463d85a90d1a12fc20f4051802a00b415f82fd011a36b4840909700a202de05d90a480a3075c1fd81771afa428a016c08d002a0bf415f8051005a02dc093862501e6422c0bd842900120644864917b07e646dc0e18078832306a404583f31da6062e1cc913681e70afc00a82fd011a0144079417b839e07840f48287248d049e399800903da07fc882820f031503ce05d802c816f002415f801505fa0234028802d210a02dc31290bb0177388c0cd8008816f21a43d980b72176096405d815e816f02f41c8848b16e242da016c0b70c4a03cc214802d2116047c867402d801200b40de40f3999a42e205bc0b701e642e465b90ba816f02dc079c1bd085232f487f914309e2440c1f98e4f058221b40e540b7801242e484281d705e621a400287b302c20e4408c8251216e02dc0574051802a0bf40468051001218dc0ad82211a55023600a82fd057e00240798127209a4164214808d0c3a0b9405e8713091636b481f884d07e638cc0e781e902f606ac923919508a105ee05e848b0852) (ReplayFast.packedGroup 6 0x1ac0058f1b001a3c9401880591e310036019800b1e3601ac017800d000200c478c80131e3a022c1b14013a2f60fcc1fd8f1f010633ac192817b1c65002e03580330002002c0648031013a3d1c79c842910d21d7416591430292072a005c06b005e00cc00680010062027479c84290016004c037805f02f602da005ccbd09e222e4168800a80d700cc187934080bf3d041fd8c9b22f6004c0478f3e805f00cc017836f1e2900ce02f8033000200bc006837f00d60234459844901ca03cc07b9059005209e40fd89e521d6025407d880d17160e148328393035a38dc1aa8afd004103ee3b981d881ef0dfc4598487090a07c445080f681cb017c000837f011a22cc017800d01ca03ec2c28bcf101e41941c281ad0e9e0e4c0f685b30bfa10e207dc37f11662f3c04180f78876416a072c00106fe22cc072903e81e740f40f7903e811b00c4035c05f00660034034800501364164067806b011a025683f809505c9023604d818d20b1017e00080690132001404e8033005e0034046842b01e618bc12680fb01ee1d3c0f681cd22e22d9445887c70a4e154c24b880b0ee2017c287833907120e14424878e81ef0934317809d01fe03dc5c58299101903fe04e81a5025903ee12f809501dd03ce000800d005e00cc0348099011a02740ba80f2811b02742e0800702da4214219843b03f6023485b8bcf0c02073c5938625217e0fcc71990ba81ef025486640ef8c621894845408d97d603ec09587c70f8a0e5c43c914507fa05840ae829f076100ce0178001011a01a4019903f20ce4164215811e80670234000803300d2121c24288a120ba333406f4033811a00bc006800100d200cc81f906722ee4162019c06900660dfc4598bcf010603ba019c033207903be82d80cf02be0daa072c37b20790236000802f001a0234318862b00d20264122824d000a03945b083a9217203dc0e7842b171e2c9a072cb6121110236000802f001a01a404e80e5011a03ba07bd0c701164342046c42b179e2184958880b218e02342e440ef99ce4222072d0b9176633340eb90bd0e7a45148d5403186d2086a017c031005e3c6c149802f00622d7a017c2930002003401880e500d200141bf88b301364164067802f00d60b92072c29300024c54018806901c338f482c406d863a3ce2018c36504f200c201bc62f217d00c6006803700f10036018800d1e3601b4018800107aa0dfc459819080db00c400680ef1e310036000806d0062047400680e10856106c21580e481c308dc759400d801a0474018806d000204040708399021203dc088827f02b603fa088d07f06250426084819b06250386000903d207e0da42dd811101c239740a3833d208d044621990450c4616144078389074a12b4823821f05221ccc09b8e0081ef0dfc05e80f7029d04261cc837f01ee340c404911f086a0422080c0011d623acc1b485bb0202031c72e9092820310cc2c2880f074a0e2475d84ad05221ccc87582e6801b04740008031001a10ac0ca81010322419a080c42b020203960c8903e801b003408e8031000205cc09880e5028e10cc088415ba0b218b483141118732340c405811102b5051e824862d207d039621980e502630dfc0a381770b0a0dac219880f03a204c475a4173801a00c40cb80011c7605ca0cbce3b1d61003608e803100da0004006819703370b742094197886603941ca400d86fe03dc0cb815b01ca188c006907481cb161487f880f2206340c07241979d5a3ae47598eb10922188c5e88d66832b3acc0c8c1ef06f505de759862d1d7905ce006905c82b700348334147a0fe3acc19e8eba81ef108c6908a2881bf366c82c40c79d6618a475d40a1a66e41d2019c42b06f500c606f80c7006201b400080f701420f5401940a18142051c3188f2b07321dbc0b983fb1e81051e2c2880f038a0dba07bc0df006203dc00040df818e02740348f38819318c467a40c780da03241ea8033000201b401880c9013a037c36380c702b6051c0b9c245049a0ea40e782cf079e1a3a0adc0c70d8e056a0a3c42b228621a42c2926722761ddc407854d0a4e1724287805f0992114c4238147047e1fe46818e0482b710ac06f80f3048a09345b08ed108364222079c1fb0856450c4348cbd22b21ddc29382c2819300c4036800101e60274149815b217e18bc064415b813a0da40ad85bb1cba41fc064c58502ea203c84780c91dad056e04e81fb02b6180476b415b813a07ec006860121a503ce04e8001006201b40bb817301c2056c84280f31d9505ce04e806902e505de09f809d052e05ce85c800d1d95056e05e848b01c2421461e8eca81c30da428b878301c103fe1cc8585101e1db407f41318d5618cc1c484ad1b65049e318862b217900c6000806d01de00c40ea806f013a39c42148585101e0a4c6818f2a806301b400081270062189412c842b228612c41f9914510da0582018c001024e10ac08e809d00da00c4769908b226e04041f990cf00522efc08c81e906b601442b985790955049e08e809d01de000484290bb1d961894189411d852601b202fc05f00ba07dc24b40ef863a01b2050c09d1ce101b60368069000901b6187933f000201b4187806901363acc82c842b005e0d0c1cc810101de0474835863301421ccc148817b0d561a2c05b8c6a823b0e145c8880b0916218405e90f480db)))) (q (q (ReplayFast.packedGroup 6 0x6640c48d1b1c6a3aca01cc00b00660c6478d81f304b641b41bf806b03120fdc36b86db03a500ce0158030801701a4060800b209600e412d9057006621a416d875d07e6039443692c48183002c8264033801600cc12d805b884a413201cc00b006700ac7e9400b8016049408e8069018200cc070803304b600ac01c812d041a0012019c4b1228a161441b913304b600a408c805b02363c647928d571ab23c6c73482130a0e34e43b0842722e600cc34c40c184b600ac06080390535030609881cf018212c48a285852266096c5df811b07e63acc75887611d7904c601392290582046446a411d80d2049412d811d002504be21b8ebd0b6e39fa096d33f025d00e62908039000a026c170906d059a28da092c02b02f1016e08c90ff220616143ba81f3253245e40e782c1008e0c2403d805a823706241cc823305b1002e005811b06d20bac1ff411f83e64a640ab87b6823b04740f78012823b0904836411b8056046c12d800b1fa1046e005903d2076090482441139c860c9c6034111968606bc10240db8c62036a037c63100dd01ae826806b1d65042639c875282030da42dd8c0881ff0e1c1c48067072e4a3c735842f1d8103ee07e8b43035d03ce214915c80df413431790aa805700ac27f806f0335020e39085e4807b04640148f8f117100b613581e302d500ae037802b09fe0a84172402b80de00ac27f800b05ca03cc077824b010600f41dd913301f60c6401640fb82821cc41fd848720cd00f63188625007a026401681711f61020e04186310c4a42ea01bc3a120c900ae03784ff001603bc01580ff010603ec01b40ff8056002c27f80ef0c62189485d90c901f70e5c1dd8429171100ae00584ff01de03ec0418153077610a43e3880f22a6340c0e78165005503ee27f86310c4a42ec0a980fb08521f1c40e83f31ab60f747d884f1086103ee2bb83ba81df03bc127903e81f3018c75840dd81fa0b7c061c13906110306042868e81572d0c0b340a190c243c42c2880f24ce030c2e4407f8bda167a037c1f51a5901960f391a680773ce42488f288017002c12d803101ba01bc005816d00ca0b9407980f90542018c18b807f006e020c01582ef07761ee489980a1005a00ec252889507e637141ec40a181424cdc060407f801605b403280dd05ca01bc07983170542018c07c86310c4a02ac85d90c9219e064c177807f0f720e4c99b91cb005a129401d40f980de0374005816d00ca2dcc079c0f3066e4132079c63102d1037627f800b016f096c018406f8016096c0bc80b7001605b403282e505420374037808281bb18c4312806f217503063119066816f13fc005825b02f101be21483bb101e44cc5a0402d80de00b2041d05f0c46416203ec1dd034e2d0a032c63500ca12a407590de809f029400c804e80cb12a45fe8ee704e24cc201bcd0f20c900b66758f1a8057424c7594015805a4192009c15b0c6200da005c00b00fa002c015803100160194009826105f6066c05b80c1047a42dc79f8083002a428a060c3bf1e3502de0cd8113215600547a3401384c205b410380650062002c1af864f05f60a4c1d78013000a00e422481f5065a10a46248c05059241b201dc2e901f2040a00ac33f262a42da009c35f075e42ac85383b91d8d002e05b8069001603ec0188365002a03043ee83f3002604042c2913301ba0cfc01d823d0ec2417206ed0c10ec2436a060c03101f6002c00a819b00260d9407f403b85363d4200ac365002a00ec0eb819b096206dc8a280c10e3a058c5d9823b05363c6a060d0cd20ca2db486440158076066c8f481b706ca2ecc00a8283005900567a782cb1e39004e8639067047a434a005c01500260f0c5fe80fb06ca030486790b921a64294005829b1e81005600983c317fa066c3fa83f300620d940eb886909621d7443980c1002a0a0c0028d47188e41b2060c365023a00c400983c317fa066c07d811a802700c407d80c101ba2ff41c987dd07e6098483f886910c21d7440580f3023e0e1418d81091e82004c833410990c2202c08892fd218503ce83f84b1228a075c0db92af19fd030607d803106ca0a6c0cd81090182047c07985852266218440592e9182d047e8288f35170e42ca08ec283021d046e3fa83f3096221cc03280152172434c86790a500163d0200ac1b709b20052088c58522661d8418d91428213030485c8f41262a4292060c4b1228a075c0db92af03ea39b40608e6e81f701a407d41018c5a18c483c40fb96e600c407d810103ae018c19881130526046c0024101a172020c83340fb81f612a45fe8da324e20eac08140fb96e600c41b2819b01f603fe07f828309f643ea07fc0ff067e305a07fd06f1e922e1c86d40fb8962451403181d7036e4abc18c8e731cf208f473440f782762dfa079c09d20b903c604e809b1f0503966218f7a81932d747a140b782da02dc0cd84fe816f03ac05b91831dce01dc11681c0816f12a45fe8ee70fba09c42d683030cc902562bc80f0811f15cc1f7408d8b72383a045c3b51b75020e0aa81b280ef09c4180406b87aa018a004c0090001017e29d80598a3a0c7428c403388a60c32018c031085a00c40198ff302f20c447f6403382f200c47f683d500ed00c60bc92630502105a017c419094a2252009c1f3172d00366598cb50249002e3109314800300040bc80330002) (q (ReplayFast.packedGroup 6 0x748d180930b62185c0358083014e02b401f8543008212ac71985211bae022a041c347265101ae8aa8cdf04a209a424584ab1966073c02dc8c10256405a013c36506ce0aec15e86b90d76468a010c0e100c5003601080e106ca0d9c1b4805b004e003488e844108c2389a006c00d07d2033c21e400d81ee03845e980031696003202dc02101c20d9c067843d0e86016c26e84c280430da401880b7004241fc067800b013202740028cdf0916020c7a2806b1e8d020e83f80cf016202741b28367010602848404083819e020a058c09d06ca0da484280838d2e090c15c405b968a446c6d34047819e0d941b391af004613742718cdf10b1008607083650b1a0d9c0108345068e0d24147804704e62d145bf84bf06661a2c35581bb235d011e010828f00b6038401083470692020c0dd83650b1a0d9c05880470cc102c60708021068e0d240dd828f06ca16341b38755235d020e010828f068a02dc2c680830d562f7457d8819023e1a34486860d0e45020e010828f00b70d942c680cf015a029c3aa8c548043008404180b10106008405b805b01fa0bfc059405b816e000c14480d5025a0acc05f813d095a2bbc090805b009a033429d810a80b70acc0118393039e094405b803102c20d9c3d59145101612c41c3805a8167033c1b2858d00060d3c05d812318ca013429f84ab0d6212fc89040b1819e0e6c07e828901ca38aa041c0b7010602c4070836506ce000c2c48369019e455466f868f177e1e34049853f084200342f282891c224b6401140b181d2008405840838042020c07480b1897e04f406780e106ca0d9c8d180b9051206ea041c083039e008405b80e106ca16341b3800306d2035c07e81bb060a0be4082810b0a3215c436291a3016202cc34640d786ca02dc0cd858d06ce0a2406a80e50d1a12fc8d18183231600c2041c02106ca16341b3808301fa0a2406a80e50d1a02e425f813d01ce468a041c021016e03841b2858d06ce0d3c17f81e903761f4c023d0e7235d00860488021045a2d1a010c09106a2020c05b80030096011c2a380d7023606d4079802081af0da406b84bf0a3200f442c411b8122000c025836506ce135498140f386ca0d9c00183690472012c023846d0a8e13543078420810702dc1b28367000616241b480f306a20244112822704560074010804b008e035c26a854708ce1c2c041842081e70384101406f89aa012a02dc06f00b5039e159915481cb0d941b382bb057a1ad435991a2811728244d581571399019e1fd902e80ab0abc156843c809f000c194832b00e500ee1b3836908923a2c4f2402f9f962e7480c4001805e03247068000805f00040278001018200bc1bf80010286079c6f3803b0c76022c2c2921910ca226403380551ce203cc79c40679cd63ca40738f2c80ab00046c1839318c20e6438181a31cf21a4c63d82351ced00be000806700aa040401781510c76039202ac15100ce00bc000863b06ce046c2fb8ae500aa43fc881807f193e04cc09f816b0282073c145913f030104fe481814b0bd504ce0a3817e80ff1e9c03f402f8c7616e41b380011cbe04fc02a811b029e05fc0c0814903da0cbc01790f7234d00be00081330bee054c20687a70ae600bc58b41538266100420687a6829f0004012863b0b720d9c0008e5f027e01541458149833e16e41e98b4905e9051e000817d065208240ef8166827f00040d187c125ae0ac41948146823718746e3808a821b464c5a4811a81cb006c31c407f9b7a0e3201dc03b00cf4c44798403b807604fc072806700fe0e641cb8e7708763d3203fc10d064a1a5a033c10d00fe12d4314886510c212c460188351016447c1cc84891bf20dd41c484f107e6108c1f58067087639ba086c48b0922053a03fc4b50c520e5c03f8c03021a0322072cf451e36052479f83970c561cf44278857220603940c1840b0b4603242fe8d2707e60232072c00102ce073c0728e31039104fe09f81511e5504fe09f8f2f02a3013c000414995ca000209fc00115ca4bfc0a4813f0191052625a8629029201fc1c9809d029a4a8478c4149896a05241c9814d06f23cec1f984728293052479d815116e9052631484b50e0e39f203fc6d10d2a2194430880f1132219c1c1807f177500ee2dc80011cbe0a8457285f706ca0f34224803b1cd63ca40a48429149100ee1b283cd08923184524842900ce22cc79c8e6f0c622b6c245803b029f02f4064414987320e74796404f975216fc1af841d03ce013c3ad41478412183c2d840b7805602da0a0d25902d607941e9411b8236059a099cad5017104c61179280825f06740b3412d85564402092c26704da02aa08fc6330d562bec5ee87810d1a0f14486411da00e027481140e5961e039208dc3d3169249d2072c28b169103862fb8008818306842df40a3813a4022035c00b10d209f4165875d0fb2028c5b44063826602640fe405780ae012a013c2bf019e10f43a18027223a11842204027844e02140138205068a0cbc0f58075236e33a466d4039882a040a019c4ab19bd002e034803300d621a43d9803904b6002c0b680c10136018c16c811f05023b92031c06310d21d741b38279025d030618c800a80d700e4316803304b6002c140827680730614019803900160dfc13d806a807300cc12d800b033641fc18c8f1b0072416413f90670976) (ReplayFast.packedGroup 6 0x162412e8b630dde003c70a8740800722e416982d100520464083800d00962efc003853f000617141394003801a0d5c1d38003064100360068345002222e4169803c802313c40068119005200442b985390a76145444b82170026007c08c802919e20d6a009c00d002201a40e78423169e04e418482c11836004c914401180d2001c0068345069207ac00e82d30b720c241998293002218d457a4011868e0d14003827300810036003800d0062073c00481190052007c1408011025200641a8834f05f232a401381b9117205642458cd709e2040c19180690a3202dc0108b59023a10ac1ee881d10361dc48a2805d02ba01ec02483f308d246ec89185b3087d006600f8007001a00c40e78119005200bc128801901a209a466f82930916335c255857906b60fcc91280ef1a2100660038009003e00bc8cf8251001a17540e7811904e62d2c07e913d007608c400c808f007100665ab8281003e001c01880090032110c08183cb0a7600f405b82790b66003a00cc3f3000e00c40048573003a02dc0108b5900320d4c1ec402f8502007c0038009001a175401881190052225c8aa815919ae03440818b4b01fa09e4034803b045a08c422f84670b66003c05b801d8a3200f2007cb59001e00fa008c281000e002400681cf023200a4184810705820be416b84f10a2e02dc0238020801b00a400682ff026a04b407e80110261003644b800d094e05648aa81190052235409a80d105f20b5c08382df00760254081400d826a0032003c119005200bc8fb84f100d200bc00e83190056010c5df81e703c6013c28a853919be225c44a82b504e20a0c019813516860b0472a8ad3084600841be83dd104222bc0268021013a406c8118ea5000e062a027c043177e00bc027808700ae01a428c810302b2099416f80c31685010e017804f010e01a429d80430a3200b441980dc809f015c03481190052470402481e70a76013c2104057805e04640148089012a0122017c1190052015c01791c10092078c01e80590a76101c28c405980520464017804900ae47040f1803d0a76079c1498069084100be034805900ae00bc29d846b052610842df801f1c11016602b8bbf0076078c01e801f012e15cc02c4057803e015c03e868f009638240b3405781a209948aa404f805204640278c69020601560698cde809f1054024846f06f1013680786df202900ce01d801f023200a418488d5026e0d6c07e85730af20344134803280971a3c2358bbe808f2d640e587cb226600641ee4041912e128c8aa403fa05e3a94811840f205900ee08c8029009208bc5df402f805a00f2013c12322e632a405740238052014444b8cdf019e32a2006c29b0232111c0064021814640a200fc00304f10076001829a800f019c8144003800e027c001400f813a0072001c01f010a001c001800f00e604ec010400f803e008c04280e1001e009c0278b7e804f001c0708110804702140038003223a01d41978021805a03ea00fc00701c20da40158b5906ce1124103801d0032027401d401d86ce0da48049007085607ec4f2400f86ce000c1b4832f04ba01c42ea87db0885001e0678006801b000c7c54007801a03841b38369004e0074048808516b2001c0118183001e0066219842f2041003e018800f040e0d9c1b484490076292400c83f306da29ec00f9155021d007e00180a5009a4674668863b0cb61704023401994c2010458480a6801f081c1b3836908922d641b29019030e10bc4f2400786ce0da400e8085089200340708b5900620244049800f004e0d94003839300320f242ca8021003e0fcc02080a701520944245853f084212ac2e0863b0176196432d80fd0b620c2c2fe802f007e082c10c80471452012c4958ac312c20514152874905e21efa025c2071cb624ec04e8e8a808f253472d8a88807f020c5ac402f86ce0da42248b5906ca2714217802e8043073c01f80a701520944245805a803f00345df8020803b003c01380e106ca0d9c001801f003a011c0dd84d51fc5011e013800f003e00742d58047001a03841b280030b120da400385ad00d6012402580570232150c5a585e309561c4c290805480d7007400f8027001e16ac071804680ab0da40898dd7155e2acc49188f1044611741548c5e808f007400f800d01c20d942c6836700060da40038cdf015231940568047078a16b432e806b008a2d8c2908dd7155e2acc4918a93139a23c410e845d00a901ae001836900ae02342908dd714d62abc5598923152623c422a822300ab0aa42688c5c808f063c037400f804e03841b383690af21104023800f003e007466f84dd078e06ec5c28858808f021402a83c70032011a02ac36901c202140068b590062024401380550af20d940118183037602d42d785fd00d6122c25084db10b24554128919d177e0fcc59a8083a032061c6af406b840e15c41b2836919be02a4632851b008219bc6eb89ed14d62a4c529836d030d015607084e909ca008c00f8c6501221adc0dd4027804e015415982ab0746008a02ac02701c22f4c02a834722aa02b409e84db1b4d009e0708bd300aa009c035405586ce0da488e80550e8633a40e380be804f0d9415b8027062901ae0358023003e0acc04980a7015a150c081406b868e0e4c03582b3055a4554993406b801a03845ac803106ae0d941b3800306d2))) (q (ReplayFast.packedGroup 5 0xa40048001262a2b9400980e1030207b40e481cf002e053482d88b307e23ac200bc02907261ff41c28053081222ca00ac015005e00a200ac00915ca00540068018802b00542c2880f00122b941b28079013a005c141806c802f12cc56391cc802b16143ba801303f610cc5e18c7300c1004e1b2829b005e002400983df034200d45894013802e00a413a800905222b9401c801301923c6c79180811e39004e172931500360c7400a80131d723aec0408eb280270b94009401ba0be416c82c808120c100660138008802f0024572803e80270e741b5400f801a2d24097857c800f00f4018803b000e03040038e0d000e04341458e210286001c000800f00060434572800d0692005c591807f00c9003e003810d15ca00341458349068a003c009831d21fe2184881880b00360064014401b83022c8c03f8c9f03da1c8438081c88027001c009800f000218e40868ae5001a005c0868349004a2c8c080807f1752327c09f401790c2202c014807919ee1602009c007021a2b940068345003603d47118029095a2f0c000400d85ca00340cd4007803e02740a1801f00261ccc00d829103da04540198ae519ee00a400f80070006045c0784007a306073c0e487c70f96202c90c85c906e2001c5b7401395ca007c01181ed0006007400b8ee7230606840e781c90f96440c90c90ff0c5200dc0098d9320ed005e17284b1223e026c7c180171b263e0200bce7f1f0a3e1c0b780170051007682d9061003a43fc88181c9039e460c82f849101962b6c07c8028803f007c011d193005a2bb4011403f800601e200fc00315ca01e4833906500d241640018f7f03da464c016801f1e3603b4521403d80060f9201dc003006200ac03140298052413400180d88067026c019403980ee1f745fe80eb09d610541e8403380060312014c09b013a00a2017c3bd17d900a60018f7a804f00b48c9802387a602aa010c1fb239d007e0ff820101f90066572810d01fe04dc145917c800b01a400f8019000900361a3800c803b049c06f40198132002a00bc623002d004e06d80c68023000c031400f9b3e0432006c637051a0422003ce230249000e0078003001a012c5df91f1000d000e001800d177e056402f8007800622e417b803c800700340258bbf0232000c29d8103037e0844006804b177e000c29d8103000e31a402a4007801a2efc1f980070012000c28b80b7004213c41ed881b223e012c29d8103084219bc011848b06ea2fd2001c2810006003e006804b177e225c0ac853f0205000e05b88b905a60b440148119020e00340258bbf0d1e001c00491f90062000c1a68051003e08a405e863504f2) (q (ReplayFast.packedGroup 2 0x240038004801b0274005c00b00130044004800782aa00060038031000600ac031800100121f74254918304e20114057400184c200540048ae506ca00bc01480010032050c63a800d1166161487f880f226632b49a092e920ba008482d4001805e00540048ae52326004c086800f069221a43ae8585101e) (ReplayFast.packedGroup 0 0x800900160c1c005800d000a02640018e82800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40022 : (runProg 6 (evenMask 217) (s40022,get4 s40022 0) p40022).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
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
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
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
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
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
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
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
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h9 h21 h50 h51 h55 h66 h67 h70 h74 h75 h85 h89 h105 h111 h114 h115 h119
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u6 := (R u70 Z247 70)
  have u73 := (R u9 Z406 9)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u55 (R u49 (R u21 Z2694 21) 49) 55)
  have good : Claims4 f s40022 := ⟨⟨⟨⟨⟨⟨(R u65 Z29 65),Z3633,Z7552,(R u65 Z29 65)⟩,⟨Z1191,Z4440,Z1191,Z1191⟩,⟨(R Z1950 u6 6),Z5529,(R Z1950 u6 6),(R Z1950 u6 6)⟩,⟨(R u55 Z2843 55),(R Z6541 u105 105),(R u55 Z2843 55),(R u55 Z2843 55)⟩⟩,⟨⟨Z378,Z3825,(R Z7734 u105 105),Z378⟩,⟨(R Z1383 u11 11),Z4630,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨Z2095,Z5727,Z2095,Z2095⟩,⟨Z3032,Z6784,Z3032,Z3032⟩⟩,⟨⟨Z660,Z4054,Z660,Z660⟩,⟨(R u96 Z1557 96),Z4926,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2307,Z5862,Z2307,Z2307⟩,⟨Z3165,Z7092,Z3165,Z3165⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4230,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨Z1770,Z5332,Z1770,Z1770⟩,⟨(R u112 Z2485 112),Z6312,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3397,(R Z7438 u89 89),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3666,Z7597,(R (R Z190 u66 66) u67 67)⟩,⟨(R u32 Z1219 32),Z4498,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1971,Z5563,Z1971,Z1971⟩,⟨(R u49 Z2898 49),Z6584,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u74 Z498 74),Z3861,Z7775,(R u74 Z498 74)⟩,⟨(R u32 Z1425 32),Z4678,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u74 Z2178 74),Z5759,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3067,Z6809,Z3067,Z3067⟩⟩,⟨⟨(R u70 Z706 70),Z4102,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u96 Z1599 96),Z5083,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R (R Z2347 u105 105) u111 111),Z5946,(R (R Z2347 u105 105) u111 111),(R (R Z2347 u105 105) u111 111)⟩,⟨Z3207,(R Z7125 u89 89),Z3207,Z3207⟩⟩,⟨⟨Z1018,Z4278,Z1018,Z1018⟩,⟨Z1837,Z5381,Z1837,Z1837⟩,⟨(R (R Z2650 u50 50) u51 51),Z6363,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3463,Z7458,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u70 Z288 70),Z3716,(R Z7691 u89 89),(R u70 Z288 70)⟩,⟨(R u9 Z1260 9),Z4550,(R u9 Z1260 9),(R u9 Z1260 9)⟩,⟨(R (R Z2024 u111 111) u119 119),Z5616,(R (R Z2024 u111 111) u119 119),(R (R Z2024 u111 111) u119 119)⟩,⟨Z2956,(R Z6642 u105 105),Z2956,Z2956⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z3879,Z7803,(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨Z1466,Z4722,Z1466,Z1466⟩,⟨(R u75 Z2235 75),Z5788,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3101,Z6840,Z3101,Z3101⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4146,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1639 32),Z5186,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2386 112),Z6012,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R (R Z3262 u111 111) u119 119),(R Z7153 u105 105),(R (R Z3262 u111 111) u119 119),(R (R Z3262 u111 111) u119 119)⟩⟩,⟨⟨Z1040,Z4330,Z1040,Z1040⟩,⟨Z1858,Z5415,Z1858,Z1858⟩,⟨Z2734,(R Z6408 u89 89),Z2734,Z2734⟩,⟨Z3512,Z7486,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3767,(R Z7710 u89 89),(R (R Z326 u3 3) u5 5)⟩,⟨(R Z1330 u10 10),Z4592,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u112 Z2061 112),Z5681,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2996 u114 114),Z6712,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R u9 Z619 9),Z4002,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨Z1519,Z4848,Z1519,Z1519⟩,⟨(R u112 Z2275 112),Z5825,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3131 u53 53),Z7068,(R Z3131 u53 53),(R Z3131 u53 53)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4184,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1657 96),Z5280,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2456 48),Z6140,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3333,Z7406,Z3333,Z3333⟩⟩,⟨⟨(R u70 Z1137 70),Z4386,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1900,Z5478,Z1900,Z1900⟩,⟨Z2780,(R Z6500 u89 89),Z2780,Z2780⟩,⟨Z3572,(R Z7521 u89 89),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3642,(R Z7580 u89 89),Z158⟩,⟨(R (R Z1198 u85 85) u119 119),Z4452,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z1956,Z5538,Z1956,Z1956⟩,⟨Z2853,Z6548,Z2853,Z2853⟩⟩,⟨⟨(R u70 Z383 70),Z3830,(R Z7749 u105 105),(R u70 Z383 70)⟩,⟨(R u75 Z1396 75),Z4644,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R Z2104 u33 33),Z5733,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R Z3046 u115 115),Z6790,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R Z667 u73 73),Z4064,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1561 96),Z5001,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2313,Z5867,Z2313,Z2313⟩,⟨Z3179,Z7099,Z3179,Z3179⟩⟩,⟨⟨Z992,Z4238,Z992,Z992⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5339,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2516 113),(R Z6322 u105 105),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3434,(R Z7443 u89 89),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z3672,(R Z7605 u105 105),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u96 Z1235 96),Z4512,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u55 Z1989 55),Z5573,(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨(R u49 Z2907 49),(R Z6602 u105 105),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z3866,(R Z7780 u105 105),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u32 Z1432 32),Z4690,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u74 Z2182 74),Z5767,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3078,Z6815,Z3078,Z3078⟩⟩,⟨⟨Z724,Z4114,Z724,Z724⟩,⟨(R u96 Z1603 96),Z5143,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2351 48),Z5973,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u55 Z3222 55),Z7129,(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨Z1023,Z4294,Z1023,Z1023⟩,⟨Z1844,Z5389,Z1844,Z1844⟩,⟨Z2672,Z6370,Z2672,Z2672⟩,⟨Z3488,Z7465,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u70 (R Z295 u66 66) 70),Z3735,(R Z7696 u89 89),(R u70 (R Z295 u66 66) 70)⟩,⟨Z1267,Z4560,Z1267,Z1267⟩,⟨(R (R Z2029 u111 111) u119 119),Z5643,(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,⟨Z2965,(R Z6650 u105 105),Z2965,Z2965⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z3883,(R Z7820 u105 105),(R (R Z588 u10 10) u11 11)⟩,⟨(R u21 Z1483 21),Z4730,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u48 Z2247 48),Z5800,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3106,Z6850,Z3106,Z3106⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4156,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1645 96),Z5192,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2390 112),Z6026,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7158,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z4346,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z1865,Z5423,Z1865,Z1865⟩,⟨Z2754,Z6420,Z2754,Z2754⟩,⟨Z3521,Z7491,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z336,Z3774,(R (R Z7715 u89 89) u105 105),Z336⟩,⟨(R u74 Z1349 74),Z4602,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u112 Z2070 112),Z5694,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3000,(R Z6737 u89 89),Z3000,Z3000⟩⟩,⟨⟨(R u9 Z625 9),Z4018,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u32 Z1523 32),Z4867,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2285 112),Z5832,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3135,Z7074,Z3135,Z3135⟩⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z4198,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5288,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2462 48),Z6152,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3341,(R Z7412 u89 89),Z3341,Z3341⟩⟩,⟨⟨(R u70 Z1141 70),Z4398,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨Z1913,Z5487,Z1913,Z1913⟩,⟨(R Z2785 u114 114),(R (R Z6506 u89 89) u105 105),(R Z2785 u114 114),(R Z2785 u114 114)⟩,⟨Z3593,Z7529,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3651,(R Z7585 u89 89),(R (R Z164 u2 2) u3 3)⟩,⟨(R u32 Z1203 32),Z4466,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u70 Z1960 70),Z5547,(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨Z2882,Z6568,Z2882,Z2882⟩⟩,⟨⟨(R u70 Z391 70),Z3847,Z7757,(R u70 Z391 70)⟩,⟨(R u75 Z1406 75),Z4654,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2144,Z5746,Z2144,Z2144⟩,⟨(R Z3051 u115 115),Z6797,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R (R Z693 u6 6) u10 10),Z4074,(R (R Z693 u6 6) u10 10),(R (R Z693 u6 6) u10 10)⟩,⟨(R u32 Z1575 32),Z5047,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2319,Z5871,Z2319,Z2319⟩,⟨Z3184,Z7105,Z3184,Z3184⟩⟩,⟨⟨Z997,Z4250,Z997,Z997⟩,⟨(R (R Z1817 u67 67) u115 115),Z5362,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u113 Z2520 113),Z6332,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3451,Z7448,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3680,(R Z7615 u105 105),(R u65 Z238 65)⟩,⟨(R u96 Z1242 96),Z4526,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u55 Z1994 55),Z5580,(R u55 Z1994 55),(R u55 Z1994 55)⟩,⟨(R u49 Z2913 49),Z6612,(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩,⟨⟨(R u75 Z544 75),Z3871,Z7785,(R u75 Z544 75)⟩,⟨(R u96 Z1446 96),Z4698,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2200,Z5778,Z2200,Z2200⟩,⟨Z3086,(R Z6831 u89 89),Z3086,Z3086⟩⟩,⟨⟨Z748,Z4124,Z748,Z748⟩,⟨(R u96 Z1607 96),Z5160,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2361 48),Z5996,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u55 Z3226 55),(R Z7138 u105 105),(R u55 Z3226 55),(R u55 Z3226 55)⟩⟩,⟨⟨Z1029,Z4302,Z1029,Z1029⟩,⟨Z1848,Z5404,Z1848,Z1848⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z6376 u105 105),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3495,(R Z7471 u105 105),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z300,Z3758,(R Z7700 u89 89),Z300⟩,⟨Z1307,Z4570,Z1307,Z1307⟩,⟨(R u48 Z2039 48),Z5652,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2973,Z6668,Z2973,Z2973⟩⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z3974,(R Z7825 u105 105),(R u75 (R u74 Z594 74) 75)⟩,⟨Z1502,Z4736,Z1502,Z1502⟩,⟨(R u48 Z2254 48),Z5808,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3112,(R Z6864 u105 105),Z3112,Z3112⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4164,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u96 Z1649 96),Z5217,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2404 48),Z6115,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7166,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u21 Z1096 21),Z4358,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1869,Z5439,Z1869,Z1869⟩,⟨(R (R Z2759 u50 50) u53 53),Z6432,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3531,(R Z7512 u89 89),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z346,Z3800,(R Z7720 u89 89),Z346⟩,⟨(R u74 Z1353 74),Z4614,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u112 Z2076 112),Z5704,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3011,(R Z6741 u105 105),Z3011,Z3011⟩⟩,⟨⟨Z634,Z4032,Z634,Z634⟩,⟨(R u32 Z1533 32),Z4899,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2295,Z5837,Z2295,Z2295⟩,⟨Z3153,Z7081,Z3153,Z3153⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4212,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5303,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2477 112),Z6293,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3384,Z7417,Z3384,Z3384⟩⟩,⟨⟨(R u21 Z1159 21),Z4410,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z1923,Z5502,Z1923,Z1923⟩,⟨(R u55 Z2797 55),(R Z6524 u89 89),(R u55 Z2797 55),(R u55 Z2797 55)⟩,⟨Z3614,Z7537,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨Z186,Z3660,Z7589,Z186⟩,⟨(R u32 Z1212 32),Z4482,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1967,Z5557,Z1967,Z1967⟩,⟨(R Z2891 u119 119),(R Z6574 u105 105),(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z3855,Z7770,(R u9 (R u1 Z423 1) 9)⟩,⟨(R u32 Z1418 32),Z4666,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R Z2159 u10 10),Z5751,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3056,Z6803,Z3056,Z3056⟩⟩,⟨⟨(R u74 (R u70 Z702 70) 74),Z4086,(R u74 (R u70 Z702 70) 74),(R u74 (R u70 Z702 70) 74)⟩,⟨(R u32 Z1579 32),Z5058,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R (R Z2342 u105 105) u111 111),Z5922,(R (R Z2342 u105 105) u111 111),(R (R Z2342 u105 105) u111 111)⟩,⟨Z3192,(R Z7120 u89 89),Z3192,Z3192⟩⟩,⟨⟨Z1014,Z4266,Z1014,Z1014⟩,⟨Z1822,Z5373,Z1822,Z1822⟩,⟨Z2646,Z6348,Z2646,Z2646⟩,⟨Z3456,Z7453,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u70 Z281 70),Z3708,Z7621,(R u70 Z281 70)⟩,⟨Z1250,Z4538,Z1250,Z1250⟩,⟨Z2004,Z5586,Z2004,Z2004⟩,⟨(R (R Z2942 u89 89) u105 105),(R Z6630 u105 105),(R (R Z2942 u89 89) u105 105),(R (R Z2942 u89 89) u105 105)⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z3875,(R Z7798 u105 105),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u96 Z1456 96),Z4710,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2214 u11 11),Z5784,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3093,(R Z6836 u89 89),Z3093,Z3093⟩⟩,⟨⟨Z764,Z4134,Z764,Z764⟩,⟨(R u32 Z1631 32),Z5182,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2375 112),(R Z6002 u105 105),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3250,(R Z7145 u105 105),Z3250,Z3250⟩⟩,⟨⟨Z1036,Z4314,Z1036,Z1036⟩,⟨Z1853,Z5411,Z1853,Z1853⟩,⟨(R u113 Z2712 113),Z6392,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3501,Z7478,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z320,Z3762,(R (R Z7705 u89 89) u105 105),Z320⟩,⟨Z1316,Z4582,Z1316,Z1316⟩,⟨(R u48 Z2047 48),Z5668,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2988,Z6688,Z2988,Z2988⟩⟩,⟨⟨(R u75 Z601 75),Z3986,(R Z7832 u105 105),(R u75 Z601 75)⟩,⟨(R Z1515 u89 89),Z4768,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2261 48),Z5813,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3121,Z6869,Z3121,Z3121⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z4172,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R u96 Z1653 96),Z5263,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2408 48),(R Z6127 u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3322,Z7402,Z3322,Z3322⟩⟩,⟨⟨(R u21 Z1104 21),Z4370,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5464,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2770,(R Z6494 u89 89),Z2770,Z2770⟩,⟨Z3561,(R Z7516 u89 89),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R Z352 u67 67),Z3820,(R Z7726 u89 89),(R Z352 u67 67)⟩,⟨Z1369,Z4622,Z1369,Z1369⟩,⟨(R u9 Z2087 9),Z5715,(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨(R Z3021 u51 51),Z6747,(R Z3021 u51 51),(R Z3021 u51 51)⟩⟩,⟨⟨Z648,Z4044,Z648,Z648⟩,⟨(R u96 Z1547 96),Z4904,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2303,Z5851,Z2303,Z2303⟩,⟨Z3157,Z7087,Z3157,Z3157⟩⟩,⟨⟨Z967,Z4220,Z967,Z967⟩,⟨(R (R Z1761 u66 66) u114 114),Z5308,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u112 Z2481 112),(R Z6307 u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3392,(R Z7434 u89 89),Z3392,Z3392⟩⟩,⟨⟨(R u55 (R u21 Z1163 21) 55),Z4426,(R u55 (R u21 Z1163 21) 55),(R u55 (R u21 Z1163 21) 55)⟩,⟨Z1929,Z5508,Z1929,Z1929⟩,⟨(R u55 (R (R Z2810 u51 51) u53 53) 55),Z6533,(R u55 (R (R Z2810 u51 51) u53 53) 55),(R u55 (R (R Z2810 u51 51) u53 53) 55)⟩,⟨Z3618,(R Z7547 u105 105),Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3635,Z7555,(R u65 Z30 65)⟩,⟨(R Z1195 u85 85),Z4442,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1951,Z5531,Z1951,Z1951⟩,⟨(R u55 Z2846 55),(R Z6542 u105 105),(R u55 Z2846 55),(R u55 Z2846 55)⟩⟩,⟨⟨(R Z379 u6 6),Z3827,Z7735,(R Z379 u6 6)⟩,⟨(R Z1385 u11 11),Z4634,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R u9 Z2096 9),Z5728,(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨Z3035,(R Z6786 u105 105),Z3035,Z3035⟩⟩,⟨⟨Z664,Z4056,Z664,Z664⟩,⟨(R u96 Z1558 96),Z4932,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2309,Z5863,Z2309,Z2309⟩,⟨Z3166,(R Z7096 u89 89),Z3166,Z3166⟩⟩,⟨⟨Z989,Z4232,Z989,Z989⟩,⟨(R (R Z1786 u33 33) u51 51),Z5334,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 (R Z2487 u111 111) 112),Z6316,(R u112 (R Z2487 u111 111) 112),(R u112 (R Z2487 u111 111) 112)⟩,⟨Z3399,(R Z7439 u89 89),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3668,(R Z7598 u105 105),(R (R Z191 u66 66) u67 67)⟩,⟨(R u32 Z1221 32),Z4502,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1977,Z5564,Z1977,Z1977⟩,⟨(R u49 Z2901 49),Z6592,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u74 Z501 74),Z3862,(R Z7776 u105 105),(R u74 Z501 74)⟩,⟨(R u32 Z1426 32),Z4682,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2179,Z5760,Z2179,Z2179⟩,⟨Z3074,Z6810,Z3074,Z3074⟩⟩,⟨⟨(R u74 (R u70 Z714 70) 74),Z4104,(R u74 (R u70 Z714 70) 74),(R u74 (R u70 Z714 70) 74)⟩,⟨(R u96 Z1600 96),Z5087,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2348,Z5950,Z2348,Z2348⟩,⟨Z3208,(R Z7126 u89 89),Z3208,Z3208⟩⟩,⟨⟨Z1019,Z4282,Z1019,Z1019⟩,⟨Z1838,Z5383,Z1838,Z1838⟩,⟨(R (R Z2651 u50 50) u51 51),Z6365,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3464,Z7459,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u70 Z289 70),Z3718,(R Z7692 u89 89),(R u70 Z289 70)⟩,⟨Z1261,Z4554,Z1261,Z1261⟩,⟨(R Z2025 u111 111),Z5624,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z2958,(R Z6644 u105 105),Z2958,Z2958⟩⟩,⟨⟨Z565,Z3880,Z7810,Z565⟩,⟨(R u21 Z1477 21),Z4724,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R (R Z2236 u105 105) u111 111),Z5792,(R (R Z2236 u105 105) u111 111),(R (R Z2236 u105 105) u111 111)⟩,⟨Z3103,(R Z6841 u105 105),Z3103,Z3103⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4150,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1642 32),Z5188,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2387 112),Z6020,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3264,(R Z7155 u105 105),Z3264,Z3264⟩⟩,⟨⟨Z1041,Z4338,Z1041,Z1041⟩,⟨Z1860,Z5416,Z1860,Z1860⟩,⟨Z2748,Z6412,Z2748,Z2748⟩,⟨Z3515,Z7487,Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z328,Z3769,(R Z7711 u89 89),Z328⟩,⟨(R Z1333 u10 10),Z4594,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u112 Z2064 112),Z5684,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2997 u114 114),Z6733,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z621,Z4006,Z621,Z621⟩,⟨(R u32 Z1520 32),Z4854,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2279 112),Z5827,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3132,Z7069,Z3132,Z3132⟩⟩,⟨⟨(R (R Z909 u2 2) u50 50),Z4186,(R (R Z909 u2 2) u50 50),(R (R Z909 u2 2) u50 50)⟩,⟨(R u96 Z1658 96),Z5283,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2457 48),(R Z6142 u105 105),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3335,Z7408,Z3335,Z3335⟩⟩,⟨⟨(R u70 Z1138 70),Z4390,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z1905,Z5480,Z1905,Z1905⟩,⟨(R Z2781 u114 114),(R Z6501 u89 89),(R Z2781 u114 114),(R Z2781 u114 114)⟩,⟨Z3578,Z7522,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3644,(R (R Z7581 u89 89) u105 105),Z159⟩,⟨(R Z1199 u119 119),Z4454,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u70 Z1957 70),Z5540,(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨Z2866,Z6552,Z2866,Z2866⟩⟩,⟨⟨Z385,Z3831,(R Z7751 u105 105),Z385⟩,⟨(R u75 Z1403 75),Z4646,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2136,Z5743,Z2136,Z2136⟩,⟨(R Z3047 u115 115),Z6793,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R Z669 u73 73),Z4066,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨Z1572,Z5007,Z1572,Z1572⟩,⟨Z2314,Z5868,Z2314,Z2314⟩,⟨Z3180,(R Z7100 u105 105),Z3180,Z3180⟩⟩,⟨⟨Z993,Z4242,Z993,Z993⟩,⟨Z1796,Z5353,Z1796,Z1796⟩,⟨(R u113 Z2517 113),(R Z6323 u105 105),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3436,Z7444,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z3674,Z7611,(R u70 (R u65 Z227 65) 70)⟩,⟨(R u96 Z1236 96),Z4514,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1990,Z5574,Z1990,Z1990⟩,⟨(R u49 Z2908 49),(R Z6604 u105 105),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z3868,(R Z7781 u105 105),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u96 Z1440 96),Z4692,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2183 u105 105),Z5773,(R Z2183 u105 105),(R Z2183 u105 105)⟩,⟨Z3080,Z6816,Z3080,Z3080⟩⟩,⟨⟨Z738,Z4116,Z738,Z738⟩,⟨(R u96 Z1604 96),Z5146,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2352 48),Z5976,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3223,(R Z7130 u105 105),Z3223,Z3223⟩⟩,⟨⟨Z1024,Z4296,Z1024,Z1024⟩,⟨Z1845,Z5396,Z1845,Z1845⟩,⟨Z2673,Z6372,Z2673,Z2673⟩,⟨Z3489,Z7467,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u70 (R Z296 u66 66) 70),Z3737,(R Z7697 u89 89),(R u70 (R Z296 u66 66) 70)⟩,⟨(R u9 Z1270 9),Z4562,(R u9 Z1270 9),(R u9 Z1270 9)⟩,⟨Z2030,Z5647,Z2030,Z2030⟩,⟨(R Z2967 u50 50),(R Z6652 u105 105),(R Z2967 u50 50),(R Z2967 u50 50)⟩⟩,⟨⟨(R Z590 u11 11),Z3884,(R Z7821 u105 105),(R Z590 u11 11)⟩,⟨(R u21 Z1484 21),Z4732,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u48 Z2248 48),Z5801,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3108,(R Z6856 u105 105),Z3108,Z3108⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4158,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1646 96),Z5198,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2399,Z6028,Z2399,Z2399⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7160,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z4350,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z1866,Z5427,Z1866,Z1866⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z6422 u105 105),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,⟨Z3524,Z7493,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z340,Z3793,(R (R Z7716 u89 89) u105 105),Z340⟩,⟨(R u74 Z1350 74),Z4604,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u112 Z2071 112),Z5697,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3005,Z6738,Z3005,Z3005⟩⟩,⟨⟨Z628,Z4022,Z628,Z628⟩,⟨(R u32 Z1530 32),Z4875,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2286 112),Z5833,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3141,(R Z7075 u105 105),Z3141,Z3141⟩⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z4202,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨Z1712,Z5291,Z1712,Z1712⟩,⟨(R u48 Z2465 48),Z6160,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3352,Z7413,Z3352,Z3352⟩⟩,⟨⟨(R Z1143 u85 85),Z4402,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1918,Z5493,Z1918,Z1918⟩,⟨(R Z2786 u114 114),(R (R Z6508 u89 89) u105 105),(R Z2786 u114 114),(R Z2786 u114 114)⟩,⟨Z3594,Z7531,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3654,(R Z7586 u89 89),(R (R Z165 u2 2) u3 3)⟩,⟨(R u32 Z1206 32),Z4470,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1962,Z5548,Z1962,Z1962⟩,⟨Z2885,Z6570,Z2885,Z2885⟩⟩,⟨⟨(R u70 Z392 70),Z3849,Z7767,(R u70 Z392 70)⟩,⟨(R Z1408 u89 89),Z4656,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2150,Z5747,Z2150,Z2150⟩,⟨Z3052,Z6798,Z3052,Z3052⟩⟩,⟨⟨(R Z694 u10 10),Z4078,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1576 32),Z5053,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2329,Z5872,Z2329,Z2329⟩,⟨Z3189,Z7106,Z3189,Z3189⟩⟩,⟨⟨Z999,Z4254,Z999,Z999⟩,⟨Z1818,Z5368,Z1818,Z1818⟩,⟨(R (R (R u113 Z2521 113) u114 114) u115 115),Z6340,(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R u113 Z2521 113) u114 114) u115 115)⟩,⟨Z3452,Z7450,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3701,(R Z7616 u105 105),(R u70 Z275 70)⟩,⟨(R u96 Z1244 96),Z4530,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u55 Z1996 55),Z5581,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨(R u113 Z2921 113),Z6620,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u75 Z545 75),Z3872,Z7790,(R u75 Z545 75)⟩,⟨(R u96 Z1450 96),Z4700,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2201,Z5781,Z2201,Z2201⟩,⟨Z3087,(R (R Z6832 u89 89) u105 105),Z3087,Z3087⟩⟩,⟨⟨(R Z749 u11 11),Z4126,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u96 Z1608 96),Z5163,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2362 48),Z5998,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u55 Z3228 55),Z7139,(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨Z1031,Z4306,Z1031,Z1031⟩,⟨Z1850,Z5405,Z1850,Z1850⟩,⟨(R (R Z2677 u114 114) u115 115),Z6377,(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,⟨Z3496,(R Z7472 u105 105),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z308,Z3759,(R Z7702 u89 89),Z308⟩,⟨Z1309,Z4572,Z1309,Z1309⟩,⟨(R u48 Z2041 48),Z5658,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2982,Z6672,Z2982,Z2982⟩⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z3976,(R Z7826 u105 105),(R u75 (R u74 Z595 74) 75)⟩,⟨Z1508,Z4737,Z1508,Z1508⟩,⟨(R u48 Z2255 48),Z5809,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3115,(R Z6866 u105 105),Z3115,Z3115⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4166,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u96 Z1650 96),Z5227,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2405 48),Z6118,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7171,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u21 Z1099 21),Z4362,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1870,Z5453,Z1870,Z1870⟩,⟨Z2762,Z6440,Z2762,Z2762⟩,⟨Z3533,(R Z7513 u89 89),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R Z347 u67 67),Z3810,(R Z7721 u89 89),(R Z347 u67 67)⟩,⟨(R Z1355 u89 89),Z4616,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2079,Z5706,Z2079,Z2079⟩,⟨Z3012,Z6742,Z3012,Z3012⟩⟩,⟨⟨(R u9 Z637 9),Z4034,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u32 Z1534 32),Z4900,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2300,Z5842,Z2300,Z2300⟩,⟨Z3154,Z7082,Z3154,Z3154⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4214,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5304,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2478 112),Z6300,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3385,Z7418,Z3385,Z3385⟩⟩,⟨⟨(R u21 Z1160 21),Z4414,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1924,Z5503,Z1924,Z1924⟩,⟨(R u55 Z2807 55),(R Z6528 u89 89),(R u55 Z2807 55),(R u55 Z2807 55)⟩,⟨Z3615,(R Z7539 u105 105),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨Z187,Z3661,(R Z7590 u105 105),Z187⟩,⟨(R u32 Z1215 32),Z4486,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u70 Z1968 70),Z5558,(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨Z2892,(R Z6575 u105 105),Z2892,Z2892⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z3858,Z7771,(R u9 (R u1 Z424 1) 9)⟩,⟨(R u32 Z1419 32),Z4668,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2162 u10 10),Z5752,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3060,Z6804,Z3060,Z3060⟩⟩,⟨⟨(R u74 Z703 74),Z4090,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u32 Z1580 32),Z5062,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R (R Z2343 u105 105) u111 111),(R Z5926 u105 105),(R (R Z2343 u105 105) u111 111),(R (R Z2343 u105 105) u111 111)⟩,⟨Z3193,(R (R Z7121 u89 89) u105 105),Z3193,Z3193⟩⟩,⟨⟨Z1015,Z4270,Z1015,Z1015⟩,⟨Z1824,Z5374,Z1824,Z1824⟩,⟨Z2647,Z6352,Z2647,Z2647⟩,⟨Z3458,(R Z7454 u105 105),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u70 Z282 70),Z3710,(R Z7688 u89 89),(R u70 Z282 70)⟩,⟨Z1255,Z4542,Z1255,Z1255⟩,⟨Z2007,Z5597,Z2007,Z2007⟩,⟨Z2946,(R Z6632 u105 105),Z2946,Z2946⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z3876,(R Z7800 u105 105),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u96 Z1457 96),Z4714,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2223,Z5785,Z2223,Z2223⟩,⟨Z3094,(R Z6837 u89 89),Z3094,Z3094⟩⟩,⟨⟨(R u75 Z767 75),Z4136,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u32 Z1632 32),Z5183,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2376 112),(R Z6003 u105 105),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R (R Z3258 u111 111) u119 119),Z7146,(R (R Z3258 u111 111) u119 119),(R (R Z3258 u111 111) u119 119)⟩⟩,⟨⟨Z1037,Z4318,Z1037,Z1037⟩,⟨Z1854,Z5412,Z1854,Z1854⟩,⟨(R u113 Z2713 113),Z6396,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3505,Z7480,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z3763,(R Z7706 u89 89),(R (R Z321 u3 3) u5 5)⟩,⟨Z1322,Z4584,Z1322,Z1322⟩,⟨(R u48 Z2048 48),Z5669,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2991,Z6704,Z2991,Z2991⟩⟩,⟨⟨(R u74 Z605 74),Z3990,Z7836,(R u74 Z605 74)⟩,⟨(R Z1516 u85 85),Z4779,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2269 112),Z5814,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3124,Z6871,Z3124,Z3124⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4174,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1654 96),Z5266,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2409 48),Z6130,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3326,Z7403,Z3326,Z3326⟩⟩,⟨⟨(R Z1121 u6 6),Z4374,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5471,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2774,(R Z6496 u89 89),Z2774,Z2774⟩,⟨Z3564,(R Z7517 u89 89),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z353,Z3821,(R Z7730 u89 89),Z353⟩,⟨Z1371,Z4624,Z1371,Z1371⟩,⟨Z2089,Z5716,Z2089,Z2089⟩,⟨(R Z3023 u51 51),Z6779,(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨Z654,Z4046,Z654,Z654⟩,⟨(R u96 Z1548 96),Z4916,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2304,Z5852,Z2304,Z2304⟩,⟨Z3158,(R Z7088 u105 105),Z3158,Z3158⟩⟩,⟨⟨(R Z983 u67 67),Z4222,(R Z983 u67 67),(R Z983 u67 67)⟩,⟨(R (R Z1762 u66 66) u114 114),Z5311,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u112 Z2482 112),(R Z6308 u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3393,(R Z7435 u89 89),Z3393,Z3393⟩⟩,⟨⟨(R u55 (R u21 Z1164 21) 55),Z4430,(R u55 (R u21 Z1164 21) 55),(R u55 (R u21 Z1164 21) 55)⟩,⟨Z1930,Z5514,Z1930,Z1930⟩,⟨(R u55 (R (R Z2813 u51 51) u53 53) 55),Z6535,(R u55 (R (R Z2813 u51 51) u53 53) 55),(R u55 (R (R Z2813 u51 51) u53 53) 55)⟩,⟨Z3619,(R Z7549 u105 105),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),Z3639,(R Z7578 u89 89),(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73)⟩,⟨(R (R Z1196 u85 85) u119 119),Z4446,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨Z1953,Z5534,Z1953,Z1953⟩,⟨(R u55 Z2847 55),(R Z6543 u105 105),(R u55 Z2847 55),(R u55 Z2847 55)⟩⟩,⟨⟨(R u70 Z380 70),Z3828,(R Z7741 u105 105),(R u70 Z380 70)⟩,⟨(R u75 Z1394 75),Z4638,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u9 Z2099 9),Z5730,(R u9 Z2099 9),(R u9 Z2099 9)⟩,⟨Z3041,Z6787,Z3041,Z3041⟩⟩,⟨⟨(R Z665 u73 73),Z4058,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1559 96),Z4945,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2311,Z5864,Z2311,Z2311⟩,⟨Z3167,Z7097,Z3167,Z3167⟩⟩,⟨⟨Z990,Z4234,Z990,Z990⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5336,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),Z6320,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53)⟩,⟨Z3432,(R Z7441 u89 89),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3670,Z7599,(R Z192 u67 67)⟩,⟨(R u96 Z1229 96),Z4506,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1978,Z5565,Z1978,Z1978⟩,⟨(R u49 Z2902 49),Z6596,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u74 Z504 74),Z3863,(R Z7777 u105 105),(R u74 Z504 74)⟩,⟨(R u32 Z1430 32),Z4686,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u74 Z2180 74),Z5764,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3075,(R Z6811 u105 105),Z3075,Z3075⟩⟩,⟨⟨(R u74 (R u70 Z715 70) 74),Z4106,(R u74 (R u70 Z715 70) 74),(R u74 (R u70 Z715 70) 74)⟩,⟨(R u96 Z1601 96),Z5101,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2349 48),Z5958,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3210,(R Z7127 u89 89),Z3210,Z3210⟩⟩,⟨⟨Z1021,Z4286,Z1021,Z1021⟩,⟨Z1840,Z5385,Z1840,Z1840⟩,⟨(R (R Z2652 u50 50) u51 51),Z6367,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3465,Z7460,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u70 Z293 70),Z3719,(R Z7694 u89 89),(R u70 Z293 70)⟩,⟨(R u9 Z1264 9),Z4556,(R u9 Z1264 9),(R u9 Z1264 9)⟩,⟨(R (R Z2027 u111 111) u119 119),Z5637,(R (R Z2027 u111 111) u119 119),(R (R Z2027 u111 111) u119 119)⟩,⟨Z2959,(R Z6646 u105 105),Z2959,Z2959⟩⟩,⟨⟨(R (R Z586 u10 10) u11 11),Z3881,Z7811,(R (R Z586 u10 10) u11 11)⟩,⟨(R u21 Z1480 21),Z4726,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2242,Z5794,Z2242,Z2242⟩,⟨Z3104,Z6842,Z3104,Z3104⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4152,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1643 96),Z5189,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2388 112),Z6022,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7156 u105 105),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u21 Z1044 21),Z4340,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1863,Z5417,Z1863,Z1863⟩,⟨Z2749,Z6416,Z2749,Z2749⟩,⟨Z3517,Z7488,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z334,Z3771,(R (R Z7712 u89 89) u105 105),Z334⟩,⟨(R u74 Z1347 74),Z4598,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u112 Z2065 112),Z5686,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2998 u114 114),Z6734,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z622,Z4010,Z622,Z622⟩,⟨(R u32 Z1521 32),Z4858,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2280 112),Z5830,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3133,(R Z7071 u89 89),Z3133,Z3133⟩⟩,⟨⟨Z920,Z4190,Z920,Z920⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5284,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2458 48),(R Z6144 u105 105),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3337,Z7409,Z3337,Z3337⟩⟩,⟨⟨Z1139,Z4392,Z1139,Z1139⟩,⟨Z1906,Z5484,Z1906,Z1906⟩,⟨(R Z2782 u114 114),(R Z6503 u89 89),(R Z2782 u114 114),(R Z2782 u114 114)⟩,⟨Z3589,(R Z7524 u105 105),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3645,(R Z7582 u89 89),Z160⟩,⟨(R (R Z1200 u85 85) u119 119),Z4458,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨Z1958,Z5541,Z1958,Z1958⟩,⟨Z2878,Z6560,Z2878,Z2878⟩⟩,⟨⟨Z386,Z3832,(R Z7752 u105 105),Z386⟩,⟨Z1404,Z4650,Z1404,Z1404⟩,⟨Z2138,Z5744,Z2138,Z2138⟩,⟨(R Z3049 u115 115),(R Z6795 u89 89),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R Z670 u73 73),Z4068,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u32 Z1573 32),Z5028,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2315,Z5869,Z2315,Z2315⟩,⟨Z3181,Z7101,Z3181,Z3181⟩⟩,⟨⟨Z995,Z4246,Z995,Z995⟩,⟨(R (R Z1814 u67 67) u115 115),Z5359,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u113 Z2518 113),(R Z6324 u105 105),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3437,(R Z7446 u105 105),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3675,(R Z7612 u105 105),(R u65 Z231 65)⟩,⟨(R u96 Z1238 96),Z4518,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u55 Z1991 55),Z5576,(R u55 Z1991 55),(R u55 Z1991 55)⟩,⟨(R u49 Z2910 49),Z6606,(R u49 Z2910 49),(R u49 Z2910 49)⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z3869,Z7782,(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u96 Z1444 96),Z4694,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2189,Z5775,Z2189,Z2189⟩,⟨Z3081,(R Z6829 u89 89),Z3081,Z3081⟩⟩,⟨⟨Z740,Z4118,Z740,Z740⟩,⟨(R u96 Z1605 96),Z5147,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2359 48),Z5980,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3224,Z7131,Z3224,Z3224⟩⟩,⟨⟨Z1025,Z4298,Z1025,Z1025⟩,⟨Z1846,Z5398,Z1846,Z1846⟩,⟨Z2674,(R Z6373 u105 105),Z2674,Z2674⟩,⟨Z3491,(R Z7468 u105 105),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u70 (R Z298 u66 66) 70),Z3741,(R (R Z7698 u89 89) u105 105),(R u70 (R Z298 u66 66) 70)⟩,⟨(R u9 Z1273 9),Z4566,(R u9 Z1273 9),(R u9 Z1273 9)⟩,⟨(R u48 Z2032 48),Z5649,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2968 u50 50),Z6656,(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨(R Z591 u10 10),Z3885,(R Z7822 u105 105),(R Z591 u10 10)⟩,⟨(R u21 Z1486 21),Z4733,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u48 Z2249 48),Z5805,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3109,Z6857,Z3109,Z3109⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4160,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1647 96),Z5203,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2402 48),Z6111,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7161,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z4352,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z1867,Z5429,Z1867,Z1867⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z6424 u105 105),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,⟨Z3525,(R Z7494 u105 105),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z341,Z3794,(R (R Z7717 u89 89) u105 105),Z341⟩,⟨Z1351,Z4606,Z1351,Z1351⟩,⟨(R u112 Z2073 112),Z5701,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3006,Z6739,Z3006,Z3006⟩⟩,⟨⟨(R u9 Z630 9),Z4026,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u32 Z1531 32),Z4882,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2287 112),Z5834,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3147,Z7076,Z3147,Z3147⟩⟩,⟨⟨Z936,Z4206,Z936,Z936⟩,⟨Z1723,Z5293,Z1723,Z1723⟩,⟨(R u48 Z2467 48),Z6164,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3357,Z7415,Z3357,Z3357⟩⟩,⟨⟨Z1148,Z4404,Z1148,Z1148⟩,⟨Z1920,Z5499,Z1920,Z1920⟩,⟨(R u55 Z2795 55),(R Z6512 u89 89),(R u55 Z2795 55),(R u55 Z2795 55)⟩,⟨Z3595,(R Z7532 u105 105),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨Z184,Z3656,(R Z7587 u89 89),Z184⟩,⟨(R u32 Z1209 32),Z4474,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u70 Z1963 70),Z5550,(R u70 Z1963 70),(R u70 Z1963 70)⟩,⟨(R Z2887 u119 119),Z6572,(R Z2887 u119 119),(R Z2887 u119 119)⟩⟩,⟨⟨(R u70 Z395 70),Z3852,Z7768,(R u70 Z395 70)⟩,⟨Z1413,Z4658,Z1413,Z1413⟩,⟨Z2153,Z5748,Z2153,Z2153⟩,⟨Z3054,(R Z6799 u105 105),Z3054,Z3054⟩⟩,⟨⟨(R Z695 u6 6),Z4080,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u32 Z1577 32),Z5055,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2331,Z5914,Z2331,Z2331⟩,⟨Z3190,(R Z7118 u89 89),Z3190,Z3190⟩⟩,⟨⟨Z1005,Z4258,Z1005,Z1005⟩,⟨Z1819,Z5371,Z1819,Z1819⟩,⟨Z2628,Z6341,Z2628,Z2628⟩,⟨Z3454,Z7451,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3703,(R Z7617 u105 105),(R u70 Z276 70)⟩,⟨(R u96 Z1245 96),Z4534,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u55 Z1997 55),Z5582,(R u55 Z1997 55),(R u55 Z1997 55)⟩,⟨(R u113 Z2924 113),Z6624,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u75 Z548 75),Z3873,Z7796,(R u75 Z548 75)⟩,⟨(R u96 Z1451 96),Z4702,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2203,Z5782,Z2203,Z2203⟩,⟨Z3088,(R Z6833 u89 89),Z3088,Z3088⟩⟩,⟨⟨(R u75 Z761 75),Z4130,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨Z1624,Z5164,Z1624,Z1624⟩,⟨(R u48 Z2363 48),Z6000,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u55 Z3229 55),Z7140,(R u55 Z3229 55),(R u55 Z3229 55)⟩⟩,⟨⟨Z1034,Z4308,Z1034,Z1034⟩,⟨Z1851,Z5409,Z1851,Z1851⟩,⟨(R (R Z2678 u114 114) u115 115),Z6380,(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,⟨Z3498,(R Z7473 u105 105),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z309,Z3760,(R Z7703 u89 89),Z309⟩,⟨Z1312,Z4574,Z1312,Z1312⟩,⟨(R u48 Z2044 48),Z5661,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2984,Z6680,Z2984,Z2984⟩⟩,⟨⟨(R u75 Z599 75),Z3978,(R Z7830 u105 105),(R u75 Z599 75)⟩,⟨(R (R Z1513 u85 85) u89 89),Z4740,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2259 48),Z5811,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3117,(R Z6867 u105 105),Z3117,Z3117⟩⟩,⟨⟨Z883,Z4168,Z883,Z883⟩,⟨(R u96 Z1651 96),Z5242,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2406 48),Z6120,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3318,Z7398,Z3318,Z3318⟩⟩,⟨⟨(R u21 Z1100 21),Z4364,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1871,Z5459,Z1871,Z1871⟩,⟨Z2764,Z6444,Z2764,Z2764⟩,⟨Z3553,(R Z7514 u89 89),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R Z348 u67 67),Z3813,(R Z7724 u89 89),(R Z348 u67 67)⟩,⟨Z1360,Z4618,Z1360,Z1360⟩,⟨Z2084,Z5707,Z2084,Z2084⟩,⟨Z3018,Z6743,Z3018,Z3018⟩⟩,⟨⟨Z646,Z4038,Z646,Z646⟩,⟨(R u32 Z1535 32),Z4902,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2301,Z5847,Z2301,Z2301⟩,⟨Z3155,(R Z7084 u89 89),Z3155,Z3155⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4216,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5305,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2479 112),(R Z6305 u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3388,Z7421,Z3388,Z3388⟩⟩,⟨⟨(R u55 (R u21 Z1161 21) 55),Z4418,(R u55 (R u21 Z1161 21) 55),(R u55 (R u21 Z1161 21) 55)⟩,⟨Z1925,Z5505,Z1925,Z1925⟩,⟨(R u55 (R (R Z2808 u51 51) u53 53) 55),(R Z6529 u89 89),(R u55 (R (R Z2808 u51 51) u53 53) 55),(R u55 (R (R Z2808 u51 51) u53 53) 55)⟩,⟨Z3616,Z7545,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3663,Z7591,(R (R Z188 u66 66) u67 67)⟩,⟨(R u32 Z1216 32),Z4490,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u70 Z1969 70),Z5561,(R u70 Z1969 70),(R u70 Z1969 70)⟩,⟨Z2893,(R Z6576 u105 105),Z2893,Z2893⟩⟩,⟨⟨(R u9 (R u1 Z426 1) 9),Z3859,Z7773,(R u9 (R u1 Z426 1) 9)⟩,⟨(R u32 Z1420 32),Z4670,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2176,Z5757,Z2176,Z2176⟩,⟨Z3061,(R Z6807 u89 89),Z3061,Z3061⟩⟩,⟨⟨(R u74 Z704 74),Z4094,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u32 Z1581 32),Z5068,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R (R Z2344 u105 105) u111 111),Z5930,(R (R Z2344 u105 105) u111 111),(R (R Z2344 u105 105) u111 111)⟩,⟨Z3201,(R Z7122 u89 89),Z3201,Z3201⟩⟩,⟨⟨Z1016,Z4274,Z1016,Z1016⟩,⟨Z1828,Z5376,Z1828,Z1828⟩,⟨Z2648,(R Z6360 u89 89),Z2648,Z2648⟩,⟨Z3460,Z7455,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u70 Z283 70),Z3713,(R Z7689 u89 89),(R u70 Z283 70)⟩,⟨(R u9 Z1257 9),Z4546,(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨Z2010,Z5603,Z2010,Z2010⟩,⟨Z2947,(R Z6634 u105 105),Z2947,Z2947⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z3877,(R Z7801 u105 105),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u96 Z1458 96),Z4718,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u75 Z2224 75),Z5786,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3099,(R Z6838 u89 89),Z3099,Z3099⟩⟩,⟨⟨(R Z774 u111 111),Z4138,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R u32 Z1634 32),Z5184,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2378 112),(R Z6004 u105 105),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R Z3260 u111 111),Z7147,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z1038,Z4322,Z1038,Z1038⟩,⟨Z1856,Z5413,Z1856,Z1856⟩,⟨(R u113 Z2724 113),Z6398,(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3506,Z7481,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z3764,(R Z7707 u89 89),(R (R Z322 u3 3) u5 5)⟩,⟨Z1325,Z4586,Z1325,Z1325⟩,⟨(R u48 Z2050 48),Z5671,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2993 u114 114),Z6708,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R u74 Z606 74),Z3994,Z7847,(R u74 Z606 74)⟩,⟨(R (R Z1517 u85 85) u89 89),Z4789,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u112 Z2273 112),Z5815,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3127 u53 53),Z6872,(R Z3127 u53 53),(R Z3127 u53 53)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4178,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1655 96),Z5267,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2410 48),Z6132,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3328,(R Z7404 u105 105),Z3328,Z3328⟩⟩,⟨⟨(R u70 Z1133 70),Z4378,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5472,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2775,(R Z6497 u89 89),Z2775,Z2775⟩,⟨Z3566,(R Z7519 u89 89),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z375 u6 6),Z3823,(R Z7731 u89 89),(R Z375 u6 6)⟩,⟨Z1375,Z4626,Z1375,Z1375⟩,⟨(R u9 Z2090 9),Z5720,(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨(R Z3025 u51 51),Z6780,(R Z3025 u51 51),(R Z3025 u51 51)⟩⟩,⟨⟨Z658,Z4050,Z658,Z658⟩,⟨(R u96 Z1549 96),Z4922,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2305,Z5857,Z2305,Z2305⟩,⟨Z3163,Z7089,Z3163,Z3163⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4226,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨(R (R Z1763 u66 66) u114 114),Z5312,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u112 Z2483 112),Z6309,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3394,(R Z7436 u89 89),Z3394,Z3394⟩⟩,⟨⟨(R u55 Z1167 55),Z4434,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨Z1932,Z5518,Z1932,Z1932⟩,⟨Z2840,Z6536,Z2840,Z2840⟩,⟨Z3620,(R Z7550 u105 105),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z3641,(R Z7579 u89 89),Z141⟩,⟨(R (R Z1197 u85 85) u119 119),Z4450,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R u70 Z1954 70),Z5537,(R u70 Z1954 70),(R u70 Z1954 70)⟩,⟨Z2852,(R Z6544 u105 105),Z2852,Z2852⟩⟩,⟨⟨(R u70 Z382 70),Z3829,(R Z7748 u105 105),(R u70 Z382 70)⟩,⟨Z1395,Z4642,Z1395,Z1395⟩,⟨(R u9 Z2102 9),Z5731,(R u9 Z2102 9),(R u9 Z2102 9)⟩,⟨Z3044,Z6788,Z3044,Z3044⟩⟩,⟨⟨(R Z666 u73 73),Z4062,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1560 96),Z4971,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2312,Z5866,Z2312,Z2312⟩,⟨Z3176,Z7098,Z3176,Z3176⟩⟩,⟨⟨Z991,Z4236,Z991,Z991⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5337,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2515 113),(R Z6321 u105 105),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3433,(R Z7442 u89 89),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z3671,Z7603,(R u70 (R u65 Z221 65) 70)⟩,⟨(R u96 Z1232 96),Z4510,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1988,Z5569,Z1988,Z1988⟩,⟨(R u49 Z2904 49),Z6600,(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z3864,(R Z7779 u105 105),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u32 Z1431 32),Z4688,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u74 Z2181 74),Z5766,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z3077,Z6812,Z3077,Z3077⟩⟩,⟨⟨(R u74 Z716 74),Z4110,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u96 Z1602 96),Z5137,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2350 48),Z5972,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3211,Z7128,Z3211,Z3211⟩⟩,⟨⟨Z1022,Z4290,Z1022,Z1022⟩,⟨Z1843,Z5386,Z1843,Z1843⟩,⟨Z2671,Z6368,Z2671,Z2671⟩,⟨Z3467,(R Z7461 u105 105),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u70 (R Z294 u66 66) 70),Z3733,(R Z7695 u89 89),(R u70 (R Z294 u66 66) 70)⟩,⟨(R u9 Z1266 9),Z4558,(R u9 Z1266 9),(R u9 Z1266 9)⟩,⟨(R (R Z2028 u111 111) u119 119),Z5642,(R (R Z2028 u111 111) u119 119),(R (R Z2028 u111 111) u119 119)⟩,⟨Z2962,(R Z6648 u105 105),Z2962,Z2962⟩⟩,⟨⟨(R (R Z587 u10 10) u11 11),Z3882,(R Z7818 u105 105),(R (R Z587 u10 10) u11 11)⟩,⟨(R u21 Z1481 21),Z4728,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R u48 Z2243 48),Z5795,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3105,(R Z6849 u105 105),Z3105,Z3105⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4154,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1644 96),Z5191,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2389 112),Z6024,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7157 u105 105),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z4342,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1864,Z5421,Z1864,Z1864⟩,⟨Z2750,Z6418,Z2750,Z2750⟩,⟨Z3519,(R Z7490 u89 89),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z335,Z3773,(R (R Z7713 u89 89) u105 105),Z335⟩,⟨Z1348,Z4600,Z1348,Z1348⟩,⟨(R u112 Z2067 112),Z5692,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2999,Z6735,Z2999,Z2999⟩⟩,⟨⟨(R u9 Z624 9),Z4014,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u32 Z1522 32),Z4863,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2281 112),Z5831,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3134,Z7073,Z3134,Z3134⟩⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z4194,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5287,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2461 48),Z6148,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3339,Z7410,Z3339,Z3339⟩⟩,⟨⟨(R u70 Z1140 70),Z4394,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1911,Z5486,Z1911,Z1911⟩,⟨(R Z2783 u114 114),(R Z6504 u89 89),(R Z2783 u114 114),(R Z2783 u114 114)⟩,⟨Z3591,Z7525,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3649,(R Z7583 u89 89),Z161⟩,⟨Z1201,Z4462,Z1201,Z1201⟩,⟨(R u70 Z1959 70),Z5543,(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨Z2879,Z6564,Z2879,Z2879⟩⟩,⟨⟨Z389,Z3842,(R Z7753 u105 105),Z389⟩,⟨(R u75 Z1405 75),Z4652,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨Z2141,Z5745,Z2141,Z2141⟩,⟨(R Z3050 u115 115),Z6796,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z671,Z4070,Z671,Z671⟩,⟨(R u32 Z1574 32),Z5035,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2318,Z5870,Z2318,Z2318⟩,⟨Z3182,Z7104,Z3182,Z3182⟩⟩,⟨⟨Z996,Z4248,Z996,Z996⟩,⟨(R (R Z1815 u67 67) u115 115),Z5360,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u113 Z2519 113),Z6328,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3439,Z7447,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3677,(R Z7613 u105 105),(R u65 Z233 65)⟩,⟨(R u96 Z1241 96),Z4522,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u55 Z1993 55),Z5579,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨(R u49 Z2911 49),Z6608,(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z3870,Z7784,(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u96 Z1445 96),Z4696,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2192,Z5776,Z2192,Z2192⟩,⟨Z3082,(R Z6830 u89 89),Z3082,Z3082⟩⟩,⟨⟨(R Z747 u11 11),Z4122,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u96 Z1606 96),Z5158,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2360 48),Z5992,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u55 Z3225 55),Z7135,(R u55 Z3225 55),(R u55 Z3225 55)⟩⟩,⟨⟨Z1027,Z4300,Z1027,Z1027⟩,⟨Z1847,Z5403,Z1847,Z1847⟩,⟨(R (R Z2675 u114 114) u115 115),(R Z6375 u105 105),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,⟨Z3493,(R Z7469 u105 105),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u70 (R Z299 u66 66) 70),Z3756,(R Z7699 u89 89),(R u70 (R Z299 u66 66) 70)⟩,⟨(R Z1276 u17 17),Z4568,(R Z1276 u17 17),(R Z1276 u17 17)⟩,⟨(R u48 Z2035 48),Z5651,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2970 u50 50),Z6664,(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨(R u75 (R u74 Z593 74) 75),Z3886,(R Z7824 u105 105),(R u75 (R u74 Z593 74) 75)⟩,⟨Z1489,Z4734,Z1489,Z1489⟩,⟨(R u48 Z2253 48),Z5807,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3111,(R Z6863 u105 105),Z3111,Z3111⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4162,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1648 96),Z5211,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2403 48),Z6114,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7162,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z1095,Z4354,Z1095,Z1095⟩,⟨Z1868,Z5430,Z1868,Z1868⟩,⟨(R (R Z2757 u50 50) u53 53),Z6428,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3528,Z7495,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z342,Z3799,(R Z7718 u89 89),Z342⟩,⟨(R u74 Z1352 74),Z4610,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u112 Z2074 112),Z5702,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3009,Z6740,Z3009,Z3009⟩⟩,⟨⟨(R u9 Z631 9),Z4030,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u32 Z1532 32),Z4888,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2292,Z5836,Z2292,Z2292⟩,⟨Z3152,Z7077,Z3152,Z3152⟩⟩,⟨⟨Z941,Z4210,Z941,Z941⟩,⟨(R (R Z1733 u33 33) u50 50),Z5298,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2471 48),Z6168,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3359,(R Z7416 u105 105),Z3359,Z3359⟩⟩,⟨⟨(R u55 (R u21 Z1152 21) 55),Z4406,(R u55 (R u21 Z1152 21) 55),(R u55 (R u21 Z1152 21) 55)⟩,⟨Z1922,Z5501,Z1922,Z1922⟩,⟨(R u55 Z2796 55),(R Z6516 u89 89),(R u55 Z2796 55),(R u55 Z2796 55)⟩,⟨Z3613,Z7533,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨Z185,Z3658,Z7588,Z185⟩,⟨(R u32 Z1210 32),Z4478,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u70 Z1966 70),Z5554,(R u70 Z1966 70),(R u70 Z1966 70)⟩,⟨(R Z2890 u119 119),(R Z6573 u105 105),(R Z2890 u119 119),(R Z2890 u119 119)⟩⟩,⟨⟨Z404,Z3854,(R Z7769 u105 105),Z404⟩,⟨(R u32 Z1414 32),Z4662,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2158 u10 10),Z5750,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3055,Z6800,Z3055,Z3055⟩⟩,⟨⟨(R (R Z697 u6 6) u10 10),Z4082,(R (R Z697 u6 6) u10 10),(R (R Z697 u6 6) u10 10)⟩,⟨(R u32 Z1578 32),Z5056,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2341,Z5918,Z2341,Z2341⟩,⟨Z3191,(R Z7119 u89 89),Z3191,Z3191⟩⟩,⟨⟨Z1009,Z4262,Z1009,Z1009⟩,⟨Z1821,Z5372,Z1821,Z1821⟩,⟨Z2645,Z6343,Z2645,Z2645⟩,⟨Z3455,Z7452,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3704,Z7618,(R u70 Z277 70)⟩,⟨(R u96 Z1247 96),Z4536,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z1999,Z5585,Z1999,Z1999⟩,⟨(R u113 Z2930 113),Z6628,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u75 Z557 75),Z3874,(R Z7797 u105 105),(R u75 Z557 75)⟩,⟨(R u96 Z1452 96),Z4706,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2212 u11 11),Z5783,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3092,(R Z6834 u89 89),Z3092,Z3092⟩⟩,⟨⟨(R u75 Z762 75),Z4132,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R u32 Z1627 32),Z5176,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2364 48),(R Z6001 u105 105),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3234,Z7143,Z3234,Z3234⟩⟩,⟨⟨Z1035,Z4310,Z1035,Z1035⟩,⟨Z1852,Z5410,Z1852,Z1852⟩,⟨(R Z2680 u114 114),Z6384,(R Z2680 u114 114),(R Z2680 u114 114)⟩,⟨Z3500,Z7474,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z310,Z3761,(R Z7704 u89 89),Z310⟩,⟨Z1314,Z4578,Z1314,Z1314⟩,⟨(R u48 Z2045 48),Z5664,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2985,Z6684,Z2985,Z2985⟩⟩,⟨⟨(R u75 Z600 75),Z3982,(R Z7831 u105 105),(R u75 Z600 75)⟩,⟨(R (R Z1514 u85 85) u89 89),Z4767,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2260 48),Z5812,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3118,(R Z6868 u105 105),Z3118,Z3118⟩⟩,⟨⟨Z894,Z4170,Z894,Z894⟩,⟨(R u96 Z1652 96),Z5253,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2407 48),(R Z6125 u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3320,(R Z7400 u89 89),Z3320,Z3320⟩⟩,⟨⟨(R u21 Z1102 21),Z4366,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1873,Z5463,Z1873,Z1873⟩,⟨Z2768,Z6448,Z2768,Z2768⟩,⟨Z3557,(R (R Z7515 u89 89) u105 105),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R Z349 u67 67),Z3817,(R Z7725 u89 89),(R Z349 u67 67)⟩,⟨Z1362,Z4620,Z1362,Z1362⟩,⟨Z2086,Z5712,Z2086,Z2086⟩,⟨(R Z3020 u51 51),Z6746,(R Z3020 u51 51),(R Z3020 u51 51)⟩⟩,⟨⟨Z647,Z4042,Z647,Z647⟩,⟨(R u96 Z1546 96),Z4903,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2302,Z5849,Z2302,Z2302⟩,⟨Z3156,Z7086,Z3156,Z3156⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4218,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1749,Z5306,Z1749,Z1749⟩,⟨(R u112 Z2480 112),(R Z6306 u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3390,Z7422,Z3390,Z3390⟩⟩,⟨⟨(R u21 Z1162 21),Z4422,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z1927,Z5507,Z1927,Z1927⟩,⟨(R u55 (R (R Z2809 u51 51) u53 53) 55),(R Z6532 u89 89),(R u55 (R (R Z2809 u51 51) u53 53) 55),(R u55 (R (R Z2809 u51 51) u53 53) 55)⟩,⟨Z3617,(R Z7546 u105 105),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3665,Z7595,(R (R Z189 u66 66) u67 67)⟩,⟨(R u32 Z1218 32),Z4494,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u70 Z1970 70),Z5562,(R u70 Z1970 70),(R u70 Z1970 70)⟩,⟨(R u49 Z2895 49),Z6580,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u74 Z497 74),Z3860,Z7774,(R u74 Z497 74)⟩,⟨(R u32 Z1424 32),Z4674,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u74 Z2177 74),Z5758,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3066,Z6808,Z3066,Z3066⟩⟩,⟨⟨(R u70 Z705 70),Z4098,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R u32 Z1582 32),Z5072,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R Z2345 u111 111),Z5942,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3205,(R Z7123 u89 89),Z3205,Z3205⟩⟩,⟨⟨Z1017,Z4276,Z1017,Z1017⟩,⟨Z1834,Z5380,Z1834,Z1834⟩,⟨(R (R Z2649 u50 50) u51 51),Z6361,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3462,Z7456,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u70 Z287 70),Z3715,(R (R Z7690 u89 89) u105 105),(R u70 Z287 70)⟩,⟨Z1258,Z4548,Z1258,Z1258⟩,⟨Z2016,Z5608,Z2016,Z2016⟩,⟨Z2950,(R Z6636 u105 105),Z2950,Z2950⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z3878,(R Z7802 u105 105),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨Z1463,Z4720,Z1463,Z1463⟩,⟨(R u75 Z2225 75),Z5787,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3100,Z6839,Z3100,Z3100⟩⟩,⟨⟨Z777,Z4142,Z777,Z777⟩,⟨(R u32 Z1638 32),Z5185,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2385 112),Z6008,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R (R Z3261 u111 111) u119 119),(R Z7152 u105 105),(R (R Z3261 u111 111) u119 119),(R (R Z3261 u111 111) u119 119)⟩⟩,⟨⟨Z1039,Z4326,Z1039,Z1039⟩,⟨Z1857,Z5414,Z1857,Z1857⟩,⟨(R (R Z2731 u85 85) u119 119),Z6400,(R (R Z2731 u85 85) u119 119),(R (R Z2731 u85 85) u119 119)⟩,⟨Z3510,Z7482,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3765,(R Z7709 u89 89),(R (R Z323 u3 3) u5 5)⟩,⟨(R Z1328 u10 10),Z4590,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u112 Z2058 112),Z5679,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2994 u114 114),Z6710,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z618,Z3998,Z618,Z618⟩,⟨(R (R Z1518 u85 85) u89 89),Z4818,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u112 Z2274 112),Z5816,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3130 u53 53),Z6873,(R Z3130 u53 53),(R Z3130 u53 53)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4182,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1656 96),Z5272,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2411 48),Z6136,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3331,Z7405,Z3331,Z3331⟩⟩,⟨⟨Z1134,Z4382,Z1134,Z1134⟩,⟨Z1899,Z5476,Z1899,Z1899⟩,⟨Z2776,(R Z6499 u89 89),Z2776,Z2776⟩,⟨Z3569,(R Z7520 u89 89),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R Z377 u6 6),Z3824,(R Z7732 u89 89),(R Z377 u6 6)⟩,⟨Z1378,Z4628,Z1378,Z1378⟩,⟨(R u9 Z2093 9),Z5723,(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨Z3031,(R Z6782 u89 89),Z3031,Z3031⟩⟩,⟨⟨Z659,Z4052,Z659,Z659⟩,⟨(R u96 Z1556 96),Z4923,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2306,Z5859,Z2306,Z2306⟩,⟨Z3164,Z7090,Z3164,Z3164⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4228,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1765,Z5330,Z1765,Z1765⟩,⟨(R u112 Z2484 112),Z6311,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3395,(R (R Z7437 u89 89) u105 105),Z3395,Z3395⟩⟩,⟨⟨Z1180,Z4438,Z1180,Z1180⟩,⟨(R Z1948 u6 6),Z5526,(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨(R u55 Z2841 55),Z6540,(R u55 Z2841 55),(R u55 Z2841 55)⟩,⟨Z3632,(R Z7551 u105 105),Z3632,Z3632⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40022 ok40022)
